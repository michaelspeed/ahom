//! Derives that a program defines itself. A trait says in its `derive` block how a type gets an
//! `impl`. That code can go through the fields of a type, and is written out here for each type
//! that asks for it. After that it is checked like any other code.
//!
//! - `for f in fields(self)` repeats its body for each field, of the variant that `self` is. In
//!   it, `f.name` is a text, `f.index` a number, and `f.value` the field itself.
//! - `build(|f| x)` makes a struct out of a value for each field, and `build(name, |f| x)` gives
//!   `Some` of the variant with that name, or `None`.
//! - `for f in fields(Self)` needs no value, and is about the fields of all variants. There,
//!   `f.variant` is the name of the variant, and `f` as a type, as in `size_of::<f>()`, is the type
//!   of the field.
//! - `type_name()`, `variant_name(self)` and `variant_names()` give names, `type_number()` is
//!   different for each type, and `is_generic()` says whether it has parameters.
//! - Questions about attributes, such as `f.has("json.skip")`, are always answered as if there
//!   were none, since only the compiler in Ahom reads attributes of fields and variants.

use crate::ty::AdtId;
use ahom_syntax::ast::*;
use ahom_syntax::{Diagnostic, Span, walk};
use std::cell::OnceCell;

/// Keeps the code that the compiler makes for as long as the checker runs.
#[derive(Default)]
pub struct Arena(OnceCell<Box<(Item, Arena)>>);

impl Arena {
    pub fn add(&self, i: Item) -> &Item {
        let mut at = self;
        while let Some(next) = at.0.get() {
            at = &next.1;
        }
        &at.0.get_or_init(|| Box::new((i, Arena::default()))).0
    }
}

/// A field, or a variant with its fields.
struct Part {
    name: String,
    fields: Fields,
}

struct Template<'t> {
    name: &'t str,
    id: AdtId,
    is_generic: bool,
    is_enum: bool,
    parts: Vec<Part>,
    /// Whether the function that is being written has `&self` or `&mut self`.
    by_ref: bool,
    has_self: bool,
    diags: Vec<Diagnostic>,
}

/// Writes out the `impl` of a trait for a struct or an enum.
pub fn expand(item: &Item, id: AdtId, of: &TraitItem, code: &[Item], span: Span) -> Made {
    let (name, generics, is_enum, parts) = match &item.kind {
        ItemKind::Struct(s) => {
            let part = Part { name: s.name.name.clone(), fields: s.fields.clone() };
            (&s.name, &s.generics, false, vec![part])
        }
        ItemKind::Enum(e) => {
            let part = |v: &Variant| Part { name: v.name.name.clone(), fields: v.fields.clone() };
            (&e.name, &e.generics, true, e.variants.iter().map(part).collect())
        }
        _ => unreachable!("only structs and enums derive"),
    };
    let mut t = Template {
        name: &name.name,
        id,
        is_generic: !generics.params.is_empty(),
        is_enum,
        parts,
        by_ref: false,
        has_self: false,
        diags: Vec::new(),
    };
    let mut members = code.to_vec();
    for m in &mut members {
        match &mut m.kind {
            ItemKind::Fn(f) => {
                let first = f.params.first().map(|p| &p.kind);
                t.by_ref = matches!(first, Some(ParamKind::SelfRef { .. }));
                t.has_self = t.by_ref || matches!(first, Some(ParamKind::SelfValue { .. }));
                if let Some(b) = &mut f.body {
                    walk::block(b, &mut |e| t.expr(e));
                }
                for c in &mut f.clauses {
                    if let ClauseKind::Requires(e)
                    | ClauseKind::Ensures(e)
                    | ClauseKind::Decreases(e) = &mut c.kind
                    {
                        walk::expr(e, &mut |e| t.expr(e));
                    }
                }
            }
            ItemKind::Const(ConstItem { value: Some(e), .. }) => {
                t.has_self = false;
                walk::expr(e, &mut |e| t.expr(e));
            }
            _ => {}
        }
    }
    // Every type parameter has to have the trait as well, as with the built-in derives.
    let bound = Type { kind: TypeKind::Path(path(&[&of.name.name], span)), span };
    let params = generics.params.iter().map(|p| {
        let bounds = if p.const_ty.is_some() { Vec::new() } else { vec![bound.clone()] };
        GenericParam { bounds, ..p.clone() }
    });
    let made = ImplItem {
        is_unsafe: false,
        generics: Generics { params: params.collect(), wheres: Vec::new() },
        of_trait: Some(bound.clone()),
        ty: Type { kind: TypeKind::Known(id), span },
        members,
    };
    Made { made, diags: t.diags }
}

pub struct Made {
    pub made: ImplItem,
    pub diags: Vec<Diagnostic>,
}

fn path(names: &[&str], span: Span) -> Path {
    let segment = |n: &&str| Segment { ident: ident(n, span), args: Vec::new() };
    Path { global: false, segments: names.iter().map(segment).collect(), span }
}

fn ident(name: &str, span: Span) -> Ident {
    Ident { name: name.to_string(), span }
}

fn at(kind: ExprKind, span: Span) -> Expr {
    Expr { kind, span }
}

fn string(s: &str, span: Span) -> Lit {
    Lit { kind: LitKind::Str(s.to_string()), span }
}

fn number(n: usize, span: Span) -> Lit {
    Lit { kind: LitKind::Int(n as u128, Some("usize".into())), span }
}

/// Puts `to` in the place of the type `var` in what stands between `::<` and `>`.
pub fn put_type(p: &mut Path, var: &str, to: &TypeKind) {
    for s in &mut p.segments {
        for a in &mut s.args {
            let GenericArg::Type(t) = a else { continue };
            if let TypeKind::Path(inner) = &mut t.kind {
                if inner.segments.len() == 1
                    && inner.segments[0].ident.name == var
                    && inner.segments[0].args.is_empty()
                {
                    t.kind = to.clone();
                } else {
                    put_type(inner, var, to);
                }
            }
        }
    }
}

fn is_name(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Path(p) if !p.global
        && matches!(&p.segments[..], [one] if one.ident.name == name && one.args.is_empty()))
}

fn fields(f: &Fields) -> &[Field] {
    match f {
        Fields::Unit => &[],
        Fields::Tuple(fs) | Fields::Named(fs) => fs,
    }
}

/// No name in a program has a space, so this one cannot hide another.
fn bound_name(i: usize) -> String {
    format!("field {i}")
}

impl Template<'_> {
    fn error(&mut self, span: Span, message: &str, help: &str) {
        self.diags.push(Diagnostic::error("E0413", span, message).help(help));
    }

    /// Writes out one expression, if it is one of the special ones.
    fn expr(&mut self, e: &mut Expr) -> bool {
        let span = e.span;
        if sure_if(e, None) {
            return self.expr(e);
        }
        if sure_value(e, None) {
            return true;
        }
        match &mut e.kind {
            ExprKind::For { label, pat, iter, body } => {
                let ExprKind::Call(f, args) = &iter.kind else { return false };
                if !is_name(f, "fields") {
                    return false;
                }
                let PatKind::Bind { name, sub: None, .. } = &pat.kind else {
                    let help = "write `for f in fields(self) { .. }`";
                    self.error(pat.span, "a loop over fields has one plain name", help);
                    return true;
                };
                let all = args.len() == 1 && is_name(&args[0], "Self");
                if !all && !(args.len() == 1 && is_name(&args[0], "self") && self.has_self) {
                    let message = "only `fields(Self)` works, or `fields(self)` in a function that takes `self`";
                    self.error(iter.span, message, "other values may be of any type");
                    return true;
                }
                if label.is_some() || leaves(body) {
                    let message = "a loop over fields cannot be left early";
                    self.error(span, message, "use `if`, or `return` from the function");
                    return true;
                }
                let (name, body) = (name.name.clone(), body.clone());
                if all {
                    e.kind = self.every_field(&name, &body, span);
                    return true;
                }
                e.kind = self.choose(span, |t, part, place| {
                    let of = &t.parts[part].fields;
                    let count = fields(of).len();
                    let stmts = (0..count).map(|i| {
                        let mut b = body.clone();
                        let f = fields(&t.parts[part].fields)[i].name.name.clone();
                        walk::block(&mut b, &mut |e| t.field(e, &name, &f, i, Some(place(i, &f))));
                        walk::block(&mut b, &mut |e| t.expr(e));
                        let expr = at(ExprKind::Block(b), span);
                        Stmt { kind: StmtKind::Expr { expr, semi: true }, span }
                    });
                    let stmts = stmts.collect();
                    ExprKind::Block(Block { stmts, tail: None, span })
                });
                true
            }
            ExprKind::Call(f, args) => {
                let ExprKind::Path(p) = &f.kind else { return false };
                let [one] = &p.segments[..] else { return false };
                let on_self =
                    matches!(&args[..], [one] | [one, _] if is_name(one, "self")) && self.has_self;
                match (&one.ident.name[..], &mut args[..]) {
                    ("type_name", []) => e.kind = ExprKind::Lit(string(self.name, span)),
                    ("type_number", []) => e.kind = ExprKind::Lit(number(self.id, span)),
                    ("is_generic", []) => {
                        e.kind = ExprKind::Lit(Lit { kind: LitKind::Bool(self.is_generic), span });
                    }
                    ("type_mark", [_, usual]) => {
                        *e = usual.clone();
                        return self.expr(e);
                    }
                    ("variant_names", [] | [_]) => {
                        let names = self.parts.iter();
                        let names = names.map(|p| at(ExprKind::Lit(string(&p.name, span)), span));
                        e.kind = ExprKind::Array(names.collect());
                    }
                    ("variant_name", [_] | [_, _]) if on_self => {
                        e.kind = self.choose(span, |t, part, _| {
                            ExprKind::Lit(string(&t.parts[part].name, span))
                        });
                    }
                    ("build", [make]) => {
                        if self.is_enum {
                            let help = "write `build(name, |f| ..)`";
                            self.error(span, "an enum needs the name of a variant", help);
                            return true;
                        }
                        let make = make.clone();
                        if let Some(v) = self.build(0, &make, span) {
                            e.kind = v.kind;
                        }
                    }
                    ("build", [name, make] | [name, _, make]) => {
                        walk::expr(name, &mut |e| self.expr(e));
                        let (name, make) = (name.clone(), make.clone());
                        let some = |name: &str| at(ExprKind::Path(path(&[name], span)), span);
                        let mut arms = Vec::new();
                        for i in 0..self.parts.len() {
                            let Some(v) = self.build(i, &make, span) else { return true };
                            let lit = string(&self.parts[i].name, span);
                            let kind = PatKind::Lit(PatLit { negative: false, lit });
                            let body = ExprKind::Call(Box::new(some("Some")), vec![v]);
                            let pat = Pat { kind, span };
                            arms.push(Arm {
                                pat,
                                ty: None,
                                guard: None,
                                body: at(body, span),
                                span,
                            });
                        }
                        let pat = Pat { kind: PatKind::Wild, span };
                        arms.push(Arm { pat, ty: None, guard: None, body: some("None"), span });
                        e.kind = ExprKind::Match(Box::new(name), arms);
                    }
                    _ => return false,
                }
                true
            }
            _ => false,
        }
    }

    /// Writes a body for the fields of all variants, which have no values here.
    fn every_field(&mut self, var: &str, body: &Block, span: Span) -> ExprKind {
        let mut stmts = Vec::new();
        for part in 0..self.parts.len() {
            let variant = self.parts[part].name.clone();
            let names: Vec<String> =
                fields(&self.parts[part].fields).iter().map(|f| f.name.name.clone()).collect();
            for (i, f) in names.iter().enumerate() {
                let ty = TypeKind::FieldOf(self.id, part, i);
                let mut b = body.clone();
                walk::block(&mut b, &mut |e| {
                    if let ExprKind::Path(p) = &mut e.kind {
                        put_type(p, var, &ty);
                    }
                    if let ExprKind::Field(on, what) = &e.kind
                        && is_name(on, var)
                        && what.name == "variant"
                    {
                        e.kind = ExprKind::Lit(string(&variant, span));
                        return true;
                    }
                    if let ExprKind::MethodCall { recv, name, .. } = &e.kind
                        && is_name(recv, var)
                        && name.name == "variant_in"
                    {
                        e.kind = ExprKind::Lit(string(&variant, span));
                        return true;
                    }
                    self.field(e, var, f, i, None)
                });
                walk::block(&mut b, &mut |e| self.expr(e));
                let expr = at(ExprKind::Block(b), span);
                stmts.push(Stmt { kind: StmtKind::Expr { expr, semi: true }, span });
            }
        }
        ExprKind::Block(Block { stmts, tail: None, span })
    }

    /// Writes code for the struct, or for each variant of the enum. The code gets a way to name
    /// the places of the fields.
    fn choose(
        &mut self,
        span: Span,
        mut code: impl FnMut(&mut Self, usize, &dyn Fn(usize, &str) -> Expr) -> ExprKind,
    ) -> ExprKind {
        let this = at(ExprKind::Path(path(&["self"], span)), span);
        if !self.is_enum {
            return code(self, 0, &|_, name| {
                at(ExprKind::Field(Box::new(this.clone()), ident(name, span)), span)
            });
        }
        let by_ref = self.by_ref;
        let place = |i: usize, _: &str| {
            let x = at(ExprKind::Path(path(&[&bound_name(i)], span)), span);
            if by_ref { at(ExprKind::Unary(UnOp::Deref, Box::new(x)), span) } else { x }
        };
        let mut arms = Vec::new();
        for part in 0..self.parts.len() {
            let of = path(&["Self", &self.parts[part].name], span);
            let bind = |i: usize| {
                let name = ident(&bound_name(i), span);
                Pat { kind: PatKind::Bind { mutable: false, name, sub: None }, span }
            };
            let kind = match &self.parts[part].fields {
                Fields::Unit => PatKind::Path(of),
                Fields::Tuple(fs) => PatKind::TupleStruct(of, (0..fs.len()).map(bind).collect()),
                Fields::Named(fs) => {
                    let all = fs.iter().enumerate();
                    let all = all.map(|(i, f)| (ident(&f.name.name, span), Some(bind(i))));
                    PatKind::Struct { path: of, fields: all.collect(), rest: false }
                }
            };
            let body = at(code(self, part, &place), span);
            arms.push(Arm { pat: Pat { kind, span }, ty: None, guard: None, body, span });
        }
        ExprKind::Match(Box::new(this), arms)
    }

    /// Makes the struct or a variant.
    fn build(&mut self, part: usize, make: &Expr, span: Span) -> Option<Expr> {
        let ExprKind::Closure { params, body, .. } = &make.kind else {
            self.error(make.span, "a closure belongs here", "write `build(|f| ..)`");
            return None;
        };
        let [(Pat { kind: PatKind::Bind { name, sub: None, .. }, .. }, None)] = &params[..] else {
            self.error(make.span, "this closure takes one plain name", "write `build(|f| ..)`");
            return None;
        };
        let names: Vec<String> =
            fields(&self.parts[part].fields).iter().map(|f| f.name.name.clone()).collect();
        let mut values = Vec::new();
        for (i, f) in names.iter().enumerate() {
            let mut e = (**body).clone();
            walk::expr(&mut e, &mut |e| self.field(e, &name.name, f, i, None));
            walk::expr(&mut e, &mut |e| self.expr(e));
            values.push(e);
        }
        let own = &self.parts[part].name;
        let of = if self.is_enum { path(&["Self", own], span) } else { path(&["Self"], span) };
        let kind = match &self.parts[part].fields {
            Fields::Unit => ExprKind::Path(of),
            Fields::Tuple(_) => ExprKind::Call(Box::new(at(ExprKind::Path(of), span)), values),
            Fields::Named(_) => {
                let all = names.iter().zip(values).map(|(n, v)| (ident(n, span), Some(v)));
                ExprKind::Struct { path: of, fields: all.collect(), base: None }
            }
        };
        Some(at(kind, span))
    }

    /// Replaces what is asked of a field.
    fn field(&mut self, e: &mut Expr, var: &str, name: &str, i: usize, v: Option<Expr>) -> bool {
        let span = e.span;
        if sure_if(e, Some(var)) {
            return self.field(e, var, name, i, v);
        }
        if sure_value(e, Some(var)) {
            return true;
        }
        if let ExprKind::MethodCall { recv, name: what, args, .. } = &e.kind
            && is_name(recv, var)
        {
            match (&what.name[..], &args[..]) {
                ("mark", [_, usual]) => {
                    *e = usual.clone();
                    return self.field(e, var, name, i, v);
                }
                ("name_in", [_]) => {
                    e.kind = ExprKind::Lit(string(name, span));
                    return true;
                }
                _ => {}
            }
        }
        if let ExprKind::Field(on, what) = &e.kind
            && is_name(on, var)
        {
            e.kind = match (&what.name[..], v) {
                ("name", _) => ExprKind::Lit(string(name, span)),
                ("index", _) => ExprKind::Lit(number(i, span)),
                ("value", Some(v)) => v.kind,
                ("value", None) => {
                    let help = "say in the closure how to make it";
                    self.error(span, "the field has no value yet", help);
                    return true;
                }
                _ => {
                    let help = "a field has `name`, `index` and `value`";
                    self.error(what.span, "this is not known about a field", help);
                    return true;
                }
            };
            return true;
        }
        if is_name(e, var) {
            let help = "use its `name`, `index` or `value`";
            self.error(span, "a field is not a value itself", help);
            return true;
        }
        false
    }
}

/// Whether a condition holds, if it only asks for attributes.
fn sure(e: &Expr, var: Option<&str>) -> Option<bool> {
    match &e.kind {
        ExprKind::Paren(e) => sure(e, var),
        ExprKind::Unary(UnOp::Not, e) => sure(e, var).map(|b| !b),
        ExprKind::Binary(op @ (BinOp::And | BinOp::Or), a, b) => {
            let ends = *op == BinOp::Or;
            match (sure(a, var), sure(b, var)) {
                (Some(x), _) | (_, Some(x)) if x == ends => Some(ends),
                (Some(_), Some(_)) => Some(!ends),
                _ => None,
            }
        }
        ExprKind::MethodCall { recv, name, args, .. } => {
            let asks = matches!(&name.name[..], "has" | "given") && args.len() == 1;
            (asks && is_name(recv, var?)).then_some(false)
        }
        ExprKind::Call(f, args) if is_name(f, "type_has") && args.len() == 1 => Some(false),
        _ => None,
    }
}

/// Puts the part of an `if` in its place that a question about attributes leads to.
fn sure_if(e: &mut Expr, var: Option<&str>) -> bool {
    let span = e.span;
    let ExprKind::If { cond, then, els } = &e.kind else { return false };
    let [Cond::Expr(c)] = &cond[..] else { return false };
    let to = match sure(c, var) {
        Some(true) => Some(at(ExprKind::Block(then.clone()), span)),
        Some(false) => els.as_ref().map(|e| (**e).clone()),
        None => return false,
    };
    let nothing = ExprKind::Block(Block { stmts: Vec::new(), tail: None, span });
    *e = to.unwrap_or(at(nothing, span));
    true
}

/// Writes `true` or `false` for a question about attributes.
fn sure_value(e: &mut Expr, var: Option<&str>) -> bool {
    let asks = matches!(&e.kind, ExprKind::MethodCall { .. } | ExprKind::Call(..));
    let Some(holds) = sure(e, var).filter(|_| asks) else { return false };
    e.kind = ExprKind::Lit(Lit { kind: LitKind::Bool(holds), span: e.span });
    true
}

/// Whether `break` or `continue` belongs to the loop with this body.
fn leaves(body: &Block) -> bool {
    let mut found = false;
    walk::block(&mut body.clone(), &mut |e| match &e.kind {
        ExprKind::Break(None, _) | ExprKind::Continue(None) => {
            found = true;
            true
        }
        // Loops over fields are looked at on their own.
        ExprKind::For { .. } | ExprKind::While { .. } | ExprKind::Loop { .. } => true,
        ExprKind::Closure { .. } => true,
        _ => false,
    });
    found
}
