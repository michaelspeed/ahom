//! Computes the numbers that types are made of: array lengths and constant arguments. They are
//! needed before any function is checked, so this works on the syntax tree. It knows whole
//! numbers, `bool`, constants, and calls of `const fn` that stay within that.

use crate::defs::{Checker, Def, Generic, ModId, Ns};
use crate::ty::{IntTy, Ty};
use ahom_syntax::ast::*;
use ahom_syntax::{Diagnostic, Span};

const MAX_DEPTH: usize = 128;
const MAX_STEPS: usize = 2_000_000;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Val {
    /// The type is missing while only literals were met.
    Int(i128, Option<IntTy>),
    Bool(bool),
    Unit,
}

enum Stop {
    /// An error, which may have been reported already.
    Failed(Option<Box<Diagnostic>>),
    Break(Option<String>, Val),
    Continue(Option<String>),
    Return(Val),
}

type Res<T = Val> = Result<T, Stop>;

fn fail<T>(span: Span, message: impl Into<String>) -> Res<T> {
    Err(Stop::Failed(Some(Box::new(Diagnostic::error("E0411", span, message)))))
}

fn unsupported<T>(span: Span) -> Res<T> {
    let d = Diagnostic::error("E0411", span, "types cannot depend on this").help(
        "lengths and constant arguments can use whole numbers, `bool`, constants and `const fn`",
    );
    Err(Stop::Failed(Some(Box::new(d))))
}

/// The type of numbers that a type names, or `None` for `bool`.
fn prim(t: &Type) -> Option<Option<IntTy>> {
    let TypeKind::Path(p) = &t.kind else { return None };
    match &p.segments[..] {
        [one] if one.ident.name == "bool" => Some(None),
        [one] => IntTy::from_name(&one.ident.name).map(Some),
        _ => None,
    }
}

fn fits(v: i128, t: IntTy) -> bool {
    v >= t.min() && (v < 0 || v as u128 <= t.max())
}

struct Eval<'c, 'a, 'g> {
    ck: &'c mut Checker<'a>,
    generics: &'g [Generic],
    module: ModId,
    vars: Vec<(String, Val, Option<IntTy>)>,
    depth: usize,
    steps: usize,
}

impl<'a> Checker<'a> {
    /// A number in a type: a constant parameter, or something that can be computed now.
    pub fn const_num(&mut self, e: &Expr, of: IntTy, module: ModId, generics: &[Generic]) -> Ty {
        let mut inner = e;
        while let ExprKind::Paren(e) = &inner.kind {
            inner = e;
        }
        if let ExprKind::Path(p) = &inner.kind
            && let [one] = &p.segments[..]
            && !p.global
            && let Some(i) = generics.iter().rposition(|g| g.name == one.ident.name)
        {
            let name = &one.ident.name;
            return match generics[i].of {
                Some(t) if t == of => generics[i].param(i),
                Some(t) => {
                    let (t, of) = (t.name(), of.name());
                    let message = format!("expected a `{of}`, but `{name}` is a `{t}`");
                    self.error("E0201", e.span, message);
                    Ty::Error
                }
                None => {
                    self.error("E0201", e.span, format!("`{name}` is a type, not a number"));
                    Ty::Error
                }
            };
        }
        match self.const_value(e, Some(Some(of)), module, generics) {
            Some(Val::Int(v, _)) => Ty::Num(v),
            _ => Ty::Error,
        }
    }

    /// Computes a value, or reports why that does not work. `of` is its type, if that is known.
    pub fn const_value(
        &mut self,
        e: &Expr,
        of: Option<Option<IntTy>>,
        module: ModId,
        generics: &[Generic],
    ) -> Option<Val> {
        let mut eval = Eval { ck: self, generics, module, vars: Vec::new(), depth: 0, steps: 0 };
        let v = eval.expr(e).and_then(|v| match of {
            Some(of) => eval.typed(v, of, e.span),
            None => Ok(v),
        });
        match v {
            Ok(v) => Some(v),
            Err(Stop::Failed(d)) => {
                self.diags.extend(d.map(|d| *d));
                None
            }
            Err(_) => {
                self.error("E0411", e.span, "types cannot depend on this");
                None
            }
        }
    }

    /// The same without a report, for what is reported elsewhere.
    pub fn quiet_value(&mut self, e: &Expr, of: Option<IntTy>, module: ModId) -> Option<Val> {
        let before = self.diags.len();
        let v = self.const_value(e, Some(of), module, &[]);
        self.diags.truncate(before);
        v
    }
}

impl Eval<'_, '_, '_> {
    /// Gives a value the type that belongs in a place.
    fn typed(&mut self, v: Val, of: Option<IntTy>, span: Span) -> Res {
        match (v, of) {
            (Val::Bool(_), None) => Ok(v),
            (Val::Int(v, t), Some(of)) => {
                if let Some(t) = t.filter(|t| *t != of) {
                    let message = format!("expected `{}`, found `{}`", of.name(), t.name());
                    let d = Diagnostic::error("E0201", span, message);
                    return Err(Stop::Failed(Some(Box::new(d))));
                }
                if !fits(v, of) {
                    let message = format!("`{v}` does not fit in `{}`", of.name());
                    let d = Diagnostic::error("E0203", span, message);
                    return Err(Stop::Failed(Some(Box::new(d))));
                }
                Ok(Val::Int(v, Some(of)))
            }
            _ => {
                let of = of.map_or("bool", |t| t.name());
                let d = Diagnostic::error("E0201", span, format!("a `{of}` belongs here"));
                Err(Stop::Failed(Some(Box::new(d))))
            }
        }
    }

    fn int(&mut self, e: &Expr) -> Res<(i128, Option<IntTy>)> {
        match self.expr(e)? {
            Val::Int(v, t) => Ok((v, t)),
            _ => unsupported(e.span),
        }
    }

    fn bool(&mut self, e: &Expr) -> Res<bool> {
        match self.expr(e)? {
            Val::Bool(b) => Ok(b),
            _ => unsupported(e.span),
        }
    }

    fn step(&mut self, span: Span) -> Res<()> {
        self.steps += 1;
        if self.steps > MAX_STEPS {
            return fail(span, "computing this takes too many steps");
        }
        Ok(())
    }

    fn expr(&mut self, e: &Expr) -> Res {
        self.step(e.span)?;
        match &e.kind {
            ExprKind::Paren(e) => self.expr(e),
            ExprKind::Lit(l) => match &l.kind {
                LitKind::Int(v, suffix) => {
                    let of = suffix.as_deref().and_then(IntTy::from_name);
                    let Ok(v) = i128::try_from(*v) else { return unsupported(e.span) };
                    match of {
                        Some(_) => self.typed(Val::Int(v, of), of, e.span),
                        None if suffix.is_some() => unsupported(e.span),
                        None => Ok(Val::Int(v, None)),
                    }
                }
                LitKind::Bool(b) => Ok(Val::Bool(*b)),
                _ => unsupported(e.span),
            },
            ExprKind::Path(p) => self.path(p, e.span),
            ExprKind::Unary(UnOp::Neg, inner) => {
                let (v, t) = self.int(inner)?;
                self.fit(v.checked_neg(), t, e.span)
            }
            ExprKind::Unary(UnOp::Not, inner) => match self.expr(inner)? {
                Val::Bool(b) => Ok(Val::Bool(!b)),
                Val::Int(v, Some(t)) if t.signed() => Ok(Val::Int(!v, Some(t))),
                Val::Int(v, Some(t)) if t.bits() < 128 => {
                    Ok(Val::Int(t.max() as i128 ^ v, Some(t)))
                }
                _ => unsupported(e.span),
            },
            ExprKind::Binary(op, a, b) => self.binary(*op, a, b, e.span),
            ExprKind::Cast(inner, t) => {
                let (v, _) = self.int(inner)?;
                match prim(t) {
                    Some(Some(t)) => self.typed(Val::Int(v, None), Some(t), e.span),
                    _ => unsupported(t.span),
                }
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::If { cond, then, els } => {
                for c in cond {
                    let Cond::Expr(c) = c else { return unsupported(e.span) };
                    if !self.bool(c)? {
                        return els.as_ref().map_or(Ok(Val::Unit), |e| self.expr(e));
                    }
                }
                self.block(then)
            }
            ExprKind::Match(subject, arms) => {
                let v = self.expr(subject)?;
                for arm in arms {
                    let depth = self.vars.len();
                    if self.matches(&arm.pat, v)?
                        && arm.guard.as_ref().map_or(Ok(true), |g| self.bool(g))?
                    {
                        let v = self.expr(&arm.body);
                        self.vars.truncate(depth);
                        return v;
                    }
                    self.vars.truncate(depth);
                }
                unsupported(e.span)
            }
            ExprKind::Loop { label, body } => loop {
                if let Some(v) = self.round(label, body)? {
                    return Ok(v);
                }
            },
            ExprKind::While { label, cond, body } => {
                'all: loop {
                    for c in cond {
                        let Cond::Expr(c) = c else { return unsupported(e.span) };
                        if !self.bool(c)? {
                            break 'all;
                        }
                    }
                    if self.round(label, body)?.is_some() {
                        break;
                    }
                }
                Ok(Val::Unit)
            }
            ExprKind::For { label, pat, iter, body } => {
                let mut range = &**iter;
                while let ExprKind::Paren(e) = &range.kind {
                    range = e;
                }
                let ExprKind::Range { lo: Some(lo), hi: Some(hi), inclusive } = &range.kind else {
                    return unsupported(iter.span);
                };
                let ((lo, t), (hi, u)) = (self.int(lo)?, self.int(hi)?);
                let of = t.or(u);
                let mut i = lo;
                while i < hi || *inclusive && i == hi {
                    let depth = self.vars.len();
                    self.matches(pat, Val::Int(i, of))?;
                    let done = self.round(label, body);
                    self.vars.truncate(depth);
                    if done?.is_some() {
                        break;
                    }
                    i += 1;
                }
                Ok(Val::Unit)
            }
            ExprKind::Break(label, v) => {
                let v = v.as_ref().map_or(Ok(Val::Unit), |v| self.expr(v))?;
                Err(Stop::Break(label.as_ref().map(|l| l.name.clone()), v))
            }
            ExprKind::Continue(label) => {
                Err(Stop::Continue(label.as_ref().map(|l| l.name.clone())))
            }
            ExprKind::Return(v) => {
                Err(Stop::Return(v.as_ref().map_or(Ok(Val::Unit), |v| self.expr(v))?))
            }
            ExprKind::Assign(op, place, value) => {
                let ExprKind::Path(p) = &place.kind else { return unsupported(place.span) };
                let [one] = &p.segments[..] else { return unsupported(place.span) };
                let v = match op {
                    Some(op) => self.binary(*op, place, value, e.span)?,
                    None => self.expr(value)?,
                };
                let Some(at) = self.vars.iter().rposition(|x| x.0 == one.ident.name) else {
                    return unsupported(place.span);
                };
                let v = match self.vars[at].2 {
                    Some(t) => self.typed(v, Some(t), e.span)?,
                    None => v,
                };
                self.vars[at].1 = v;
                Ok(Val::Unit)
            }
            ExprKind::Call(f, args) => {
                let ExprKind::Path(p) = &f.kind else { return unsupported(e.span) };
                self.call(p, args, e.span)
            }
            _ => unsupported(e.span),
        }
    }

    /// Runs the body of a loop once. Gives a value if the loop ends.
    fn round(&mut self, label: &Option<Ident>, body: &Block) -> Res<Option<Val>> {
        let own = |l: &Option<String>| {
            l.as_ref().is_none_or(|l| label.as_ref().is_some_and(|x| x.name == *l))
        };
        self.step(body.span)?;
        match self.block(body) {
            Ok(_) => Ok(None),
            Err(Stop::Continue(l)) if own(&l) => Ok(None),
            Err(Stop::Break(l, v)) if own(&l) => Ok(Some(v)),
            Err(e) => Err(e),
        }
    }

    fn block(&mut self, b: &Block) -> Res {
        let depth = self.vars.len();
        let v = self.stmts(b);
        self.vars.truncate(depth);
        v
    }

    fn stmts(&mut self, b: &Block) -> Res {
        let mut last = Val::Unit;
        for s in &b.stmts {
            last = Val::Unit;
            match &s.kind {
                StmtKind::Let { pat, ty, init: Some(init), els: None } => {
                    let mut v = self.expr(init)?;
                    if let Some(t) = ty {
                        let Some(of) = prim(t) else { return unsupported(t.span) };
                        v = self.typed(v, of, init.span)?;
                    }
                    if !self.matches(pat, v)? {
                        return unsupported(pat.span);
                    }
                }
                StmtKind::Expr { expr, semi } => {
                    let v = self.expr(expr)?;
                    if !semi {
                        last = v;
                    }
                }
                // Such a constant function is checked again when the program runs it.
                StmtKind::Invariant(_) | StmtKind::Decreases(_) | StmtKind::Ghost(_) => {}
                _ => return unsupported(s.span),
            }
        }
        match &b.tail {
            Some(e) => self.expr(e),
            None => Ok(last),
        }
    }

    fn matches(&mut self, p: &Pat, v: Val) -> Res<bool> {
        let int = |l: &PatLit| match (&l.lit.kind, l.negative) {
            (LitKind::Int(v, _), false) => i128::try_from(*v).ok(),
            (LitKind::Int(v, _), true) => i128::try_from(*v).ok().map(|v| -v),
            _ => None,
        };
        match (&p.kind, v) {
            (PatKind::Wild, _) => Ok(true),
            (PatKind::Paren(p), _) => self.matches(p, v),
            (PatKind::Bind { name, sub: None, .. }, _) => {
                if let Ok((Def::Const(_), _)) = self.resolve_name(name) {
                    return unsupported(p.span);
                }
                let of = if let Val::Int(_, t) = v { t } else { None };
                self.vars.push((name.name.clone(), v, of));
                Ok(true)
            }
            (PatKind::Lit(l), Val::Int(v, _)) if int(l).is_some() => Ok(int(l) == Some(v)),
            (PatKind::Lit(l), Val::Bool(v)) => match l.lit.kind {
                LitKind::Bool(b) => Ok(b == v),
                _ => unsupported(p.span),
            },
            (PatKind::Range { lo, hi, inclusive }, Val::Int(v, _)) => match (int(lo), int(hi)) {
                (Some(lo), Some(hi)) => Ok(v >= lo && (v < hi || *inclusive && v == hi)),
                _ => unsupported(p.span),
            },
            (PatKind::Or(ps), _) => {
                for p in ps {
                    if self.matches(p, v)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            _ => unsupported(p.span),
        }
    }

    fn resolve_name(&mut self, name: &Ident) -> Result<(Def, usize), ()> {
        let segments = vec![Segment { ident: name.clone(), args: Vec::new() }];
        let p = Path { global: false, segments, span: name.span };
        self.ck.resolve(self.module, &p, Ns::Value).map_err(|_| ())
    }

    fn fit(&mut self, v: Option<i128>, t: Option<IntTy>, span: Span) -> Res {
        match (v, t) {
            (Some(v), Some(t)) if fits(v, t) => Ok(Val::Int(v, Some(t))),
            (Some(v), None) => Ok(Val::Int(v, None)),
            (_, Some(t)) => fail(span, format!("computing this overflows `{}`", t.name())),
            _ => fail(span, "computing this overflows"),
        }
    }

    fn binary(&mut self, op: BinOp, a: &Expr, b: &Expr, span: Span) -> Res {
        match op {
            BinOp::And => return Ok(Val::Bool(self.bool(a)? && self.bool(b)?)),
            BinOp::Or => return Ok(Val::Bool(self.bool(a)? || self.bool(b)?)),
            BinOp::Implies => return Ok(Val::Bool(!self.bool(a)? || self.bool(b)?)),
            _ => {}
        }
        let (x, y) = (self.expr(a)?, self.expr(b)?);
        let ((x, t), (y, u)) = match (x, y) {
            (Val::Int(x, t), Val::Int(y, u)) => ((x, t), (y, u)),
            (Val::Bool(x), Val::Bool(y)) => {
                return Ok(Val::Bool(match op {
                    BinOp::Eq => x == y,
                    BinOp::Ne | BinOp::BitXor => x != y,
                    BinOp::BitAnd => x && y,
                    BinOp::BitOr => x || y,
                    _ => return unsupported(span),
                }));
            }
            _ => return unsupported(span),
        };
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let bits = t.map_or(127, |t| t.bits() as i128);
            if y < 0 || y >= bits {
                return fail(span, "this shifts by too many bits");
            }
            let v = if op == BinOp::Shr { Some(x >> y) } else { x.checked_mul(1 << y) };
            return self.fit(v, t, span);
        }
        let of = match (t, u) {
            (Some(t), Some(u)) if t != u => {
                let message = format!("expected `{}`, found `{}`", t.name(), u.name());
                let d = Diagnostic::error("E0201", b.span, message);
                return Err(Stop::Failed(Some(Box::new(d))));
            }
            _ => t.or(u),
        };
        let v = match op {
            BinOp::Add => x.checked_add(y),
            BinOp::Sub => x.checked_sub(y),
            BinOp::Mul => x.checked_mul(y),
            BinOp::Div | BinOp::Rem if y == 0 => return fail(span, "this divides by zero"),
            BinOp::Div => x.checked_div(y),
            BinOp::Rem => x.checked_rem(y),
            BinOp::BitAnd => Some(x & y),
            BinOp::BitOr => Some(x | y),
            BinOp::BitXor => Some(x ^ y),
            BinOp::Eq => return Ok(Val::Bool(x == y)),
            BinOp::Ne => return Ok(Val::Bool(x != y)),
            BinOp::Lt => return Ok(Val::Bool(x < y)),
            BinOp::Gt => return Ok(Val::Bool(x > y)),
            BinOp::Le => return Ok(Val::Bool(x <= y)),
            BinOp::Ge => return Ok(Val::Bool(x >= y)),
            _ => return unsupported(span),
        };
        self.fit(v, of, span)
    }

    fn resolve(&mut self, p: &Path) -> Res<Def> {
        match self.ck.resolve(self.module, p, Ns::Value) {
            Ok((def, n)) if n == p.segments.len() => Ok(def),
            Ok(_) => unsupported(p.span),
            Err(error) => {
                let names: Vec<&Ident> = p.segments.iter().map(|s| &s.ident).collect();
                self.ck.path_error(&error, &names);
                Err(Stop::Failed(None))
            }
        }
    }

    fn path(&mut self, p: &Path, span: Span) -> Res {
        if let [one] = &p.segments[..]
            && !p.global
        {
            let name = &one.ident.name;
            if let Some(v) = self.vars.iter().rev().find(|v| v.0 == *name) {
                return Ok(v.1);
            }
            if self.generics.iter().any(|g| g.name == *name) {
                return fail(span, format!("a type can only use `{name}` on its own"));
            }
        }
        if let [of, limit] = &p.segments[..]
            && !p.global
            && let Some(t) = IntTy::from_name(&of.ident.name)
        {
            let v = match limit.ident.name.as_str() {
                "MIN" => Some(t.min()),
                "MAX" => i128::try_from(t.max()).ok(),
                _ => None,
            };
            return v.map_or_else(|| unsupported(span), |v| Ok(Val::Int(v, Some(t))));
        }
        match self.resolve(p)? {
            Def::Const(c) if self.ck.consts[c].is_static => {
                fail(span, "a constant cannot use a `static`")
            }
            Def::Const(c) => {
                let (ast, module) = (self.ck.consts[c].ast, self.ck.consts[c].module);
                let Some(v) = &ast.value else { return unsupported(span) };
                // The type can have another name, which is known once all headers are.
                let known = match &self.ck.consts[c].ty {
                    Ty::Int(t) => Some(Some(*t)),
                    Ty::Bool => Some(None),
                    _ => None,
                };
                let Some(of) = prim(&ast.ty).or(known) else { return unsupported(span) };
                let v = self.inside(module, Vec::new(), span, |s| s.expr(v))?;
                self.typed(v, of, span)
            }
            Def::Error => Err(Stop::Failed(None)),
            _ => unsupported(span),
        }
    }

    /// Works on something of another place in the program.
    fn inside(
        &mut self,
        module: ModId,
        vars: Vec<(String, Val, Option<IntTy>)>,
        span: Span,
        f: impl FnOnce(&mut Self) -> Res,
    ) -> Res {
        if self.depth == MAX_DEPTH {
            return fail(span, "this goes too deep, or depends on itself");
        }
        let vars = std::mem::replace(&mut self.vars, vars);
        let outer = (self.module, std::mem::take(&mut self.generics));
        self.module = module;
        self.depth += 1;
        let v = f(self);
        self.depth -= 1;
        (self.module, self.generics) = outer;
        self.vars = vars;
        v
    }

    fn call(&mut self, p: &Path, args: &[Expr], span: Span) -> Res {
        let Def::Fn(id) = self.resolve(p)? else { return unsupported(span) };
        let (ast, module) = (self.ck.fns[id].ast, self.ck.fns[id].module);
        let name = &ast.name.name;
        if !ast.is_const {
            return fail(
                p.span,
                format!("`{name}` is not a `const fn`, so constants cannot call it"),
            );
        }
        let Some(body) = &ast.body else { return unsupported(span) };
        if !ast.generics.params.is_empty() {
            return unsupported(span);
        }
        if args.len() != ast.params.len() {
            let (n, m) = (ast.params.len(), args.len());
            let message = format!("expected {n} arguments, found {m}");
            let d = Diagnostic::error("E0204", span, message);
            return Err(Stop::Failed(Some(Box::new(d))));
        }
        let mut given = Vec::new();
        for (a, p) in args.iter().zip(&ast.params) {
            let ParamKind::Typed(pat, t) = &p.kind else { return unsupported(span) };
            let Some(of) = prim(t) else { return unsupported(a.span) };
            let v = self.expr(a)?;
            given.push((pat, self.typed(v, of, a.span)?));
        }
        let Some(of) = ast.ret.as_ref().and_then(prim) else { return unsupported(span) };
        self.inside(module, Vec::new(), span, |s| {
            for (pat, v) in given {
                if !s.matches(pat, v)? {
                    return unsupported(pat.span);
                }
            }
            for c in &ast.clauses {
                if let ClauseKind::Requires(r) = &c.kind
                    && !s.bool(r)?
                {
                    let message = format!("this call breaks a `requires` of `{name}`");
                    let d = Diagnostic::error("E0411", span, message).see(c.span, "written here");
                    return Err(Stop::Failed(Some(Box::new(d))));
                }
            }
            let depth = s.vars.len();
            let v = match s.block(body) {
                Err(Stop::Return(v)) => v,
                other => other?,
            };
            s.vars.truncate(depth);
            let v = s.typed(v, of, span)?;
            s.vars.push(("result".to_string(), v, None));
            for c in &ast.clauses {
                if let ClauseKind::Ensures(r) = &c.kind
                    && !s.bool(r)?
                {
                    let message = format!("this call breaks an `ensures` of `{name}`");
                    let d = Diagnostic::error("E0411", span, message).see(c.span, "written here");
                    return Err(Stop::Failed(Some(Box::new(d))));
                }
            }
            Ok(v)
        })
    }
}
