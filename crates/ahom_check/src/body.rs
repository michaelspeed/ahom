//! Checks one body: infers types, and makes borrows, dereferences and conversions explicit.

use crate::builtins::TRIED;
use crate::choices::{Kind, marked, similar};
use crate::contract::Outside;
use crate::defs::{
    Checker, ClosureDef, Def, Dep, Generic, ModId, Ns, PathError, Right, SelfKind, TyScope,
};
use crate::fail::Handler;
use crate::tir::{self, Builtin, Expr, ExprKind, FnId, FnKind, LocalId, LoopId, Shape};
use crate::traits::{Answer, Source};
use crate::ty::{
    AdtId, Cap, DROP, FN, FN_ONCE, INTO_ITERATOR, ITERATOR, IntTy, NEG, NOT, Pred, TraitRef, Ty,
    home, op_trait, trait_op,
};
use ahom_syntax::ast::{self, BinOp, Block, Cond, Ident, LitKind, StmtKind, UnOp};
use ahom_syntax::{Diagnostic, Span};
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VarKind {
    Any,
    Int,
    Float,
}

pub struct Var {
    pub kind: VarKind,
    pub value: Option<Ty>,
    pub span: Span,
}

pub struct Local {
    pub name: String,
    pub ty: Ty,
    pub mutable: bool,
    pub span: Span,
    /// Declared without a value. The first assignment is not a change.
    pub late: bool,
    /// The refined types that it was declared with.
    pub refined: Vec<usize>,
    /// Holds a service, and has no name in the program.
    pub service: bool,
    /// Its name stands for what this refers to.
    pub behind: bool,
}

pub struct LoopCx {
    label: Option<String>,
    id: LoopId,
    /// The type that `break` gives, for a `loop`.
    value: Option<Ty>,
    broken: bool,
    /// How much was deferred before it.
    defers: usize,
}

/// A condition on a type that may not be known until the end of the body.
pub enum Later {
    Has(Ty, Cap, Span, &'static str),
    Num(Ty, BinOp, Span),
    Neg(Ty, Span),
    Not(Ty, Span),
    Int(Ty, Span),
    Cast(Ty, Ty, Span),
    Sized(Ty, Span),
}

pub struct Body<'c, 'a> {
    pub ck: &'c mut Checker<'a>,
    pub vars: Vec<Var>,
    pub locals: Vec<Local>,
    pub scopes: Vec<Vec<(String, LocalId)>>,
    pub module: ModId,
    pub generics: Vec<Generic>,
    pub self_ty: Option<Ty>,
    /// Derived code can use every field of the type.
    pub derived: bool,
    pub ret: Option<Ty>,
    pub loops: Vec<LoopCx>,
    next_loop: LoopId,
    /// Where failures go. The last one is the closest.
    pub handlers: Vec<Handler>,
    /// What runs when a block is left, and whether only a failure does that.
    pub defers: Vec<(usize, bool)>,
    /// The scopes around this place, which new tasks can belong to.
    pub tasks: Vec<LocalId>,
    pub next_defer: usize,
    pub later: Vec<Later>,
    /// `None` allows every service.
    pub needs: Option<Vec<usize>>,
    /// The variables that hold services of the program. The last one counts.
    pub services: Vec<(usize, LocalId)>,
    /// Those of the system that this body uses, and what makes them when it starts.
    pub host_services: Vec<(usize, LocalId)>,
    pub host: Vec<tir::Stmt>,
    /// Their variables, which belong to the whole body even if a closure asked first.
    pub host_locals: Vec<LocalId>,
    uses: Vec<Dep>,
    /// Whether this is the value of a constant, or a `const fn`, which one may call.
    fixed: bool,
    /// Associated types that the `impl` around the body sets.
    pub assoc: HashMap<String, Ty>,
    goals: Vec<Goal>,
    /// Closures of this body, whose types can still be open.
    closures: Vec<usize>,
    /// Closures that are used in a way that asks for a certain kind.
    pub kinds: Vec<(usize, KindOf, Span)>,
    /// Inside a contract, which only looks at values.
    pub pure: bool,
    /// Whether `old(..)` has a meaning here, and the uses of it.
    pub can_old: bool,
    pub olds: Vec<Old>,
    /// The variables below this number exist when the function starts.
    pub entry: LocalId,
    /// Statements that were read as part of a loop's contract.
    pub read_clauses: Vec<Span>,
    /// Inside an assignment, which checks a refined variable afterwards.
    pub assigning: bool,
    /// How many `unsafe` blocks are around this place.
    is_unsafe: usize,
}

pub struct Old {
    pub id: LocalId,
    pub expr: Expr,
    /// Variables that belong to the expression itself.
    pub inside: std::ops::Range<LocalId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KindOf {
    Trait(FnKind),
    /// A plain function pointer, which cannot carry anything along.
    Pointer,
}

/// Something about traits that has to be true, and may also tell what a type is.
pub enum Goal {
    Holds(Pred, Span),
    /// `out` is the associated type `name`.
    Is {
        ty: Ty,
        tr: TraitRef,
        name: String,
        out: Ty,
        span: Span,
    },
}

pub fn check_fn<'a>(ck: &mut Checker<'a>, id: FnId) -> tir::Fn {
    let f = &ck.fns[id];
    let (ast, module, assoc) = (f.ast, f.module, f.assoc.clone());
    let preds: Vec<Pred> = f.outer_preds.iter().chain(&f.preds).cloned().collect();
    let is_main = module == crate::defs::ROOT && f.name == "main" && f.self_ty.is_none();
    let layer = f.layer;
    let mut allowed = f.needs.clone();
    allowed.extend(layer.iter().flat_map(|l| &ck.layers[*l].needs));
    let needs = if is_main { None } else { Some(allowed) };
    let given = if is_main { Vec::new() } else { f.needs.clone() };
    let (generics, self_ty) = (f.generics.clone(), f.self_ty.clone());
    ck.enter(&preds);
    let params: Vec<Ty> = ck.fns[id].params.iter().map(|t| ck.normalize(t)).collect();
    let ret = ck.normalize(&ck.fns[id].ret);
    let row: Vec<Ty> = ck.fns[id].fails.iter().map(|t| ck.normalize(t)).collect();
    let mut b = Body::new(ck, module, generics, self_ty, Some(ret.clone()), needs);
    b.assoc = assoc;
    b.derived = b.ck.fns[id].derived.is_some();
    // Inside the function, `impl Trait` is a type to be found out.
    let opaque = b.ck.fns[id].opaque.clone();
    let hidden = b.any(ast.name.span);
    let open =
        |t: &Ty| t.map(&mut |t| matches!(t, Ty::Opaque(f, _) if *f == id).then(|| hidden.clone()));
    let whole = open(&ret);
    let ret = crate::fail::parts(&whole).map_or(whole.clone(), |p| p.0);
    b.ret = Some(ret.clone());
    if is_main {
        // Without `fails`, it says so like any other function.
        let row = Some(row);
        b.handlers.push(Handler::Panic { what: "`main`", row });
    } else if !row.is_empty() {
        b.handlers.push(Handler::Row(row));
    }
    b.fixed = ast.is_const;
    if opaque.is_empty() {
        b.unify(&hidden, &Ty::unit());
    }
    for p in &opaque {
        let assoc = p.assoc.iter().map(|(n, t)| (n.clone(), open(t))).collect();
        let p = Pred { ty: open(&p.ty), tr: p.tr.clone(), assoc };
        b.goals.push(Goal::Holds(p, ast.ret.as_ref().map_or(ast.name.span, |t| t.span)));
    }
    let id_of = id;
    let mut pats = Vec::new();
    let mut names = Vec::new();
    for (p, ty) in ast.params.iter().zip(&params) {
        let mutable = matches!(p.kind, ast::ParamKind::SelfValue { mutable: true });
        pats.push(match &p.kind {
            ast::ParamKind::Typed(pat, _) => b.pattern(pat, ty, &mut names),
            _ => {
                let id = b.local("self", ty.clone(), mutable, p.span);
                if !b.ck.of_service(id_of) {
                    names.push(("self".to_string(), id));
                }
                let kind = tir::PatKind::Bind(id, tir::Bind::Move, None);
                tir::Pat { kind, ty: ty.clone(), span: p.span }
            }
        });
    }
    for (i, alias) in b.ck.fns[id].refined.clone() {
        if let Some(i) = i
            && let tir::PatKind::Bind(local, _, None) = pats[i].kind
        {
            b.locals[local].refined.push(alias);
        }
    }
    let mut stmts = Vec::new();
    if let Some(layer) = layer {
        let this = mk(ExprKind::Local(0), params[0].clone(), ast.name.span);
        let mut state = Vec::new();
        b.enter_layer(layer, this, &mut state, &mut stmts);
        b.scopes.push(state);
    }
    // What a caller gives comes last, and counts more than what the layer has.
    pats.extend(b.offered(&given, ast.name.span));
    b.scopes.push(names);
    b.entry = b.locals.len();
    b.can_old = true;
    let expr = match &ast.body {
        Some(block) => {
            let e = b.block(block, Some(&ret));
            let mut e = b.coerce(e, &ret);
            if !stmts.is_empty() {
                let e_ty = e.ty.clone();
                let value = b.run_defers(Some(e), 0, false, &mut stmts).map(Box::new);
                e = mk(ExprKind::Block(stmts, value), e_ty, block.span);
            }
            match whole {
                Ty::Adt(TRIED, _) => {
                    let (fields, span) = (vec![(0, e)], block.span);
                    let kind = ExprKind::Adt { adt: TRIED, variant: 0, fields, base: None };
                    mk(kind, whole.clone(), span)
                }
                _ => e,
            }
        }
        // A trait's function without a default, or one that was refused.
        None => mk(ExprKind::Error, Ty::Error, ast.name.span),
    };
    let expr = b.with_host(expr);
    let mut body = tir::Body { locals: 0, ty: whole, expr };
    b.finish(&mut pats, &mut body);
    let olds = b.fin_olds();
    let hidden = b.full(&hidden);
    if hidden.any(|t| matches!(t, Ty::Opaque(f, _) if *f == id)) {
        b.error("E0206", ast.name.span, "the type that this function returns contains itself");
    }
    let uses = std::mem::take(&mut b.uses);
    ck.fns[id].uses = uses;
    ck.fns[id].hidden = Some(hidden);
    let name = ast.name.name.clone();
    let foreign = ck.fns[id].foreign.clone();
    let (contracts, keeps) = (Vec::new(), Vec::new());
    tir::Fn {
        name,
        params: pats,
        body,
        olds,
        contracts,
        own: None,
        keeps,
        foreign,
        export: None,
        std: false,
        prelude: false,
        marks: Default::default(),
    }
}

pub fn check_const(ck: &mut Checker, id: usize) -> tir::Body {
    let c = &ck.consts[id];
    let (ast, module, self_ty) = (c.ast, c.module, c.self_ty.clone());
    let (generics, preds, assoc) = (c.generics.clone(), c.preds.clone(), c.assoc.clone());
    ck.enter(&preds);
    let ty = ck.normalize(&ck.consts[id].ty);
    let mut b = Body::new(ck, module, generics, self_ty, None, Some(Vec::new()));
    b.assoc = assoc;
    b.fixed = true;
    let Some(value) = &ast.value else {
        // Each `impl` of the trait has one.
        return tir::Body { locals: 0, expr: b.err(ast.name.span), ty };
    };
    let e = b.expr(value, Some(&ty));
    let expr = b.coerce(e, &ty);
    let mut body = tir::Body { locals: 0, ty: ty.clone(), expr };
    b.finish(&mut [], &mut body);
    let uses = std::mem::take(&mut b.uses);
    ck.consts[id].uses = uses;
    if ck.consts[id].generics.is_empty() {
        settle(ck, id, &mut body.expr);
    }
    body
}

/// What a constant refers to has to stay, so each `&value` in it becomes a `static` without a name.
fn settle(ck: &mut Checker, id: usize, e: &mut Expr) {
    fn alone(e: &mut Expr) -> bool {
        use ExprKind::*;
        !matches!(e.kind, Local(_) | Closure { .. } | Return(_) | Break(..) | Continue(_) | Error)
            && e.children().into_iter().all(alone)
    }
    for c in e.children() {
        settle(ck, id, c);
    }
    let ExprKind::Ref(false, to) = &mut e.kind else { return };
    if to.kind.is_place() || !alone(to) {
        return;
    }
    let hidden = ck.consts.len();
    let (ast, module) = (ck.consts[id].ast, ck.consts[id].module);
    let expr = std::mem::replace(&mut **to, mk(ExprKind::Error, Ty::Error, e.span));
    ck.consts.push(crate::defs::ConstDef {
        ast,
        module,
        generics: Vec::new(),
        preds: Vec::new(),
        assoc: HashMap::new(),
        in_trait: None,
        self_ty: None,
        ty: expr.ty.clone(),
        visible: Some(module),
        is_static: true,
        uses: Vec::new(),
        out: Some(tir::Body { locals: 0, ty: expr.ty.clone(), expr }),
    });
    e.kind = ExprKind::Static(hidden);
}

pub fn mk(kind: ExprKind, ty: Ty, span: Span) -> Expr {
    Expr { kind, ty, span, moves: false }
}

fn names(p: &ast::Path) -> Vec<&Ident> {
    p.segments.iter().map(|s| &s.ident).collect()
}

/// What a path in an expression stands for.
enum Value {
    Local(LocalId),
    Variant(AdtId, usize, Vec<Ty>),
    Fn(FnId, Vec<Ty>),
    Const(usize, Vec<Ty>),
    /// A constant parameter.
    Param(usize, IntTy),
    Builtin(Builtin, Ty),
    /// A function of a service.
    Service(usize, FnId),
    Error,
}

impl<'c, 'a> Body<'c, 'a> {
    pub fn new(
        ck: &'c mut Checker<'a>,
        module: ModId,
        generics: Vec<Generic>,
        self_ty: Option<Ty>,
        ret: Option<Ty>,
        needs: Option<Vec<usize>>,
    ) -> Body<'c, 'a> {
        Body {
            ck,
            vars: Vec::new(),
            locals: Vec::new(),
            scopes: Vec::new(),
            module,
            generics,
            self_ty,
            ret,
            loops: Vec::new(),
            next_loop: 0,
            handlers: Vec::new(),
            defers: Vec::new(),
            tasks: Vec::new(),
            next_defer: 0,
            later: Vec::new(),
            needs,
            services: Vec::new(),
            host_services: Vec::new(),
            host: Vec::new(),
            host_locals: Vec::new(),
            uses: Vec::new(),
            fixed: false,
            assoc: HashMap::new(),
            goals: Vec::new(),
            closures: Vec::new(),
            kinds: Vec::new(),
            pure: false,
            derived: false,
            can_old: false,
            olds: Vec::new(),
            entry: 0,
            read_clauses: Vec::new(),
            is_unsafe: 0,
            assigning: false,
        }
    }

    pub fn err(&self, span: Span) -> Expr {
        mk(ExprKind::Error, Ty::Error, span)
    }

    pub fn error(&mut self, code: &'static str, span: Span, message: impl Into<String>) {
        self.ck.error(code, span, message);
    }

    pub fn local(&mut self, name: &str, ty: Ty, mutable: bool, span: Span) -> LocalId {
        if self.ck.notes.is_some() && self.ck.source(span) == name {
            self.ck.note_declared(span, Kind::Variable);
        }
        self.locals.push(Local {
            name: name.into(),
            ty,
            mutable,
            span,
            late: false,
            refined: Vec::new(),
            service: false,
            behind: false,
        });
        self.locals.len() - 1
    }

    // Inference

    pub fn var(&mut self, kind: VarKind, span: Span) -> Ty {
        self.vars.push(Var { kind, value: None, span });
        Ty::Infer(self.vars.len() - 1)
    }

    pub fn any(&mut self, span: Span) -> Ty {
        self.var(VarKind::Any, span)
    }

    /// Looks through solved variables at the top of a type.
    pub fn at(&self, ty: &Ty) -> Ty {
        let mut ty = ty;
        while let Ty::Infer(v) = ty {
            match &self.vars[*v].value {
                Some(t) => ty = t,
                None => break,
            }
        }
        ty.clone()
    }

    /// Replaces every solved variable.
    pub fn full(&self, ty: &Ty) -> Ty {
        ty.map(&mut |t| match t {
            Ty::Infer(v) => self.vars[*v].value.as_ref().map(|t| self.full(t)),
            _ => None,
        })
    }

    pub fn show(&self, ty: &Ty) -> String {
        let ty = self.full(ty);
        if let Ty::Infer(v) = ty {
            return match self.vars[v].kind {
                VarKind::Any => "a type that is not known yet".into(),
                VarKind::Int => "an integer".into(),
                VarKind::Float => "a float".into(),
            };
        }
        self.ck.show(&ty)
    }

    /// For messages: a type in backquotes, or a description of an unknown one.
    pub fn quote(&self, ty: &Ty) -> String {
        match self.at(ty) {
            Ty::Infer(_) => self.show(ty),
            _ => format!("`{}`", self.show(ty)),
        }
    }

    pub fn unify(&mut self, a: &Ty, b: &Ty) -> bool {
        let (a, b) = (self.at(a), self.at(b));
        match (&a, &b) {
            (Ty::Error, _) | (_, Ty::Error) => true,
            (Ty::Infer(x), Ty::Infer(y)) if x == y => true,
            (Ty::Infer(x), Ty::Infer(y)) => {
                let (kx, ky) = (self.vars[*x].kind, self.vars[*y].kind);
                let (from, to) = match (kx, ky) {
                    (VarKind::Any, _) => (x, b.clone()),
                    (_, VarKind::Any) => (y, a.clone()),
                    _ if kx == ky => (x, b.clone()),
                    _ => return false,
                };
                self.vars[*from].value = Some(to);
                true
            }
            (Ty::Infer(v), t) | (t, Ty::Infer(v)) => {
                let fits = match self.vars[*v].kind {
                    VarKind::Any => !self.occurs(*v, t),
                    VarKind::Int => matches!(t, Ty::Int(_)),
                    VarKind::Float => matches!(t, Ty::Float(_)),
                };
                if fits {
                    self.vars[*v].value = Some(t.clone());
                }
                fits
            }
            (Ty::Tuple(xs), Ty::Tuple(ys)) => {
                xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
            }
            (Ty::Adt(x, xs), Ty::Adt(y, ys)) => {
                x == y && xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
            }
            (Ty::Array(x, n), Ty::Array(y, m)) => self.unify(n, m) && self.unify(x, y),
            (Ty::Closure(x, xs), Ty::Closure(y, ys)) | (Ty::Opaque(x, xs), Ty::Opaque(y, ys)) => {
                x == y && xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
            }
            (Ty::Fn(xs, a), Ty::Fn(ys, b)) => {
                xs.len() == ys.len()
                    && xs.iter().zip(ys).all(|(x, y)| self.unify(x, y))
                    && self.unify(a, b)
            }
            (Ty::Dyn(x, a), Ty::Dyn(y, b)) => {
                x.id == y.id
                    && x.args.iter().zip(&y.args).all(|(x, y)| self.unify(x, y))
                    && a.len() == b.len()
                    && a.iter().zip(b).all(|((_, x), (_, y))| self.unify(x, y))
            }
            (Ty::Assoc(x, a, n), Ty::Assoc(y, b, m)) => {
                n == m
                    && a.id == b.id
                    && self.unify(x, y)
                    && a.args.iter().zip(&b.args).all(|(x, y)| self.unify(x, y))
            }
            (Ty::Ref(m, x), Ty::Ref(n, y)) | (Ty::Ptr(m, x), Ty::Ptr(n, y)) => {
                m == n && self.unify(x, y)
            }
            (Ty::Slice(x), Ty::Slice(y))
            | (Ty::Vec(x), Ty::Vec(y))
            | (Ty::Box(x), Ty::Box(y))
            | (Ty::Range(x), Ty::Range(y))
            | (Ty::Iter(x), Ty::Iter(y)) => self.unify(x, y),
            _ => a == b,
        }
    }

    fn occurs(&self, v: usize, ty: &Ty) -> bool {
        let mut found = false;
        self.full(ty).map(&mut |t| {
            found |= *t == Ty::Infer(v);
            None
        });
        found
    }

    /// A type from a header, with its parameters replaced and its associated types worked out.
    pub fn inst(&mut self, ty: &Ty, args: &[Ty], span: Span) -> Ty {
        let ty = self.full(&ty.subst(args));
        if !ty.any(|t| matches!(t, Ty::Assoc(..))) {
            return ty;
        }
        let ty = self.ck.normalize(&ty);
        let mut open = Vec::new();
        let vars = &mut self.vars;
        let out = ty.map(&mut |t| match t {
            Ty::Assoc(on, tr, name) if on.is_open() || tr.args.iter().any(Ty::is_open) => {
                vars.push(Var { kind: VarKind::Any, value: None, span });
                let out = Ty::Infer(vars.len() - 1);
                let (ty, tr, name) = ((**on).clone(), tr.clone(), name.clone());
                open.push(Goal::Is { ty, tr, name, out: out.clone(), span });
                Some(out)
            }
            // The missing trait is reported by the goal that comes with the bound.
            Ty::Assoc(on, tr, _) if self.ck.solve(on, tr) == Answer::No => Some(Ty::Error),
            _ => None,
        });
        self.goals.extend(open);
        out
    }

    pub fn inst_pred(&mut self, p: &Pred, args: &[Ty], span: Span) -> Pred {
        Pred {
            ty: self.inst(&p.ty, args, span),
            tr: TraitRef {
                id: p.tr.id,
                args: p.tr.args.iter().map(|t| self.inst(t, args, span)).collect(),
            },
            assoc: p.assoc.iter().map(|(n, t)| (n.clone(), self.inst(t, args, span))).collect(),
        }
    }

    /// Asks for everything that a list of bounds says about `args`.
    fn require(&mut self, preds: &[Pred], args: &[Ty], span: Span) {
        for p in preds {
            let p = self.inst_pred(p, args, span);
            self.goals.push(Goal::Holds(p, span));
        }
    }

    fn full_ref(&self, tr: &TraitRef) -> TraitRef {
        TraitRef { id: tr.id, args: tr.args.iter().map(|t| self.full(t)).collect() }
    }

    /// Settles the goals that can be settled, which may solve open types.
    pub fn progress(&mut self) {
        let mut moved = true;
        while std::mem::take(&mut moved) {
            self.sync_closures();
            for g in std::mem::take(&mut self.goals) {
                match self.pursue(g) {
                    Ok(()) => moved = true,
                    Err(g) => self.goals.push(g),
                }
            }
        }
    }

    /// Tells the solver what is known about the types of closures.
    pub fn sync_closures(&mut self) {
        for &id in &self.closures {
            let c = &self.ck.closures[id];
            let params = c.params.iter().map(|t| self.full(t)).collect();
            let ret = self.full(&c.ret);
            (self.ck.closures[id].params, self.ck.closures[id].ret) = (params, ret);
        }
    }

    /// Whether an `impl` fits where its trait gets a number whose type is open. A reference is none.
    fn takes_number(&self, s: &Source, tr: &TraitRef) -> bool {
        let Source::Impl(i, _) = s else { return true };
        let of = self.ck.trait_impls[*i].of_trait.as_ref().unwrap();
        of.args.iter().zip(&tr.args).all(|(own, given)| self.may_be(own, given))
    }

    fn may_be(&self, own: &Ty, given: &Ty) -> bool {
        match (own, self.at(given)) {
            (Ty::Ref(..), Ty::Infer(v)) => self.vars[v].kind == VarKind::Any,
            (Ty::Tuple(a), Ty::Tuple(b)) => a.iter().zip(&b).all(|(a, b)| self.may_be(a, b)),
            _ => true,
        }
    }

    fn pursue(&mut self, g: Goal) -> Result<(), Goal> {
        let (ty, tr, span) = match &g {
            Goal::Holds(p, span) => (self.full(&p.ty), self.full_ref(&p.tr), *span),
            Goal::Is { ty, tr, span, .. } => (self.full(ty), self.full_ref(tr), *span),
        };
        let ty = self.ck.normalize(&ty);
        let source = match self.ck.solve(&ty, &tr) {
            Answer::Yes(s) => s,
            Answer::Maybe(mut found) => {
                if found.len() > 1 {
                    found.retain(|s| self.takes_number(s, &tr));
                }
                // With one candidate left, its shape is what the open types must be.
                let call = (FN..=FN_ONCE).contains(&tr.id);
                let open = call || ty.is_open() || tr.args.iter().any(Ty::is_open);
                match &found[..] {
                    [s] if open && !matches!(ty, Ty::Infer(_)) => self.commit(s, &ty, &tr, span),
                    _ => {}
                }
                return Err(g);
            }
            Answer::No => {
                match &g {
                    Goal::Holds(..) => self.refused(&ty, &tr, span),
                    // The bound that makes the name usable is a goal of its own.
                    Goal::Is { out, .. } => {
                        self.unify(out, &Ty::Error);
                    }
                }
                return Ok(());
            }
        };
        self.commit(&source, &ty, &tr, span);
        if (FN..=FN_ONCE).contains(&tr.id) {
            self.sync_closures();
            let mut kind = [FnKind::Fn, FnKind::Mut, FnKind::Once][tr.id - FN];
            let mut at = &ty;
            while let Ty::Ref(..) | Ty::Box(_) = at {
                (kind, at) = match at {
                    Ty::Ref(false, t) => (FnKind::Fn, t),
                    Ty::Ref(true, t) => (kind.min(FnKind::Mut), t),
                    Ty::Box(t) => (kind, t),
                    _ => unreachable!(),
                };
            }
            if let (Ty::Closure(id, _), Goal::Holds(..)) = (at, &g) {
                self.kinds.push((*id, KindOf::Trait(kind), span));
            }
        }
        let tr = self.full_ref(&tr);
        match g {
            Goal::Holds(p, _) => {
                for (name, wanted) in &p.assoc {
                    let found = self.ck.project(&ty, &tr, name);
                    if !self.unify(wanted, &found) {
                        let message = format!(
                            "`{}::{name}` is {} here, not {}",
                            self.show(&ty),
                            self.quote(&found),
                            self.quote(wanted)
                        );
                        self.error("E0201", span, message);
                    }
                }
            }
            Goal::Is { name, out, .. } => {
                let found = self.ck.project(&ty, &tr, &name);
                if !self.unify(&out, &found) {
                    self.mismatch(span, &out, &found);
                }
            }
        }
        Ok(())
    }

    /// Makes the open arguments of a trait those of the chosen candidate.
    fn commit(&mut self, s: &Source, ty: &Ty, tr: &TraitRef, span: Span) {
        let args = match s {
            Source::Given(p) => p.tr.args.clone(),
            Source::Impl(i, _) => {
                let def = &self.ck.trait_impls[*i];
                let (n, on) = (def.generics, def.ty.clone());
                let of = def.of_trait.clone().unwrap();
                let vars: Vec<Ty> = (0..n).map(|_| self.any(span)).collect();
                self.unify(&on.subst(&vars), ty);
                let args: Vec<Ty> = of.args.iter().map(|t| t.subst(&vars)).collect();
                for (a, b) in args.iter().zip(&tr.args) {
                    self.unify(a, b);
                }
                // Variables that stay open are not the program's.
                for v in &vars {
                    if matches!(self.at(v), Ty::Infer(_)) && !tr.args.iter().any(Ty::is_open) {
                        self.unify(v, &Ty::Error);
                    }
                }
                return;
            }
            Source::Builtin if (FN..=FN_ONCE).contains(&tr.id) => match self.ck.callable(ty) {
                Some((params, _)) => vec![Ty::Tuple(params)],
                None => return,
            },
            Source::Builtin => {
                let shift = trait_op(tr.id).is_some_and(|o| matches!(o, BinOp::Shl | BinOp::Shr));
                if shift { return } else { vec![ty.clone(); tr.args.len()] }
            }
        };
        for (a, b) in args.iter().zip(&tr.args) {
            self.unify(b, a);
        }
    }

    /// Reports a type that lacks a trait.
    pub fn refused(&mut self, ty: &Ty, tr: &TraitRef, span: Span) {
        if ty.any(|t| *t == Ty::Error) || tr.args.contains(&Ty::Error) {
            return;
        }
        let name = self.show(ty);
        let sign = match trait_op(tr.id) {
            Some(op) => Some(op.text()),
            None if tr.id == NEG => Some("-"),
            None if tr.id == NOT => Some("!"),
            None => None,
        };
        let shown = self.ck.show_trait(&self.full_ref(tr));
        let message = match (sign, tr.args.first()) {
            (Some(s), Some(rhs)) if rhs != ty => {
                format!("`{s}` does not work on `{name}` and `{}`", self.show(rhs))
            }
            (Some(s), _) => format!("`{s}` does not work on `{name}`"),
            _ => format!("`{name}` does not have `{shown}`"),
        };
        let mut d = Diagnostic::error("E0205", span, message);
        let derive = Cap::of(tr.id).filter(|c| *c != Cap::Display);
        d = match (ty, derive) {
            (Ty::Adt(..), Some(cap)) => d.help(format!("add `#[derive({})]` to it", cap.name())),
            (Ty::Param(_, n), _) if sign.is_none() => {
                d.help(format!("add the bound `{n}: {shown}`"))
            }
            (Ty::Param(_, n), _) => {
                let name = &self.ck.traits[tr.id].name;
                d.help(format!("add a bound, such as `{n}: {name}<Output = {n}>`"))
            }
            (Ty::Adt(..), _) => d.help(format!("implement `{shown}` for it")),
            _ => d,
        };
        self.ck.diags.push(d);
    }

    pub fn mismatch(&mut self, span: Span, wanted: &Ty, found: &Ty) {
        let message = format!("expected {}, found {}", self.quote(wanted), self.quote(found));
        let mut d = Diagnostic::error("E0201", span, message);
        let (w, f) = (self.at(wanted), self.at(found));
        d = match (&w, &f) {
            (Ty::Int(_) | Ty::Float(_), Ty::Int(_) | Ty::Float(_)) => {
                d.help(format!("numbers do not convert by themselves; add `as {}`", self.show(&w)))
            }
            (Ty::String, Ty::Ref(_, t)) if self.at(t) == Ty::Str => {
                d.help("add `.to_string()` to make a `String`")
            }
            (Ty::Ref(m, t), _) if self.full(t) == self.full(&f) => {
                d.help(format!("borrow it with `{}`", if *m { "&mut " } else { "&" }))
            }
            (Ty::Ref(false, t), Ty::Vec(_) | Ty::Array(..) | Ty::String)
                if matches!(self.at(t), Ty::Slice(_) | Ty::Str) =>
            {
                d.help("borrow it with `&`")
            }
            (_, t) if t.is_unit() => d.help("a `;` after the last expression drops its value"),
            _ => d,
        };
        self.ck.diags.push(d);
    }

    /// Makes `e` fit `wanted`, by borrowing or converting it where the language allows that.
    pub fn coerce(&mut self, mut e: Expr, wanted: &Ty) -> Expr {
        let to = self.at(wanted);
        let from = self.at(&e.ty);
        if from == Ty::Never {
            return e;
        }
        if let (Ty::Ref(false, t), ExprKind::Text(_)) = (&to, &e.kind)
            && self.at(t) == Ty::Str
        {
            let span = e.span;
            let r = mk(ExprKind::Ref(false, Box::new(e)), Ty::String.shared(), span);
            return mk(ExprKind::Unsize(Box::new(r)), Ty::str_ref(), span);
        }
        if let (Ty::Ptr(false, t), Ty::Ptr(true, u)) | (Ty::Ptr(false, t), Ty::Ref(_, u)) =
            (&to, &from)
            && self.unify(t, u)
        {
            let span = e.span;
            return mk(ExprKind::Cast(Box::new(e)), to, span);
        }
        if let (Ty::Ptr(true, t), Ty::Ref(true, u)) = (&to, &from)
            && self.unify(t, u)
        {
            let span = e.span;
            return mk(ExprKind::Cast(Box::new(e)), to, span);
        }
        if let (Ty::Fn(params, ret), Ty::Closure(id, _)) = (&to, &from) {
            self.sync_closures();
            let (ps, r) = self.ck.callable(&from).unwrap();
            let same =
                ps.len() == params.len() && ps.iter().zip(params).all(|(a, b)| self.unify(a, b));
            if !same || !self.unify(&r, ret) {
                let found = Ty::Fn(ps, Box::new(r));
                self.mismatch(e.span, wanted, &found);
                return self.err(e.span);
            }
            self.kinds.push((*id, KindOf::Pointer, e.span));
            let span = e.span;
            return mk(ExprKind::Unsize(Box::new(e)), to, span);
        }
        if let (Ty::Box(goal), Ty::Box(inner)) = (&to, &from)
            && let (Ty::Dyn(..), false) =
                (self.at(goal), matches!(self.at(inner), Ty::Dyn(..) | Ty::Infer(_) | Ty::Error))
        {
            return self.to_dyn(e, inner, to.clone());
        }
        if let (Ty::Ref(m_to, to_inner), Ty::Ref(m_from, from_inner)) = (&to, &from)
            && (*m_from || !m_to)
        {
            let span = e.span;
            let goal = self.at(to_inner);
            let mut inner = self.at(from_inner);
            if matches!(goal, Ty::Infer(_))
                && m_from == m_to
                && !*m_from
                && self.unify(to_inner, from_inner)
            {
                return e;
            }
            if let Ty::Dyn(..) = goal {
                let mut end = inner.clone();
                while let Ty::Ref(_, t) | Ty::Box(t) = end {
                    end = self.at(&t);
                }
                self.close_number(&end);
                if !matches!(self.at(&end), Ty::Dyn(..) | Ty::Infer(_) | Ty::Error) {
                    let ty = Ty::Ref(*m_to, Box::new(inner.clone()));
                    let place = mk(ExprKind::Deref(Box::new(e)), inner.clone(), span);
                    let e = mk(ExprKind::Ref(*m_to, Box::new(place)), ty, span);
                    return self.to_dyn(e, &inner, to.clone());
                }
            }
            // `&mut` is borrowed again rather than moved, and `&&T` works as `&T`.
            let mut derefs = 0;
            let mut place = mk(ExprKind::Deref(Box::new(e.clone())), inner.clone(), span);
            loop {
                let next = match (&inner, &goal) {
                    (Ty::Ref(_, _), Ty::Ref(_, _)) | (Ty::Box(_), Ty::Box(_)) => break,
                    (_, Ty::Infer(_)) => break,
                    (Ty::Ref(m, t), _) if *m || !m_to => self.at(t),
                    (Ty::Box(t), _) => self.at(t),
                    _ => break,
                };
                derefs += 1;
                place = mk(ExprKind::Deref(Box::new(place)), next.clone(), span);
                inner = next;
            }
            let unsized_to = match (&inner, &goal) {
                (Ty::String, Ty::Str) => Some(Ty::Str),
                (Ty::Vec(t) | Ty::Array(t, _), Ty::Slice(u)) => {
                    if !self.unify(u, t) {
                        self.mismatch(span, wanted, &from);
                        return self.err(span);
                    }
                    Some(goal.clone())
                }
                _ => None,
            };
            let reborrow = *m_from && e.kind.is_place() || derefs > 0 || m_from != m_to;
            if reborrow || unsized_to.is_some() {
                let ty = Ty::Ref(*m_to, Box::new(inner.clone()));
                e = mk(ExprKind::Ref(*m_to, Box::new(place)), ty, span);
            }
            if let Some(t) = unsized_to {
                return mk(ExprKind::Unsize(Box::new(e)), Ty::Ref(*m_to, Box::new(t)), span);
            }
            if !self.unify(&inner, &goal) {
                self.mismatch(span, wanted, &from);
                return self.err(span);
            }
            return e;
        }
        if !self.unify(&from, &to) {
            self.mismatch(e.span, wanted, &from);
            return self.err(e.span);
        }
        e
    }

    /// Gives an open number its default type, where more would have to be known.
    fn close_number(&mut self, ty: &Ty) {
        if let Ty::Infer(v) = self.at(ty) {
            match self.vars[v].kind {
                VarKind::Int => self.unify(ty, &Ty::Int(IntTy::I32)),
                VarKind::Float => self.unify(ty, &Ty::Float(64)),
                VarKind::Any => false,
            };
        }
    }

    /// Turns a reference or box into one of a `dyn Trait`.
    pub fn to_dyn(&mut self, e: Expr, inner: &Ty, to: Ty) -> Expr {
        let span = e.span;
        let (Ty::Ref(_, goal) | Ty::Box(goal)) = &to else { unreachable!() };
        let Ty::Dyn(tr, assoc) = self.full(goal) else { unreachable!() };
        self.goals.push(Goal::Holds(Pred { ty: inner.clone(), tr, assoc }, span));
        self.later.push(Later::Sized(inner.clone(), span));
        self.progress();
        mk(ExprKind::ToDyn(Box::new(e), 0), to, span)
    }

    pub fn check(&mut self, e: &'a ast::Expr, wanted: &Ty) -> Expr {
        let e = self.expr(e, Some(wanted));
        self.coerce(e, wanted)
    }

    // Statements

    pub fn scoped<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        self.scopes.push(Vec::new());
        let out = f(self);
        self.scopes.pop();
        out
    }

    pub fn bind_names(&mut self, names: Vec<(String, LocalId)>) {
        self.scopes.last_mut().unwrap().extend(names);
    }

    pub fn block(&mut self, b: &'a Block, wanted: Option<&Ty>) -> Expr {
        let module = self.module;
        let items: Vec<&'a ast::Item> = b
            .stmts
            .iter()
            .filter_map(|s| if let StmtKind::Item(i) = &s.kind { Some(&**i) } else { None })
            .collect();
        if !items.is_empty() {
            self.module = self.ck.declare_block(module, items.into_iter());
        }
        let out = self.scoped(|s| {
            let first = s.defers.len();
            let mut stmts = Vec::new();
            let mut diverges = false;
            for stmt in &b.stmts {
                let Some(stmt) = s.stmt(stmt) else { continue };
                diverges |= match &stmt {
                    tir::Stmt::Let { init, .. } => s.at(&init.ty) == Ty::Never,
                    tir::Stmt::Expr(e) => s.at(&e.ty) == Ty::Never,
                    _ => false,
                };
                stmts.push(stmt);
            }
            let (tail, ty) = match &b.tail {
                Some(e) => {
                    let mut e = s.expr(e, wanted);
                    if let Some(w) = wanted {
                        e = s.coerce(e, w);
                    }
                    let ty = e.ty.clone();
                    (Some(Box::new(e)), ty)
                }
                None => (None, Ty::unit()),
            };
            let ty = if diverges && tail.is_none() { Ty::Never } else { ty };
            let tail = match s.at(&ty) {
                Ty::Never => tail,
                _ => s.run_defers(tail.map(|e| *e), first, false, &mut stmts).map(Box::new),
            };
            s.defers.truncate(first);
            mk(ExprKind::Block(stmts, tail), ty, b.span)
        });
        self.module = module;
        out
    }

    fn stmt(&mut self, s: &'a ast::Stmt) -> Option<tir::Stmt> {
        match &s.kind {
            StmtKind::Let { pat, ty, init, els } => {
                let mut refined = Vec::new();
                let ty = ty.as_ref().map(|t| {
                    let (resolved, met) = self.refined_ty(t);
                    refined = met;
                    self.ck.sized(&resolved, t.span);
                    resolved
                });
                let Some(init) = init else {
                    let ty = ty.unwrap_or_else(|| self.any(pat.span));
                    let mut names = Vec::new();
                    let bound = self.pattern(pat, &ty, &mut names);
                    self.bind_names(names);
                    let tir::PatKind::Bind(local, _, None) = bound.kind else {
                        self.error(
                            "E0002",
                            pat.span,
                            "a `let` without a value needs a single name",
                        );
                        return None;
                    };
                    let l = &mut self.locals[local];
                    (l.refined, l.late) = (refined, true);
                    let mutable = l.mutable;
                    return Some(tir::Stmt::Declare { local, mutable, span: s.span });
                };
                let init = match &ty {
                    Some(t) => self.check(init, t),
                    None => self.expr(init, None),
                };
                let init = self.refine(init, &refined);
                let ty = ty.unwrap_or_else(|| init.ty.clone());
                let els = els.as_ref().map(|b| {
                    let e = self.block(b, Some(&Ty::Never));
                    if !matches!(self.at(&e.ty), Ty::Never | Ty::Error) {
                        let d = Diagnostic::error("E0302", b.span, "this `else` must leave")
                            .help("end it with `return`, `break`, `continue` or `panic(..)`");
                        self.ck.diags.push(d);
                    }
                    e
                });
                let mut names = Vec::new();
                let pat = self.pattern(pat, &ty, &mut names);
                if let tir::PatKind::Bind(id, _, None) = pat.kind {
                    self.locals[id].refined = refined;
                }
                self.bind_names(names);
                Some(tir::Stmt::Let { pat, init, els })
            }
            StmtKind::Item(_) => None,
            StmtKind::Expr { expr, semi } => {
                let e = if *semi { self.expr(expr, None) } else { self.check(expr, &Ty::unit()) };
                Some(tir::Stmt::Expr(e))
            }
            StmtKind::Defer { on_failure, expr } => Some(self.defer(*on_failure, expr, s.span)),
            StmtKind::Invariant(_) | StmtKind::Decreases(_) => {
                if !self.read_clauses.contains(&s.span) {
                    let message = "this belongs at the start of a loop's body";
                    self.error("E0002", s.span, message);
                }
                None
            }
            StmtKind::Ghost(_) => {
                self.ck.later(s.span, "ghost code is", 6);
                None
            }
        }
    }

    // Names

    pub fn ty(&mut self, t: &ast::Type) -> Ty {
        let (ty, met) = self.refined_ty(t);
        if let [alias, ..] = met[..] {
            let name = &self.ck.aliases[alias].ast.name.name;
            let message = format!("the refined type `{name}` cannot stand here");
            let d = Diagnostic::error("E0205", t.span, message)
                .help("it can be the whole type of a parameter, result, struct field or `let`");
            self.ck.diags.push(d);
        }
        ty
    }

    fn refined_ty(&mut self, t: &ast::Type) -> (Ty, Vec<usize>) {
        let vars = &mut self.vars;
        let mut infer = |span: Span| {
            vars.push(Var { kind: VarKind::Any, value: None, span });
            Ty::Infer(vars.len() - 1)
        };
        let mut scope = TyScope {
            module: self.module,
            generics: &self.generics,
            self_ty: self.self_ty.as_ref(),
            preds: self.ck.env.clone(),
            assoc: Some(&self.assoc),
            unnamed: None,
            result_of: None,
            infer: Some(&mut infer),
        };
        self.ck.refined_ty(t, &mut scope)
    }

    fn generic_arg(&mut self, a: &ast::GenericArg, of: Option<IntTy>, span: Span) -> Ty {
        match (a, of) {
            (ast::GenericArg::Type(t), None) => self.ty(t),
            (ast::GenericArg::Type(t), Some(_)) if matches!(t.kind, ast::TypeKind::Infer) => {
                self.any(span)
            }
            _ => {
                let mut scope = TyScope::new(self.module, &self.generics);
                self.ck.generic_arg(a, of, &mut scope)
            }
        }
    }

    fn def_ty(&mut self, def: Def, args: &[ast::GenericArg], span: Span) -> Option<Ty> {
        let vars = &mut self.vars;
        let mut infer = |span: Span| {
            vars.push(Var { kind: VarKind::Any, value: None, span });
            Ty::Infer(vars.len() - 1)
        };
        let mut scope = TyScope {
            module: self.module,
            generics: &self.generics,
            self_ty: self.self_ty.as_ref(),
            preds: self.ck.env.clone(),
            assoc: Some(&self.assoc),
            unnamed: None,
            result_of: None,
            infer: Some(&mut infer),
        };
        self.ck.def_ty(def, args, span, &mut scope)
    }

    /// What the name of a variable stands for.
    fn variable(&self, id: LocalId, span: Span) -> Expr {
        let l = &self.locals[id];
        let e = mk(ExprKind::Local(id), l.ty.clone(), span);
        match &l.ty {
            Ty::Ref(_, t) if l.behind => mk(ExprKind::Deref(Box::new(e)), (**t).clone(), span),
            _ => e,
        }
    }

    pub fn find_local(&self, name: &str) -> Option<LocalId> {
        let all = self.scopes.iter().rev().flat_map(|s| s.iter().rev());
        all.into_iter().find(|(n, _)| n == name).map(|(_, id)| *id)
    }

    fn lookup(&mut self, p: &ast::Path) -> Value {
        if self.ck.notes.is_some() && p.segments.last().is_some_and(|s| marked(&s.ident.name)) {
            let names: Vec<&str> = p.segments.iter().map(|s| s.ident.name.as_str()).collect();
            self.choose_name(&names);
        }
        let v = self.find(p);
        if self.ck.notes.is_some()
            && let Some(last) = p.segments.last()
        {
            let from = last.ident.span;
            match v {
                // The `result` of a function and the `self` of a refined type are not declared
                // anywhere, and have the place of something else.
                Value::Local(id)
                    if matches!(last.ident.name.as_str(), "result" | "self")
                        && !self.is_declared(id, &last.ident.name) => {}
                Value::Local(id) => self.ck.note_link(from, self.locals[id].span, Kind::Variable),
                Value::Fn(id, _) if p.segments.len() > 1 => self.ck.note_def(from, Def::Fn(id)),
                Value::Const(id, _) if p.segments.len() > 1 => {
                    self.ck.note_def(from, Def::Const(id))
                }
                _ => {}
            }
        }
        v
    }

    /// Whether the place of a variable has its name, as in `self` or `&mut self`.
    fn is_declared(&self, id: LocalId, name: &str) -> bool {
        let text = self.ck.source(self.locals[id].span);
        text.rsplit([' ', '&']).next() == Some(name)
    }

    fn lone_layer(&mut self, span: Span) -> Value {
        let d = Diagnostic::error("E0501", span, "a layer is not a value")
            .help("it stands in the first braces of `provide { .. } { .. }`");
        self.ck.diags.push(d);
        Value::Error
    }

    fn find(&mut self, p: &ast::Path) -> Value {
        if let [one] = &p.segments[..]
            && !p.global
            && one.args.is_empty()
            && let Some(id) = self.find_local(&one.ident.name)
        {
            return Value::Local(id);
        }
        if let [one] = &p.segments[..]
            && !p.global
            && let Some(i) = self.generics.iter().rposition(|g| g.name == one.ident.name)
            && let Some(of) = self.generics[i].of
        {
            return Value::Param(i, of);
        }
        let first = &p.segments[0];
        if first.ident.name == "Self" && !p.global {
            let Some(ty) = self.self_ty.clone() else {
                self.error("E0101", p.span, "`Self` has a meaning only inside an `impl`");
                return Value::Error;
            };
            return match &p.segments[1..] {
                [] => match &ty {
                    Ty::Adt(id, args) if !self.ck.adts[*id].is_enum => {
                        Value::Variant(*id, 0, args.clone())
                    }
                    _ => {
                        self.error("E0101", p.span, "`Self` is not a value here");
                        Value::Error
                    }
                },
                [name] => self.associated(&ty, name, p.span),
                [_, more, ..] => {
                    self.error("E0101", more.ident.span, "this path is too long");
                    Value::Error
                }
            };
        }
        if let [on, name] = &p.segments[..]
            && !p.global
            && let Some(i) =
                self.generics.iter().rposition(|g| g.name == on.ident.name && g.of.is_none())
        {
            return self.associated(&Ty::Param(i, on.ident.name.clone()), name, p.span);
        }
        let resolved = self.ck.resolve(self.module, p, Ns::Value);
        match resolved {
            Ok((Def::Service(s), n)) => match self.service_path(s, &p.segments[n..], p) {
                Some(Def::Fn(f)) => Value::Service(s, f),
                Some(Def::Layer(_)) => self.lone_layer(p.span),
                _ => Value::Error,
            },
            Ok((def, n)) if n == p.segments.len() => {
                let args = &p.segments[n - 1].args;
                match def {
                    Def::Variant(id, v) => {
                        // Arguments can stand on the enum or on the variant.
                        let args = match p.segments.len() {
                            1 => args,
                            n if args.is_empty() => &p.segments[n - 2].args,
                            _ => args,
                        };
                        match self.def_ty(Def::Adt(id), args, p.span) {
                            Some(Ty::Adt(id, args)) => Value::Variant(id, v, args),
                            _ => Value::Error,
                        }
                    }
                    Def::Fn(f) => {
                        let args = self.fn_args(f, Vec::new(), args, p.span);
                        Value::Fn(f, args)
                    }
                    Def::Layer(_) => self.lone_layer(p.span),
                    Def::Const(c) => Value::Const(c, Vec::new()),
                    Def::Builtin(Builtin::SizeOf) => match &args[..] {
                        [ast::GenericArg::Type(t)] => {
                            let ty = self.ty(t);
                            self.ck.sized(&ty, t.span);
                            Value::Builtin(Builtin::SizeOf, ty)
                        }
                        _ => {
                            let message = "write the type, as in `size_of::<i32>()`";
                            self.error("E0204", p.span, message);
                            Value::Error
                        }
                    },
                    Def::Builtin(b) if b.is_host() && !self.ck.is_std(self.module) => {
                        self.ck.path_error(&PathError::Missing(0), &names(p));
                        Value::Error
                    }
                    Def::Builtin(b) => Value::Builtin(b, Ty::Error),
                    Def::Mod(_) => {
                        let message = match &names(p)[..] {
                            [one] if one.name == "self" => {
                                "`self` exists only in a function that takes it".to_string()
                            }
                            _ => "this is a module, not a value".to_string(),
                        };
                        self.error("E0101", p.span, message);
                        Value::Error
                    }
                    _ => Value::Error,
                }
            }
            Ok((def, n)) => {
                if n + 1 < p.segments.len() {
                    self.ck.path_error(&PathError::Missing(n), &names(p));
                    return Value::Error;
                }
                if let Def::Trait(id) = def {
                    return self.trait_item(id, None, &p.segments[n], p.span);
                }
                match self.def_ty(def, &p.segments[n - 1].args, p.span) {
                    Some(ty) => self.associated(&ty, &p.segments[n], p.span),
                    None => {
                        if def != Def::Error {
                            self.ck.path_error(&PathError::Missing(n), &names(p));
                        }
                        Value::Error
                    }
                }
            }
            Err(e) => {
                // A type where a value belongs deserves a better message.
                if let Ok((Def::Adt(id), n)) = self.ck.resolve(self.module, p, Ns::Type)
                    && n == p.segments.len()
                {
                    let name = self.ck.adts[id].name.clone();
                    let d = Diagnostic::error(
                        "E0101",
                        p.span,
                        format!("`{name}` is a type, not a value"),
                    );
                    self.ck.diags.push(d);
                    return Value::Error;
                }
                self.ck.path_error(&e, &names(p));
                let known = self.scopes.iter().flatten().map(|s| s.0.as_str());
                let name = names(p)[0].name.as_str();
                if let (PathError::Missing(0), Some(near)) = (e, similar(name, known))
                    && !marked(name)
                    && let Some(d) = self.ck.diags.last_mut()
                    && d.notes.iter().all(|n| !n.1.starts_with("write "))
                {
                    d.notes = vec![(None, format!("did you mean `{near}`?"))];
                }
                Value::Error
            }
        }
    }

    /// Type arguments for a call: those of the `impl`, then the function's own.
    pub fn fn_args(
        &mut self,
        f: FnId,
        mut args: Vec<Ty>,
        given: &[ast::GenericArg],
        span: Span,
    ) -> Vec<Ty> {
        let wanted = self.ck.fns[f].generics.len() - args.len();
        let named = wanted - self.ck.fns[f].unnamed;
        if !given.is_empty() && given.len() != named {
            let message = format!("expected {named} type arguments, found {}", given.len());
            self.error("E0204", span, message);
        }
        for i in 0..wanted {
            args.push(match given.get(i) {
                Some(a) => {
                    let of = self.ck.fns[f].generics[args.len()].of;
                    self.generic_arg(a, of, span)
                }
                _ => self.any(span),
            });
        }
        args
    }

    /// Finds the `impl` that has a name, along with that `impl`'s type arguments.
    fn find_impl(&mut self, ty: &Ty, name: &str, span: Span) -> Option<(bool, usize, Vec<Ty>)> {
        let found: Vec<(Ty, usize, bool, usize)> = self
            .ck
            .impls
            .get(&home(ty)?)?
            .iter()
            .filter_map(|i| {
                let f = i.fns.get(name).map(|f| (true, *f));
                let (is_fn, id) = f.or_else(|| i.consts.get(name).map(|c| (false, *c)))?;
                Some((i.ty.clone(), i.generics, is_fn, id))
            })
            .collect();
        let several = found.len() > 1;
        for (impl_ty, n, is_fn, id) in found {
            // An `impl` that is passed over must not leave variables that nothing solves.
            if several && !could_match(&impl_ty.subst(&vec![Ty::Error; n]), &self.full(ty)) {
                continue;
            }
            let args: Vec<Ty> = (0..n).map(|_| self.any(span)).collect();
            if self.unify(&impl_ty.subst(&args), ty) {
                return Some((is_fn, id, args));
            }
        }
        None
    }

    fn associated(&mut self, ty: &Ty, name: &ast::Segment, span: Span) -> Value {
        let text = &name.ident.name;
        if let Ty::Adt(id, args) = ty
            && self.ck.adts[*id].is_enum
            && let Some(v) = self.ck.adts[*id].variants.iter().position(|v| v.name == *text)
        {
            return Value::Variant(*id, v, args.clone());
        }
        if let Some((is_fn, id, args)) = self.find_impl(ty, text, span) {
            let visible = if is_fn { self.ck.fns[id].visible } else { self.ck.consts[id].visible };
            self.seen(visible, &name.ident);
            if !is_fn {
                return Value::Const(id, args);
            }
            let args = self.fn_args(id, args, &name.args, span);
            return Value::Fn(id, args);
        }
        if let Some(b) = crate::builtins::associated(ty, text) {
            return Value::Builtin(b, ty.clone());
        }
        match &self.find_trait(ty, text, false, span)[..] {
            [] => {}
            [tr] => return self.trait_item(tr.id, Some((ty.clone(), tr.clone())), name, span),
            several => {
                self.ambiguous(text, &several.to_vec(), name.ident.span);
                return Value::Error;
            }
        }
        if *ty != Ty::Error {
            let message = format!("`{}` has nothing named `{text}`", self.show(ty));
            self.error("E0207", name.ident.span, message);
        }
        Value::Error
    }

    /// The traits of `ty` that have something named `name`.
    pub fn find_trait(&mut self, ty: &Ty, name: &str, method: bool, span: Span) -> Vec<TraitRef> {
        let ty = self.ck.normalize(&self.full(ty));
        let has = |s: &Self, id: usize| {
            let t = &s.ck.traits[id];
            match t.fns.get(name) {
                Some(f) => !method || s.ck.fns[*f].self_kind.is_some(),
                None => !method && t.consts.contains_key(name),
            }
        };
        let mut out: Vec<TraitRef> = Vec::new();
        for p in self.ck.env.iter().cloned().chain(self.ck.own_bounds(&ty)) {
            if p.ty == ty && has(self, p.tr.id) && !out.contains(&p.tr) {
                out.push(p.tr);
            }
        }
        if !out.is_empty() {
            return out;
        }
        for id in 0..self.ck.traits.len() {
            if !has(self, id) {
                continue;
            }
            let n = self.ck.traits[id].generics.len() - 1;
            let tr = TraitRef { id, args: (0..n).map(|_| self.any(span)).collect() };
            let fits = match self.ck.solve(&ty, &tr) {
                // `&T` has what `T` has, but the method is better found on `T` itself.
                Answer::Yes(Source::Builtin) => !matches!(ty, Ty::Ref(..)),
                Answer::Yes(_) => true,
                Answer::Maybe(found) => !found.is_empty(),
                Answer::No => false,
            };
            if fits {
                out.push(tr);
            } else {
                // Nothing will ever use these.
                for a in &tr.args {
                    if let Ty::Infer(v) = a {
                        self.vars[*v].value = Some(Ty::Error);
                    }
                }
            }
        }
        // Traits that this module knows by name go first, and `std` comes last. So a new trait
        // there never gets in the way of a program.
        for closer in
            [(|s, tr| s.ck.has_in_scope(s.module, tr)) as fn(&Self, usize) -> bool, |s, tr| {
                !s.ck.is_std(s.ck.traits[tr].module)
            }]
        {
            if out.len() > 1 && out.iter().any(|t| closer(self, t.id)) {
                out.retain(|t| closer(self, t.id));
            }
        }
        out
    }

    fn ambiguous(&mut self, name: &str, found: &[TraitRef], span: Span) {
        let list: Vec<String> =
            found.iter().map(|t| format!("`{}`", self.ck.traits[t.id].name)).collect();
        let message = format!("`{name}` could come from {}", list.join(" or "));
        let first = &self.ck.traits[found[0].id].name;
        let d = Diagnostic::error("E0207", span, message)
            .help(format!("name the trait, as in `{first}::{name}(..)`"));
        self.ck.diags.push(d);
    }

    /// `Trait::name`, for the type `on` or one that is still open.
    fn trait_item(
        &mut self,
        id: usize,
        on: Option<(Ty, TraitRef)>,
        name: &ast::Segment,
        span: Span,
    ) -> Value {
        let mut args = match on {
            Some((ty, tr)) => std::iter::once(ty).chain(tr.args).collect(),
            None => Vec::new(),
        };
        for _ in args.len()..self.ck.traits[id].generics.len() {
            args.push(self.any(span));
        }
        let t = &self.ck.traits[id];
        let f = t.fns.get(&name.ident.name).copied();
        let c = t.consts.get(&name.ident.name).copied();
        match (f, c) {
            (Some(f), _) => {
                let args = self.fn_args(f, args, &name.args, span);
                Value::Fn(f, args)
            }
            (_, Some(c)) => Value::Const(c, args),
            _ => {
                let message = format!("`{}` has nothing named `{}`", t.name, name.ident.name);
                self.error("E0207", name.ident.span, message);
                Value::Error
            }
        }
    }

    pub fn seen(&mut self, visible: Option<ModId>, name: &Ident) {
        if !self.derived && !self.ck.can_see(visible, self.module) {
            let d = Diagnostic::error("E0103", name.span, format!("`{}` is private", name.name))
                .help("mark it `pub` to use it from here");
            self.ck.diags.push(d);
        }
    }

    // Expressions

    pub fn expr(&mut self, e: &'a ast::Expr, wanted: Option<&Ty>) -> Expr {
        let span = e.span;
        use ast::ExprKind as A;
        match &e.kind {
            A::Lit(l) => self.lit(l),
            A::Text(parts) => {
                let mut out = Vec::new();
                for p in parts {
                    out.push(match p {
                        ast::StrPart::Text(s) => tir::TextPart::Text(s.clone()),
                        ast::StrPart::Expr { expr, debug } => {
                            let v = self.expr(expr, None);
                            let cap = if *debug { Cap::Debug } else { Cap::Display };
                            self.later.push(Later::Has(v.ty.clone(), cap, v.span, "text"));
                            // Text only looks at the value.
                            let ty = v.ty.clone().shared();
                            let v = mk(ExprKind::Ref(false, Box::new(v)), ty, expr.span);
                            tir::TextPart::Value { expr: v, debug: *debug }
                        }
                    });
                }
                mk(ExprKind::Text(out), Ty::String, span)
            }
            A::Path(p) => self.path(p, span),
            A::Struct { path, fields, base } => {
                self.struct_lit(path, fields, base.as_deref(), span)
            }
            A::Tuple(es) => {
                let wanted = wanted.map(|t| self.at(t));
                let mut out = Vec::new();
                for (i, e) in es.iter().enumerate() {
                    let w = match &wanted {
                        Some(Ty::Tuple(ts)) if ts.len() == es.len() => Some(&ts[i]),
                        _ => None,
                    };
                    let mut e = self.expr(e, w);
                    if let Some(w) = w {
                        e = self.coerce(e, w);
                    }
                    out.push(e);
                }
                let ty = Ty::Tuple(out.iter().map(|e| e.ty.clone()).collect());
                mk(ExprKind::Tuple(out), ty, span)
            }
            A::Paren(e) => self.expr(e, wanted),
            A::Array(es) => {
                let item = self.item_type(wanted, span);
                let es: Vec<Expr> = es.iter().map(|e| self.check(e, &item)).collect();
                let n = es.len() as u64;
                mk(ExprKind::Array(es), Ty::array(item, n), span)
            }
            A::Repeat(e, n) => {
                let item = self.item_type(wanted, span);
                let e = self.check(e, &item);
                let n = self.ck.length(n, self.module, &self.generics);
                if n.len().is_none_or(|n| n > 1) {
                    self.later.push(Later::Has(item.clone(), Cap::Copy, e.span, "repeat"));
                }
                let ty = Ty::Array(Box::new(item), Box::new(n));
                mk(ExprKind::Repeat(Box::new(e)), ty, span)
            }
            A::Unary(op, inner) => self.unary(*op, inner, wanted, span),
            A::Ref(m, inner) => {
                let w = match wanted.map(|t| self.at(t)) {
                    Some(Ty::Ref(_, t)) if !matches!(self.at(&t), Ty::Slice(_) | Ty::Str) => {
                        Some(*t)
                    }
                    _ => None,
                };
                let inner = self.expr(inner, w.as_ref());
                if *m {
                    self.need_mut(&inner);
                }
                let ty = Ty::Ref(*m, Box::new(inner.ty.clone()));
                mk(ExprKind::Ref(*m, Box::new(inner)), ty, span)
            }
            A::Binary(op, a, b) => self.binary(*op, a, b, wanted, span),
            A::Assign(op, place, value) => self.assign(*op, place, value, span),
            A::Range { lo, hi, inclusive } => {
                let item = self.any(span);
                let end = |s: &mut Self, e: &'a Option<Box<ast::Expr>>| {
                    e.as_ref().map(|e| Box::new(s.check(e, &item)))
                };
                let (lo, hi) = (end(self, lo), end(self, hi));
                if lo.is_some() || hi.is_some() {
                    self.later.push(Later::Int(item.clone(), span));
                }
                let kind = ExprKind::Range { lo, hi, inclusive: *inclusive };
                mk(kind, Ty::Range(Box::new(item)), span)
            }
            A::Cast(e, t) => {
                let (to, refined) = self.refined_ty(t);
                let mut e = self.expr(e, None);
                let pointer = matches!(to, Ty::Ptr(..));
                match (self.at(&e.ty), &to) {
                    (Ty::Ref(m, from), Ty::Ptr(n, t)) if m || !n => drop(self.unify(t, &from)),
                    (Ty::Ref(..), Ty::Ptr(..)) => {}
                    _ => e = self.peel(e),
                }
                // `300 as u16` is a `u16` literal, but a variable keeps its own type.
                let literal = match &e.kind {
                    ExprKind::Unary(_, e) => matches!(e.kind, ExprKind::Int(_)),
                    kind => matches!(kind, ExprKind::Int(_)),
                };
                if let (Ty::Infer(v), Ty::Int(_) | Ty::Ptr(..)) = (self.at(&e.ty), &to)
                    && literal
                    && self.vars[v].kind == VarKind::Int
                {
                    let number = if pointer { Ty::Int(IntTy::Usize) } else { to.clone() };
                    self.unify(&e.ty, &number);
                }
                if let (Ty::Adt(id, _), Ty::Int(_)) = (self.at(&e.ty), &to)
                    && !self.ck.adts[id].values.is_empty()
                    && self.ck.adts[id].variants.iter().all(|v| v.shape == Shape::Unit)
                {
                    let e = self.number_of(e, id, to, span);
                    return self.refine(e, &refined);
                }
                self.later.push(Later::Cast(e.ty.clone(), to.clone(), span));
                let e = mk(ExprKind::Cast(Box::new(e)), to, span);
                self.refine(e, &refined)
            }
            A::Call(f, args) => {
                let e = self.call(f, args, wanted, span);
                self.handled(e)
            }
            A::MethodCall { recv, name, targs, args } => {
                let e = self.method(recv, name, targs, args, span);
                self.handled(e)
            }
            A::Field(e, name) => self.field(e, name, span),
            A::Index(e, i) => self.index(e, i, span),
            A::Block(b) => self.block(b, wanted),
            A::If { cond, then, els } => self.scoped(|s| {
                let cond = s.cond(cond, span);
                let Some(els) = els else {
                    let before = s.ck.diags.len();
                    let then = s.block(then, Some(&Ty::unit()));
                    let then = s.coerce(then, &Ty::unit());
                    if s.ck.diags[before..].iter().any(Diagnostic::is_error) {
                        return s.err(span);
                    }
                    let kind = ExprKind::If(Box::new(cond), Box::new(then), None);
                    return mk(kind, Ty::unit(), span);
                };
                let then = s.block(then, wanted);
                // The names of an `if let` end here.
                s.scopes.last_mut().unwrap().clear();
                let els = s.expr(els, wanted.or(Some(&then.ty)).filter(|t| **t != Ty::Never));
                let (then, els, ty) = s.join(then, els, wanted);
                let kind = ExprKind::If(Box::new(cond), Box::new(then), Some(Box::new(els)));
                mk(kind, ty, span)
            }),
            A::Match(subject, arms) => self.match_expr(subject, arms, wanted, span),
            A::Loop { label, body } => {
                let value = wanted.cloned().unwrap_or_else(|| self.any(span));
                let check = self.loop_check(body);
                let (id, broken, body) = self.in_loop(label, Some(value.clone()), |s| {
                    let b = s.block(body, None);
                    s.coerce(b, &Ty::unit())
                });
                if !broken && matches!(self.at(&value), Ty::Infer(_)) {
                    self.unify(&value, &Ty::Never);
                }
                let ty = if broken { value } else { Ty::Never };
                let Some(check) = check else {
                    return mk(ExprKind::Loop(id, Box::new(body)), ty, span);
                };
                let (start, body) = checked(check, body);
                let e = mk(ExprKind::Loop(id, Box::new(body)), ty.clone(), span);
                mk(ExprKind::Block(vec![start], Some(Box::new(e))), ty, span)
            }
            A::While { label, cond, body } => self.scoped(|s| {
                let check = s.loop_check(body);
                let cond = s.cond(cond, span);
                let (id, _, body) = s.in_loop(label, None, |s| {
                    let b = s.block(body, None);
                    s.coerce(b, &Ty::unit())
                });
                let Some(check) = check else {
                    let kind = ExprKind::While(id, Box::new(cond), Box::new(body));
                    return mk(kind, Ty::unit(), span);
                };
                // The check comes before the condition, so it also runs after the last turn.
                let (start, cond) = checked(check, cond);
                let e = mk(ExprKind::While(id, Box::new(cond), Box::new(body)), Ty::unit(), span);
                mk(ExprKind::Block(vec![start], Some(Box::new(e))), Ty::unit(), span)
            }),
            A::For { label, pat, iter, body } => {
                let iter = self.expr(iter, None);
                let iter = match self.at(&iter.ty) {
                    // Walking a `&mut` borrows it again instead of using it up.
                    Ty::Ref(true, t) if iter.kind.is_place() => {
                        let s = iter.span;
                        let p = mk(ExprKind::Deref(Box::new(iter)), (*t).clone(), s);
                        mk(ExprKind::Ref(true, Box::new(p)), Ty::Ref(true, t), s)
                    }
                    _ => iter,
                };
                let iter = self.walked(iter);
                let item = self.iterated(&iter);
                let by_next = self.by_next(&iter.ty) && item != Ty::Error;
                self.scoped(|s| {
                    let mut names = Vec::new();
                    let pat = s.pattern(pat, &item, &mut names);
                    s.bind_names(names);
                    let check = s.loop_check(body);
                    let (id, _, mut body) = s.in_loop(label, None, |s| {
                        let b = s.block(body, None);
                        s.coerce(b, &Ty::unit())
                    });
                    let mut stmts = Vec::new();
                    if let Some(check) = check {
                        let (start, inner) = checked(check, body);
                        stmts.push(start);
                        body = inner;
                    }
                    let e = if by_next {
                        s.next_loop_expr(id, pat, iter, body, span)
                    } else {
                        let (iter, body) = (Box::new(iter), Box::new(body));
                        mk(ExprKind::For { id, pat, iter, body }, Ty::unit(), span)
                    };
                    if stmts.is_empty() {
                        return e;
                    }
                    mk(ExprKind::Block(stmts, Some(Box::new(e))), Ty::unit(), span)
                })
            }
            A::Break(label, value) => {
                let Some(at) = self.find_loop(label, span, "break") else {
                    return self.err(span);
                };
                self.loops[at].broken = true;
                let id = self.loops[at].id;
                let ty = self.loops[at].value.clone();
                let value = match (value, ty) {
                    (Some(v), Some(ty)) => Some(self.check(v, &ty)),
                    (Some(v), None) => {
                        self.error("E0201", v.span, "only `loop` can give a value to `break`");
                        None
                    }
                    (None, Some(ty)) => {
                        if !self.unify(&ty, &Ty::unit()) {
                            self.mismatch(span, &ty, &Ty::unit());
                        }
                        None
                    }
                    (None, None) => None,
                };
                let from = self.loops[at].defers;
                self.leave(value, from, false, span, |v| ExprKind::Break(id, v))
            }
            A::Continue(label) => match self.find_loop(label, span, "continue") {
                Some(at) => {
                    let (id, from) = (self.loops[at].id, self.loops[at].defers);
                    self.leave(None, from, false, span, |_| ExprKind::Continue(id))
                }
                None => self.err(span),
            },
            A::Return(value) => {
                let Some(ret) = self.ret.clone() else {
                    self.error("E0002", span, "there is nothing to return from here");
                    return self.err(span);
                };
                let value = match value {
                    Some(v) => Some(self.check(v, &ret)),
                    None => {
                        if !self.unify(&ret, &Ty::unit()) {
                            self.mismatch(span, &ret, &Ty::unit());
                        }
                        None
                    }
                };
                self.give_back(value, span)
            }
            A::Unsafe(b) => {
                if self.fixed {
                    self.not_fixed(span, "a constant cannot use unsafe code");
                }
                self.ck.may(self.module, Right::Unsafe, span);
                self.is_unsafe += 1;
                let e = self.block(b, wanted);
                self.is_unsafe -= 1;
                e
            }
            A::Closure { is_move, params, ret, body } => {
                self.closure(*is_move, params, ret.as_ref(), body, wanted, span)
            }
            A::Question(e) => self.question(e, span),
            A::Catch(e, arms) => self.catch(e, arms, wanted, span),
            A::Try(b) => self.try_expr(b, wanted, span),
            A::Fail(e) => self.fail(e, span),
            A::Provide(layers, b) => self.provide(layers, b, wanted, span),
            A::Scope(b) => self.scope(b, wanted, span),
            A::Race(ways) => self.race(ways, wanted, span),
        }
    }

    fn item_type(&mut self, wanted: Option<&Ty>, span: Span) -> Ty {
        match wanted.map(|t| self.at(t)) {
            Some(Ty::Array(t, _)) => *t,
            _ => self.any(span),
        }
    }

    pub fn lit(&mut self, l: &ast::Lit) -> Expr {
        let (kind, ty) = match &l.kind {
            LitKind::Int(v, suffix) => {
                let ty = match suffix {
                    Some(s) => Ty::Int(IntTy::from_name(s).unwrap()),
                    None => self.var(VarKind::Int, l.span),
                };
                (ExprKind::Int(*v as i128), ty)
            }
            LitKind::Float(text, suffix) => {
                let ty = match suffix.as_deref() {
                    Some("f32") => Ty::Float(32),
                    Some(_) => Ty::Float(64),
                    None => self.var(VarKind::Float, l.span),
                };
                (ExprKind::Float(text.parse().unwrap_or(0.0)), ty)
            }
            LitKind::Bool(b) => (ExprKind::Bool(*b), Ty::Bool),
            LitKind::Char(c) => (ExprKind::Char(*c), Ty::Char),
            LitKind::Str(s) => (ExprKind::Str(s.clone()), Ty::str_ref()),
        };
        mk(kind, ty, l.span)
    }

    fn cond(&mut self, conds: &'a [Cond], span: Span) -> Expr {
        let mut out: Option<Expr> = None;
        for c in conds {
            let e = match c {
                Cond::Expr(e) => self.check(e, &Ty::Bool),
                Cond::Let(p, e) => {
                    let e = self.expr(e, None);
                    let ty = e.ty.clone();
                    let mut names = Vec::new();
                    let p = self.pattern(p, &ty, &mut names);
                    self.bind_names(names);
                    mk(ExprKind::Let(p, Box::new(e)), Ty::Bool, span)
                }
            };
            out = Some(match out {
                None => e,
                Some(a) => {
                    let span = a.span.to(e.span);
                    mk(ExprKind::Binary(BinOp::And, Box::new(a), Box::new(e)), Ty::Bool, span)
                }
            });
        }
        out.unwrap()
    }

    /// `e?` unwraps `Some` and `Ok`, and returns `None` and `Err` from the function.
    /// Gives two branches one type.
    fn join(&mut self, a: Expr, b: Expr, wanted: Option<&Ty>) -> (Expr, Expr, Ty) {
        let ty = match wanted {
            Some(t) => t.clone(),
            None if self.at(&a.ty) == Ty::Never => b.ty.clone(),
            None => a.ty.clone(),
        };
        let never = self.at(&a.ty) == Ty::Never && self.at(&b.ty) == Ty::Never;
        let (a, b) = (self.coerce(a, &ty), self.coerce(b, &ty));
        (a, b, if never { Ty::Never } else { ty })
    }

    fn match_expr(
        &mut self,
        subject: &'a ast::Expr,
        arms: &'a [ast::Arm],
        wanted: Option<&Ty>,
        span: Span,
    ) -> Expr {
        let subject = self.expr(subject, None);
        let ty = subject.ty.clone();
        let mut result = wanted.cloned();
        let mut out = Vec::new();
        for arm in arms {
            let arm = self.arm(arm, &ty, &mut result, |p| p);
            out.push(arm);
        }
        let never = out.iter().all(|a| self.at(&a.body.ty) == Ty::Never);
        let ty = match result {
            Some(t) if !never => t,
            _ => Ty::Never,
        };
        mk(ExprKind::Match(Box::new(subject), out), ty, span)
    }

    /// One arm of a `match` or `catch`. The first one with a value decides the type of all.
    pub fn arm(
        &mut self,
        arm: &'a ast::Arm,
        ty: &Ty,
        result: &mut Option<Ty>,
        wrap: impl FnOnce(tir::Pat) -> tir::Pat,
    ) -> tir::Arm {
        self.scoped(|s| {
            let mut names = Vec::new();
            let pat = wrap(s.pattern(&arm.pat, ty, &mut names));
            s.bind_names(names);
            let guard = arm.guard.as_ref().map(|g| s.check(g, &Ty::Bool));
            let mut body = s.expr(&arm.body, result.as_ref());
            if s.at(&body.ty) != Ty::Never {
                match result {
                    Some(t) => body = s.coerce(body, t),
                    None => *result = Some(body.ty.clone()),
                }
            }
            tir::Arm { pat, guard, body }
        })
    }

    pub fn new_loop(&mut self) -> LoopId {
        self.next_loop += 1;
        self.next_loop - 1
    }

    fn in_loop(
        &mut self,
        label: &Option<Ident>,
        value: Option<Ty>,
        f: impl FnOnce(&mut Self) -> Expr,
    ) -> (LoopId, bool, Expr) {
        let (id, defers) = (self.new_loop(), self.defers.len());
        let label = label.as_ref().map(|l| l.name.clone());
        self.loops.push(LoopCx { label, id, value, broken: false, defers });
        let body = f(self);
        let cx = self.loops.pop().unwrap();
        (id, cx.broken, body)
    }

    fn find_loop(&mut self, label: &Option<Ident>, span: Span, word: &str) -> Option<usize> {
        let Some(l) = label else {
            if self.loops.is_empty() {
                self.error("E0101", span, format!("`{word}` outside of a loop"));
                return None;
            }
            return Some(self.loops.len() - 1);
        };
        let at = self.loops.iter().rposition(|c| c.label.as_ref() == Some(&l.name));
        if at.is_none() {
            self.error("E0101", l.span, format!("no loop here has the label `'{}`", l.name));
        }
        at
    }

    /// Whether `for` has to call `next` on a type that it can walk.
    pub fn by_next(&self, ty: &Ty) -> bool {
        match self.at(ty) {
            Ty::Range(_) | Ty::Vec(_) | Ty::Array(..) | Ty::Iter(_) | Ty::Error => false,
            Ty::Ref(_, t) => !matches!(self.at(&t), Ty::Vec(_) | Ty::Array(..) | Ty::Slice(_)),
            _ => true,
        }
    }

    /// Makes an iterator from a value of a type that implements only `IntoIterator`.
    pub fn walked(&mut self, iter: Expr) -> Expr {
        let ty = self.ck.normalize(&self.full(&iter.ty));
        let has = |s: &Self, id| {
            let tr = TraitRef { id, args: Vec::new() };
            !matches!(s.ck.solve(&ty, &tr), Answer::No)
        };
        if matches!(ty, Ty::Infer(_)) || !self.by_next(&ty) {
            return iter;
        }
        if has(self, ITERATOR) || !has(self, INTO_ITERATOR) {
            return iter;
        }
        let span = iter.span;
        let tr = TraitRef { id: INTO_ITERATOR, args: Vec::new() };
        let out = Ty::Assoc(Box::new(ty.clone()), tr.clone(), "Iter".into());
        self.require(&[Pred { ty: ty.clone(), tr, assoc: Vec::new() }], &[], span);
        let out = self.inst(&out, &[], span);
        let into = self.ck.traits[INTO_ITERATOR].fns["into_iter"];
        mk(ExprKind::Call(into, vec![ty], vec![iter]), out, span)
    }

    /// The items of a type that implements `Iterator` in Ahom.
    fn iterator_item(&mut self, ty: &Ty, span: Span) -> Option<Ty> {
        let ty = self.ck.normalize(&self.full(ty));
        let known = matches!(ty, Ty::Infer(_) | Ty::Iter(_) | Ty::Range(_));
        let tr = TraitRef { id: ITERATOR, args: Vec::new() };
        if known || matches!(self.ck.solve(&ty, &tr), Answer::No) {
            return None;
        }
        let item = Ty::Assoc(Box::new(ty.clone()), tr.clone(), "Item".into());
        self.require(&[Pred { ty, tr, assoc: Vec::new() }], &[], span);
        Some(self.inst(&item, &[], span))
    }

    /// `for` over a type that implements `Iterator`: calls `next` until it gives `None`.
    fn next_loop_expr(
        &mut self,
        id: LoopId,
        pat: tir::Pat,
        iter: Expr,
        body: Expr,
        span: Span,
    ) -> Expr {
        let (ty, at) = (iter.ty.clone(), iter.span);
        let items = self.local("items", ty.clone(), true, at);
        let kind = tir::PatKind::Bind(items, tir::Bind::Move, None);
        let bind = tir::Pat { kind, ty: ty.clone(), span: at };
        let place = mk(ExprKind::Local(items), ty.clone(), at);
        let place = self.borrow(place, true);
        let next = self.ck.traits[ITERATOR].fns["next"];
        let option = Ty::Adt(crate::builtins::OPTION, vec![pat.ty.clone()]);
        let next = mk(ExprKind::Call(next, vec![ty], vec![place]), option.clone(), at);
        let arm = |pat, body| tir::Arm { pat, guard: None, body };
        let pat_span = pat.span;
        let some = tir::PatKind::Variant(crate::builtins::OPTION, 1, vec![pat]);
        let some = tir::Pat { kind: some, ty: option.clone(), span: pat_span };
        let none = tir::PatKind::Variant(crate::builtins::OPTION, 0, Vec::new());
        let none = tir::Pat { kind: none, ty: option, span: pat_span };
        let end = mk(ExprKind::Break(id, None), Ty::Never, at);
        let arms = vec![arm(some, body), arm(none, end)];
        let turn = mk(ExprKind::Match(Box::new(next), arms), Ty::unit(), span);
        let e = mk(ExprKind::Loop(id, Box::new(turn)), Ty::unit(), span);
        let init = tir::Stmt::Let { pat: bind, init: iter, els: None };
        mk(ExprKind::Block(vec![init], Some(Box::new(e))), Ty::unit(), span)
    }

    pub fn iterated(&mut self, iter: &Expr) -> Ty {
        let ty = self.at(&iter.ty);
        match &ty {
            Ty::Range(t) => {
                if let ExprKind::Range { lo: None, .. } = iter.kind {
                    self.error("E0201", iter.span, "a loop needs to know where the range starts");
                }
                return (**t).clone();
            }
            Ty::Vec(t) | Ty::Array(t, _) | Ty::Iter(t) => return (**t).clone(),
            Ty::Ref(m, t) => {
                if let Ty::Vec(t) | Ty::Array(t, _) | Ty::Slice(t) = self.at(t) {
                    return Ty::Ref(*m, t);
                }
            }
            Ty::Error | Ty::Never => return Ty::Error,
            _ => {}
        }
        if let Some(item) = self.iterator_item(&ty, iter.span) {
            return item;
        }
        let mut d =
            Diagnostic::error("E0201", iter.span, format!("`for` cannot walk {}", self.quote(&ty)));
        d = match &ty {
            Ty::String => d.help("pick the parts with `.chars()` or `.bytes()`"),
            Ty::Ref(_, t) if matches!(self.at(t), Ty::Str | Ty::String) => {
                d.help("pick the parts with `.chars()` or `.bytes()`")
            }
            Ty::Int(_) => d.help("write a range, such as `0..n`"),
            _ => d,
        };
        self.ck.diags.push(d);
        Ty::Error
    }

    fn unary(&mut self, op: UnOp, inner: &'a ast::Expr, wanted: Option<&Ty>, span: Span) -> Expr {
        if op == UnOp::Deref {
            let e = self.expr(inner, None);
            return match self.at(&e.ty) {
                Ty::Ref(_, t) | Ty::Box(t) => mk(ExprKind::Deref(Box::new(e)), *t, span),
                Ty::Ptr(_, t) => {
                    self.dangerous(span, "following a raw pointer");
                    mk(ExprKind::Deref(Box::new(e)), *t, span)
                }
                Ty::Error => self.err(span),
                _ => {
                    let message = format!("{} is not a reference", self.quote(&e.ty));
                    self.error("E0201", span, message);
                    self.err(span)
                }
            };
        }
        let e = self.expr(inner, wanted);
        let e = self.peel(e);
        self.settle_ty(&e.ty);
        if is_user(&self.at(&e.ty)) {
            return self.op_call(if op == UnOp::Neg { NEG } else { NOT }, vec![e], span);
        }
        let ty = e.ty.clone();
        self.later.push(match op {
            UnOp::Neg => Later::Neg(ty.clone(), span),
            _ => Later::Not(ty.clone(), span),
        });
        // A negative literal is one number, so that `-128i8` fits.
        if let (UnOp::Neg, ExprKind::Int(v), ast::ExprKind::Lit(_)) = (op, &e.kind, &inner.kind) {
            let inner = mk(ExprKind::Int(*v), ty.clone(), e.span);
            return mk(ExprKind::Unary(op, Box::new(inner)), ty, span);
        }
        mk(ExprKind::Unary(op, Box::new(e)), ty, span)
    }

    /// Operators look through references.
    pub fn peel(&mut self, mut e: Expr) -> Expr {
        while let Ty::Ref(_, t) = self.at(&e.ty) {
            if self.at(&t) == Ty::Str {
                break;
            }
            let span = e.span;
            e = mk(ExprKind::Deref(Box::new(e)), *t, span);
        }
        e
    }

    fn binary(
        &mut self,
        op: BinOp,
        a: &'a ast::Expr,
        b: &'a ast::Expr,
        wanted: Option<&Ty>,
        span: Span,
    ) -> Expr {
        if matches!(op, BinOp::And | BinOp::Or | BinOp::Implies) {
            let (a, b) = (self.check(a, &Ty::Bool), self.check(b, &Ty::Bool));
            return mk(ExprKind::Binary(op, Box::new(a), Box::new(b)), Ty::Bool, span);
        }
        let shift = matches!(op, BinOp::Shl | BinOp::Shr);
        let a = self.expr(a, if op.is_comparison() { None } else { wanted });
        let a = self.peel(a);
        let hint = if shift { None } else { Some(a.ty.clone()) };
        let b = self.expr(b, hint.as_ref());
        let b = self.peel(b);
        let (at, bt) = (self.at(&a.ty), self.at(&b.ty));
        if op.is_comparison() {
            let text = |s: &Self, t: &Ty| match t {
                Ty::String | Ty::Str => true,
                Ty::Ref(_, t) => s.at(t) == Ty::Str,
                _ => false,
            };
            let both_text = text(self, &at) && text(self, &bt);
            if !both_text && !self.unify(&at, &bt) {
                self.mismatch(b.span, &at, &bt);
                return mk(ExprKind::Error, Ty::Bool, span);
            }
            let cap = if matches!(op, BinOp::Eq | BinOp::Ne) { Cap::Eq } else { Cap::Ord };
            self.later.push(Later::Has(at, cap, span, op.text()));
            // Comparing only looks at the values.
            let look = |e: Expr| {
                let (ty, s) = (e.ty.clone().shared(), e.span);
                Box::new(mk(ExprKind::Ref(false, Box::new(e)), ty, s))
            };
            return mk(ExprKind::Binary(op, look(a), look(b)), Ty::Bool, span);
        }
        if is_user(&at) || is_user(&bt) {
            return self.op_call(op_trait(op), vec![a, b], span);
        }
        if shift {
            self.later.push(Later::Int(bt, b.span));
        } else if !self.unify(&at, &bt) {
            self.mismatch(b.span, &at, &bt);
            return self.err(span);
        }
        self.later.push(Later::Num(at.clone(), op, span));
        mk(ExprKind::Binary(op, Box::new(a), Box::new(b)), at, span)
    }

    /// An operator whose meaning comes from an `impl`.
    fn op_call(&mut self, id: usize, args: Vec<Expr>, span: Span) -> Expr {
        let f = *self.ck.traits[id].fns.values().next().unwrap();
        let targs: Vec<Ty> = args.iter().map(|e| e.ty.clone()).collect();
        self.check_fixed(f, span);
        let (_, ret) = self.signature(f, &targs, span);
        self.progress();
        mk(ExprKind::Call(f, targs, args), ret, span)
    }

    fn assign(
        &mut self,
        op: Option<BinOp>,
        place: &'a ast::Expr,
        value: &'a ast::Expr,
        span: Span,
    ) -> Expr {
        if let (None, ast::ExprKind::Tuple(_)) = (op, &place.kind) {
            let mut sets = Vec::new();
            let (pat, ty) = self.assign_parts(place, &mut sets);
            let init = self.check(value, &ty);
            let mut stmts = vec![tir::Stmt::Let { pat, init, els: None }];
            stmts.extend(sets.into_iter().map(tir::Stmt::Expr));
            return mk(ExprKind::Block(stmts, None), Ty::unit(), span);
        }
        let refined = self.refined_root(place);
        let outer = std::mem::replace(&mut self.assigning, refined.is_some());
        let e = self.assign_to(op, place, value, span);
        self.assigning = outer;
        match refined {
            Some(id) => self.assigned(id, e, place.span),
            None => e,
        }
    }

    /// The variable of a refined type that an assignment changes, if it does that.
    fn refined_root(&self, place: &ast::Expr) -> Option<LocalId> {
        let mut root = place;
        while let ast::ExprKind::Field(e, _) | ast::ExprKind::Paren(e) = &root.kind {
            root = e;
        }
        let ast::ExprKind::Path(p) = &root.kind else { return None };
        let [one] = &p.segments[..] else { return None };
        self.find_local(&one.ident.name).filter(|id| !self.locals[*id].refined.is_empty())
    }

    /// Checks a variable of a refined type again after `e` changed it.
    fn assigned(&mut self, id: LocalId, e: Expr, at: Span) -> Expr {
        let span = e.span;
        let l = &self.locals[id];
        let (ty, name, aliases) = (l.ty.clone(), l.name.clone(), l.refined.clone());
        let mut stmts = vec![tir::Stmt::Expr(e)];
        for a in aliases {
            let c = self.refinement(a, mk(ExprKind::Local(id), ty.clone(), at), &name);
            let check = mk(ExprKind::Assert(Box::new(c)), Ty::unit(), span);
            stmts.push(tir::Stmt::Expr(check));
        }
        mk(ExprKind::Block(stmts, None), Ty::unit(), span)
    }

    /// `(a, b) = x` takes `x` apart with a pattern, and then sets each place.
    fn assign_parts(&mut self, place: &'a ast::Expr, sets: &mut Vec<Expr>) -> (tir::Pat, Ty) {
        let span = place.span;
        let pat = |kind, ty: &Ty| tir::Pat { kind, ty: ty.clone(), span };
        match &place.kind {
            ast::ExprKind::Paren(e) => return self.assign_parts(e, sets),
            ast::ExprKind::Tuple(parts) => {
                let parts = parts.iter().map(|p| self.assign_parts(p, sets));
                let (pats, tys): (Vec<_>, Vec<_>) = parts.unzip();
                let ty = Ty::Tuple(tys);
                return (pat(tir::PatKind::Tuple(pats), &ty), ty);
            }
            ast::ExprKind::Path(p) if p.segments.len() == 1 && p.segments[0].ident.name == "_" => {
                let ty = self.any(span);
                return (pat(tir::PatKind::Wild, &ty), ty);
            }
            _ => {}
        }
        let refined = self.refined_root(place);
        let outer = std::mem::replace(&mut self.assigning, refined.is_some());
        let target = self.target(place, false);
        self.assigning = outer;
        let Some(target) = target else {
            return (pat(tir::PatKind::Wild, &Ty::Error), Ty::Error);
        };
        let ty = target.ty.clone();
        let id = self.local("part", ty.clone(), false, span);
        let value = mk(ExprKind::Local(id), ty.clone(), span);
        let set = ExprKind::Assign(None, Box::new(target), Box::new(value));
        let set = mk(set, Ty::unit(), span);
        sets.push(match refined {
            Some(r) => self.assigned(r, set, span),
            None => set,
        });
        (pat(tir::PatKind::Bind(id, tir::Bind::Move, None), &ty), ty)
    }

    /// A place that can be changed.
    fn target(&mut self, place: &'a ast::Expr, through: bool) -> Option<Expr> {
        let target = self.expr(place, None);
        if !target.kind.is_place() {
            if !matches!(target.kind, ExprKind::Error) {
                self.error("E0401", place.span, "this is not something that can be assigned to");
            }
            return None;
        }
        let target = if through { self.peel(target) } else { target };
        // Whether a late variable gets only one value is checked along with moves.
        let late = matches!(target.kind, ExprKind::Local(id) if self.locals[id].late);
        if through || !late {
            self.need_mut(&target);
        }
        Some(target)
    }

    fn assign_to(
        &mut self,
        op: Option<BinOp>,
        place: &'a ast::Expr,
        value: &'a ast::Expr,
        span: Span,
    ) -> Expr {
        if op.is_none()
            && let ast::ExprKind::Path(p) = &place.kind
            && p.segments.len() == 1
            && p.segments[0].ident.name == "_"
        {
            let value = self.expr(value, None);
            return mk(ExprKind::Block(vec![tir::Stmt::Expr(value)], None), Ty::unit(), span);
        }
        let Some(target) = self.target(place, op.is_some()) else {
            self.expr(value, None);
            return self.err(span);
        };
        let ty = target.ty.clone();
        let value = match op {
            None => self.check(value, &ty),
            Some(op) => {
                let ty = target.ty.clone();
                let shift = matches!(op, BinOp::Shl | BinOp::Shr);
                let value = self.expr(value, if shift { None } else { Some(&ty) });
                let value = self.peel(value);
                if is_user(&self.at(&ty)) {
                    // `a += b` means `a = a + b`, with `a` worked out once.
                    let r = Ty::Ref(true, Box::new(ty.clone()));
                    let id = self.local("place", r.clone(), false, place.span);
                    let init = mk(ExprKind::Ref(true, Box::new(target)), r.clone(), place.span);
                    let pat = tir::Pat {
                        kind: tir::PatKind::Bind(id, tir::Bind::Move, None),
                        ty: r.clone(),
                        span: place.span,
                    };
                    let at = |s: Span| {
                        let l = mk(ExprKind::Local(id), r.clone(), s);
                        mk(ExprKind::Deref(Box::new(l)), ty.clone(), s)
                    };
                    let sum = self.op_call(op_trait(op), vec![at(place.span), value], span);
                    let sum = self.coerce(sum, &ty);
                    let set = ExprKind::Assign(None, Box::new(at(place.span)), Box::new(sum));
                    let stmts = vec![
                        tir::Stmt::Let { pat, init, els: None },
                        tir::Stmt::Expr(mk(set, Ty::unit(), span)),
                    ];
                    return mk(ExprKind::Block(stmts, None), Ty::unit(), span);
                }
                if shift {
                    self.later.push(Later::Int(value.ty.clone(), value.span));
                } else if !self.unify(&ty, &value.ty) {
                    self.mismatch(value.span, &ty, &value.ty.clone());
                }
                self.later.push(Later::Num(ty, op, span));
                value
            }
        };
        mk(ExprKind::Assign(op, Box::new(target), Box::new(value)), Ty::unit(), span)
    }

    /// Reports a place that cannot be changed.
    pub fn need_mut(&mut self, place: &Expr) {
        match &place.kind {
            ExprKind::Local(id) => {
                let l = &self.locals[*id];
                if l.mutable && !l.refined.is_empty() && !self.assigning {
                    let message = format!(
                        "`{}` has a refined type, so it cannot be borrowed as `&mut`",
                        l.name
                    );
                    let d = Diagnostic::error("E0404", place.span, message)
                        .help("change a copy, and assign that");
                    self.ck.diags.push(d);
                    return;
                }
                if !l.mutable {
                    let message = format!("`{}` cannot be changed", l.name);
                    let mut d = Diagnostic::error("E0401", place.span, message);
                    d = if l.name == "self" {
                        d.see(l.span, "take `mut self` to change it")
                    } else {
                        d.see(l.span, format!("declare it as `mut {}` to change it", l.name))
                    };
                    self.ck.diags.push(d);
                }
            }
            ExprKind::Field(e, _) => {
                self.guard_field(&e.ty, place.span);
                self.need_mut(e)
            }
            ExprKind::Index(e, _) | ExprKind::Slice(e, _) => self.need_mut(e),
            ExprKind::Deref(e) => match self.at(&e.ty) {
                Ty::Box(_) => self.need_mut(e),
                Ty::Ref(false, _) if matches!(e.kind, ExprKind::Static(_)) => {
                    self.error("E0401", place.span, "a `static` cannot be changed");
                }
                Ty::Ref(false, _) => {
                    let mut d = Diagnostic::error(
                        "E0401",
                        place.span,
                        "this is behind a `&` reference, so it cannot be changed",
                    );
                    if let ExprKind::Local(id) = e.kind {
                        let l = &self.locals[id];
                        d = d.see(l.span, format!("`{}` would need to be a `&mut`", l.name));
                    }
                    self.ck.diags.push(d);
                }
                Ty::Ptr(false, _) => {
                    let message = "this is behind a `*const` pointer, so it cannot be changed";
                    self.error("E0401", place.span, message);
                }
                _ => {}
            },
            _ => {}
        }
    }

    /// A destructor runs exactly once.
    fn no_drop(&mut self, id: FnId, span: Span) {
        let f = &self.ck.fns[id];
        let of_trait = |t: &TraitRef| t.id == DROP;
        let own = f.name == "drop"
            && self.ck.trait_impls.iter().any(|i| {
                i.of_trait.as_ref().is_some_and(of_trait) && i.fns.values().any(|f| *f == id)
            });
        if own || f.in_trait == Some(DROP) {
            let d = Diagnostic::error("E0207", span, "a destructor cannot be called directly")
                .help("end the value with `drop(x)`");
            self.ck.diags.push(d);
        }
    }

    // Constants

    fn not_fixed(&mut self, span: Span, message: &str) {
        self.error("E0411", span, message);
    }

    /// A constant may only call functions that promise to give the same result every time.
    fn check_fixed(&mut self, id: FnId, span: Span) {
        self.uses.push(Dep::Fn(id));
        let f = &self.ck.fns[id];
        if self.fixed && !f.ast.is_const && f.module != crate::defs::PRELUDE {
            let message = format!("`{}` is not a `const fn`, so constants cannot call it", f.name);
            let d = Diagnostic::error("E0411", span, message).see(f.span, "declared here");
            self.ck.diags.push(d);
        }
    }

    // Unsafe code

    fn must_be_unsafe(&self, id: FnId) -> bool {
        self.ck.fns[id].ast.is_unsafe || self.ck.fns[id].foreign.is_some()
    }

    fn check_unsafe(&mut self, id: FnId, span: Span) {
        if self.must_be_unsafe(id) {
            let what = format!("calling `{}`", self.ck.fns[id].name);
            self.dangerous(span, &what);
        }
    }

    /// Something that the compiler cannot check. The program promises that it is right.
    pub fn dangerous(&mut self, span: Span, what: &str) {
        if self.is_unsafe == 0 {
            let d = Diagnostic::error("E0410", span, format!("{what} needs an `unsafe` block"))
                .help("inside of `unsafe { .. }`, you promise what the compiler cannot check");
            self.ck.diags.push(d);
        }
    }

    // Paths, fields and calls

    fn path(&mut self, p: &ast::Path, span: Span) -> Expr {
        match self.lookup(p) {
            Value::Local(id) => self.variable(id, span),
            Value::Variant(adt, variant, args) => {
                let v = &self.ck.adts[adt].variants[variant];
                if v.shape == Shape::Unit {
                    let kind = ExprKind::Adt { adt, variant, fields: Vec::new(), base: None };
                    return mk(kind, Ty::Adt(adt, args), span);
                }
                let name = v.name.clone();
                if v.shape == Shape::Named {
                    let message = format!("`{name}` needs its fields, as in `{name} {{ .. }}`");
                    self.error("E0204", span, message);
                    return self.err(span);
                }
                self.constructor_value(adt, variant, args, span)
            }
            Value::Param(i, of) => mk(ExprKind::Param(i), Ty::Int(of), span),
            Value::Const(id, args) => {
                self.uses.push(Dep::Const(id));
                let ty = self.ck.consts[id].ty.clone();
                let preds = self.ck.consts[id].preds.clone();
                self.require(&preds, &args, span);
                let ty = self.inst(&ty, &args, span);
                if self.ck.consts[id].is_static {
                    if self.fixed {
                        self.not_fixed(span, "a constant cannot use a `static`");
                    }
                    let place = mk(ExprKind::Static(id), ty.clone().shared(), span);
                    return mk(ExprKind::Deref(Box::new(place)), ty, span);
                }
                mk(ExprKind::Const(id, args), ty, span)
            }
            Value::Builtin(b @ (Builtin::IntMax(t) | Builtin::IntMin(t)), _) => {
                mk(ExprKind::Builtin(b, Vec::new()), Ty::Int(t), span)
            }
            Value::Service(_, id) => {
                let name = self.ck.fns[id].name.clone();
                let message = format!("`{name}` belongs to a service, so it cannot be a value");
                let d =
                    Diagnostic::error("E0501", span, message).help("write a closure that calls it");
                self.ck.diags.push(d);
                self.err(span)
            }
            Value::Fn(id, _) if id == self.ck.tasks[1] => {
                self.error("E0503", span, "`spawn` can only be called, and is not a value");
                self.err(span)
            }
            Value::Fn(id, targs) => {
                let (params, ret) = self.signature(id, &targs, span);
                let f = &self.ck.fns[id];
                let (needs, name) = (f.needs.clone(), f.name.clone());
                self.check_needs(&needs, &name, span);
                self.check_fixed(id, span);
                if self.must_be_unsafe(id) {
                    let message = format!("`{name}` is unsafe, so it cannot be used as a value");
                    let d = Diagnostic::error("E0410", span, message)
                        .help("write a function or closure that calls it in an `unsafe` block");
                    self.ck.diags.push(d);
                }
                if !needs.is_empty() {
                    let message = format!("`{name}` needs services, so it cannot be a value");
                    let d = Diagnostic::error("E0501", span, message)
                        .help(format!("a closure keeps them, as in `|x| {name}(x)`"));
                    self.ck.diags.push(d);
                    return self.err(span);
                }
                if crate::fail::parts(&ret).is_some() {
                    let message = format!("`{name}` can fail, so it cannot be used as a value");
                    let d = Diagnostic::error("E0502", span, message).help(format!(
                        "a closure can give a `Result`, as in `|x| try {{ {name}(x)? }}`"
                    ));
                    self.ck.diags.push(d);
                    return self.err(span);
                }
                mk(ExprKind::FnValue(id, targs), Ty::Fn(params, Box::new(ret)), span)
            }
            Value::Builtin(..) => {
                let d = Diagnostic::error("E0201", span, "this function cannot be used as a value")
                    .help("wrap it in a closure, as in `|x| f(x)`");
                self.ck.diags.push(d);
                self.err(span)
            }
            Value::Error => self.err(span),
        }
    }

    fn struct_lit(
        &mut self,
        path: &'a ast::Path,
        fields: &'a [(Ident, Option<ast::Expr>)],
        base: Option<&'a ast::Expr>,
        span: Span,
    ) -> Expr {
        let Some((adt, variant, args)) = self.constructor(path) else {
            for v in fields.iter().filter_map(|(_, v)| v.as_ref()) {
                self.expr(v, None);
            }
            return self.err(span);
        };
        let ty = Ty::Adt(adt, args.clone());
        let preds = self.ck.adts[adt].preds.clone();
        self.require(&preds, &args, span);
        let mut out: Vec<(usize, Expr)> = Vec::new();
        for (name, value) in fields {
            let Some((i, fty)) = self.field_of(adt, variant, &args, name) else {
                if let Some(v) = value {
                    self.expr(v, None);
                }
                continue;
            };
            if out.iter().any(|(j, _)| *j == i) {
                self.error("E0204", name.span, format!("`{}` is given twice", name.name));
            }
            let value = match value {
                Some(v) => self.check(v, &fty),
                None => match self.find_local(&name.name) {
                    Some(id) => {
                        let at = self.locals[id].span;
                        self.ck.note_link(name.span, at, Kind::Variable);
                        let e = self.variable(id, name.span);
                        self.coerce(e, &fty)
                    }
                    None => {
                        let message = format!("no variable named `{}` here", name.name);
                        self.error("E0101", name.span, message);
                        self.err(name.span)
                    }
                },
            };
            out.push((i, value));
        }
        let missing: Vec<usize> = (0..self.ck.adts[adt].variants[variant].fields.len())
            .filter(|i| out.iter().all(|(j, _)| j != i))
            .collect();
        let base = match base {
            Some(b) => {
                let b = self.check(b, &ty);
                let fields = missing
                    .iter()
                    .map(|&i| {
                        let ty = self.ck.adts[adt].variants[variant].fields[i].ty.clone();
                        (i, self.inst(&ty, &args, span), false)
                    })
                    .collect();
                for &i in &missing {
                    let f = &self.ck.adts[adt].variants[variant].fields[i];
                    let (visible, name) = (f.visible, f.name.clone());
                    self.seen(visible, &Ident { name, span: b.span });
                }
                Some(tir::Base { expr: Box::new(b), fields })
            }
            None => {
                if !missing.is_empty() {
                    let v = &self.ck.adts[adt].variants[variant];
                    let names: Vec<String> =
                        missing.iter().map(|&i| format!("`{}`", v.fields[i].name)).collect();
                    let message = format!("`{}` is missing {}", v.name, names.join(", "));
                    self.error("E0204", path.span, message);
                }
                None
            }
        };
        mk(ExprKind::Adt { adt, variant, fields: out, base }, ty, span)
    }

    /// The struct or variant that a path before `{` or in a pattern names.
    pub fn constructor(&mut self, path: &ast::Path) -> Option<(AdtId, usize, Vec<Ty>)> {
        // A struct is found as a type, and a variant as a value.
        if path.segments.len() == 1 && path.segments[0].ident.name == "Self"
            || matches!(self.ck.resolve(self.module, path, Ns::Type), Ok((Def::Adt(_) | Def::Alias(_), n)) if n == path.segments.len())
        {
            let kind = ast::TypeKind::Path(path.clone());
            let ty = self.ty(&ast::Type { kind, span: path.span });
            if let Ty::Adt(id, args) = &ty
                && !self.ck.adts[*id].is_enum
            {
                return Some((*id, 0, args.clone()));
            }
            if ty != Ty::Error {
                let message = format!("`{}` is not a struct or a variant", self.show(&ty));
                self.error("E0204", path.span, message);
            }
            return None;
        }
        match self.lookup(path) {
            Value::Variant(id, v, args) => Some((id, v, args)),
            Value::Error => None,
            _ => {
                self.error("E0204", path.span, "this is not a struct or a variant");
                None
            }
        }
    }

    pub fn field_of(
        &mut self,
        adt: AdtId,
        variant: usize,
        args: &[Ty],
        name: &Ident,
    ) -> Option<(usize, Ty)> {
        if marked(&name.name) {
            self.choose_field(adt, variant);
        }
        let v = &self.ck.adts[adt].variants[variant];
        let Some(i) = v.fields.iter().position(|f| f.name == name.name) else {
            let message = format!("`{}` has no field `{}`", v.name, name.name);
            let mut d = Diagnostic::error("E0207", name.span, message);
            if !v.fields.is_empty() {
                let names: Vec<String> = v.fields.iter().map(|f| format!("`{}`", f.name)).collect();
                let near = similar(&name.name, v.fields.iter().map(|f| f.name.as_str()));
                d = d.help(match near {
                    Some(near) => format!("did you mean `{near}`?"),
                    None => format!("it has {}", names.join(", ")),
                });
            }
            self.ck.diags.push(d);
            return None;
        };
        let (visible, ty) = (v.fields[i].visible, v.fields[i].ty.clone());
        self.ck.note_link(name.span, v.fields[i].name_span, Kind::Field);
        self.seen(visible, name);
        Some((i, self.inst(&ty, args, name.span)))
    }

    /// `e` as a place, looking through references and boxes until `stop` accepts the type.
    pub fn deref_until(&mut self, mut e: Expr, stop: impl Fn(&Ty) -> bool) -> Expr {
        loop {
            let ty = self.at(&e.ty);
            if stop(&ty) {
                e.ty = ty;
                return e;
            }
            match ty {
                Ty::Ref(_, t) | Ty::Box(t) => {
                    let span = e.span;
                    e = mk(ExprKind::Deref(Box::new(e)), self.at(&t), span);
                }
                _ => {
                    e.ty = ty;
                    return e;
                }
            }
        }
    }

    /// Looks at the goals if they may tell what an open type is.
    pub fn settle_ty(&mut self, ty: &Ty) {
        if self.full(ty).is_open() && !self.goals.is_empty() {
            self.progress();
        }
    }

    fn unknown(&mut self, span: Span) -> Expr {
        let d = Diagnostic::error("E0202", span, "the type of this must be known here")
            .help("write its type where it is declared, as in `let x: T = ..`");
        self.ck.diags.push(d);
        self.err(span)
    }

    fn field(&mut self, e: &'a ast::Expr, name: &Ident, span: Span) -> Expr {
        let base = self.expr(e, None);
        self.settle_ty(&base.ty);
        if marked(&name.name) {
            self.choose_member(&base);
        }
        let base = self.deref_until(base, |_| false);
        match base.ty.clone() {
            Ty::Tuple(ts) => {
                if let Ok(i) = name.name.parse::<usize>()
                    && let Some(t) = ts.get(i)
                {
                    return mk(ExprKind::Field(Box::new(base), i), t.clone(), span);
                }
                let message = format!("`{}` has no field `{}`", self.show(&base.ty), name.name);
                self.error("E0207", name.span, message);
                self.err(span)
            }
            Ty::Adt(id, args) if !self.ck.adts[id].is_enum => {
                match self.field_of(id, 0, &args, name) {
                    Some((i, t)) => mk(ExprKind::Field(Box::new(base), i), t, span),
                    None => self.err(span),
                }
            }
            Ty::Error | Ty::Never => self.err(span),
            Ty::Infer(_) => self.unknown(e.span),
            ty => {
                let message = format!("`{}` has no fields", self.show(&ty));
                self.error("E0207", name.span, message);
                self.err(span)
            }
        }
    }

    fn index(&mut self, e: &'a ast::Expr, i: &'a ast::Expr, span: Span) -> Expr {
        let base = self.expr(e, None);
        self.settle_ty(&base.ty);
        let base = self.deref_until(base, |_| false);
        let index = self.expr(i, None);
        let index = self.peel(index);
        let usize = Ty::Int(IntTy::Usize);
        if let Ty::Range(t) = self.at(&index.ty) {
            if !self.unify(&usize, &t) {
                self.mismatch(i.span, &usize, &t);
            }
            let ty = match &base.ty {
                Ty::Vec(t) | Ty::Array(t, _) | Ty::Slice(t) => Ty::Slice(t.clone()),
                Ty::String | Ty::Str => Ty::Str,
                Ty::Error | Ty::Never => return self.err(span),
                Ty::Infer(_) => return self.unknown(e.span),
                _ => return self.no_index(&base.ty, span),
            };
            return mk(ExprKind::Slice(Box::new(base), Box::new(index)), ty, span);
        }
        let ty = match &base.ty {
            Ty::Vec(t) | Ty::Array(t, _) | Ty::Slice(t) => (**t).clone(),
            Ty::Error | Ty::Never => return self.err(span),
            Ty::Infer(_) => return self.unknown(e.span),
            Ty::String | Ty::Str => {
                let d = Diagnostic::error("E0207", span, "a string cannot be indexed by position")
                    .help("its characters have different sizes; take a range, or use `.chars()`");
                self.ck.diags.push(d);
                return self.err(span);
            }
            _ => return self.no_index(&base.ty, span),
        };
        let index = self.coerce(index, &usize);
        mk(ExprKind::Index(Box::new(base), Box::new(index)), ty, span)
    }

    /// `Level::High as i32`
    fn number_of(&mut self, e: Expr, id: AdtId, to: Ty, span: Span) -> Expr {
        // The cast after it panics if the number does not fit.
        let wide = Ty::Int(IntTy::I128);
        let values = self.ck.adts[id].values.clone();
        let arms = values.into_iter().enumerate().map(|(i, v)| {
            let kind = tir::PatKind::Variant(id, i, Vec::new());
            let pat = tir::Pat { kind, ty: e.ty.clone(), span };
            let size = v.checked_abs().unwrap_or(i128::MAX);
            let mut body = mk(ExprKind::Int(size), wide.clone(), span);
            if v < 0 {
                body = mk(ExprKind::Unary(UnOp::Neg, Box::new(body)), wide.clone(), span);
            }
            tir::Arm { pat, guard: None, body }
        });
        let arms = arms.collect();
        let number = mk(ExprKind::Match(Box::new(e), arms), wide, span);
        mk(ExprKind::Cast(Box::new(number)), to, span)
    }

    fn no_index(&mut self, ty: &Ty, span: Span) -> Expr {
        let message = format!("`{}` cannot be indexed", self.show(ty));
        self.error("E0207", span, message);
        self.err(span)
    }

    pub fn arguments(&mut self, args: &'a [ast::Expr], params: &[Ty], span: Span) -> Vec<Expr> {
        if args.len() != params.len() {
            let s = if params.len() == 1 { "" } else { "s" };
            let message = format!("expected {} argument{s}, found {}", params.len(), args.len());
            self.error("E0204", span, message);
        }
        let mut out = Vec::new();
        for (i, a) in args.iter().enumerate() {
            out.push(match params.get(i) {
                Some(p) => self.check(a, p),
                None => self.expr(a, None),
            });
        }
        out
    }

    pub fn check_needs(&mut self, needs: &[usize], name: &str, span: Span) {
        // A constant cannot call such a function anyway.
        for n in if self.fixed { &[] } else { needs } {
            let service = self.ck.services[*n].name.clone();
            if self.pure {
                let message = format!("`{name}` needs `{service}`, and a contract has no services");
                self.error("E0501", span, message);
                continue;
            }
            if self.has_service(*n) {
                continue;
            }
            let (message, help) = match &self.needs {
                None => (
                    format!("`{name}` needs `{service}`, which nothing provides here"),
                    format!("put it into `provide {{ .. }} {{ .. }}` with a layer of `{service}`"),
                ),
                Some(_) => (
                    format!("`{name}` needs `{service}`, which this function does not"),
                    format!("add `needs {{ {service} }}` to the function's header"),
                ),
            };
            let d = Diagnostic::error("E0501", span, message).help(help);
            self.ck.diags.push(d);
        }
    }

    pub fn call(
        &mut self,
        f: &'a ast::Expr,
        args: &'a [ast::Expr],
        wanted: Option<&Ty>,
        span: Span,
    ) -> Expr {
        let ast::ExprKind::Path(p) = &f.kind else {
            let f = self.expr(f, None);
            return self.call_value(f, args, span);
        };
        if self.pure && matches!(&p.segments[..], [one] if one.ident.name == "old") {
            return self.old(args, span);
        }
        match self.lookup(p) {
            Value::Variant(adt, variant, targs) => {
                let v = &self.ck.adts[adt].variants[variant];
                if v.shape != Shape::Tuple {
                    let message = format!("`{}` does not take values in parentheses", v.name);
                    self.error("E0204", span, message);
                    return self.err(span);
                }
                let fields: Vec<(Option<ModId>, String, Ty)> =
                    v.fields.iter().map(|f| (f.visible, f.name.clone(), f.ty.clone())).collect();
                let preds = self.ck.adts[adt].preds.clone();
                self.require(&preds, &targs, span);
                let tys: Vec<Ty> = fields.iter().map(|f| self.inst(&f.2, &targs, span)).collect();
                for (visible, name, _) in &fields {
                    self.seen(*visible, &Ident { name: name.clone(), span: p.span });
                }
                let ty = Ty::Adt(adt, targs);
                // What is wanted can help the arguments, as in `Some(&text)`.
                if let Some(w) = wanted
                    && could_match(&self.full(w), &self.full(&ty))
                {
                    self.unify(w, &ty);
                }
                let args = self.arguments(args, &tys, span);
                let fields = args.into_iter().enumerate().collect();
                mk(ExprKind::Adt { adt, variant, fields, base: None }, ty, span)
            }
            Value::Fn(id, targs) if id == self.ck.tasks[1] => self.spawn(targs, args, span),
            Value::Fn(id, targs) => {
                self.check_fixed(id, span);
                self.no_drop(id, span);
                let (params, ret) = self.signature(id, &targs, span);
                self.check_unsafe(id, span);
                let f = &self.ck.fns[id];
                let (needs, name) = (f.needs.clone(), f.name.clone());
                self.check_needs(&needs, &name, span);
                let mut args = self.arguments(args, &params, span);
                args.extend(self.given(&needs, span));
                self.progress();
                mk(ExprKind::Call(id, targs, args), ret, span)
            }
            Value::Service(s, id) => self.service_call(s, id, args, span),
            Value::Builtin(b, ty) => self.builtin_call(b, &ty, args, wanted, span),
            Value::Error => {
                for a in args {
                    self.expr(a, None);
                }
                self.err(span)
            }
            Value::Local(id) => {
                let f = self.variable(id, f.span);
                self.call_value(f, args, span)
            }
            Value::Const(..) | Value::Param(..) => {
                let f = self.path(p, f.span);
                self.call_value(f, args, span)
            }
        }
    }

    /// Calls a closure, a function pointer, or something with an `Fn` bound.
    fn call_value(&mut self, mut f: Expr, args: &'a [ast::Expr], span: Span) -> Expr {
        self.settle_ty(&f.ty);
        self.close_number(&f.ty);
        self.sync_closures();
        let (params, ret) = loop {
            let ty = self.ck.normalize(&self.full(&f.ty));
            let bounds = self.ck.env.iter().cloned().chain(self.ck.own_bounds(&ty));
            // `Fn` comes first, and asks the least of `f`.
            let bound = bounds
                .filter(|p| p.ty == ty && (FN..=FN_ONCE).contains(&p.tr.id))
                .min_by_key(|p| p.tr.id);
            if let Some(p) = bound {
                let Ty::Tuple(params) = p.tr.args[0].clone() else { return self.err(span) };
                break (params, p.assoc[0].1.clone());
            }
            match ty {
                Ty::Ref(_, t) | Ty::Box(t) => {
                    let s = f.span;
                    f = mk(ExprKind::Deref(Box::new(f)), *t, s);
                }
                Ty::Error | Ty::Never => {
                    args.iter().for_each(|a| drop(self.expr(a, None)));
                    return self.err(span);
                }
                Ty::Infer(_) => return self.unknown(f.span),
                ty => match self.ck.callable(&ty) {
                    Some(found) => break found,
                    None => {
                        let message = format!("{} cannot be called", self.quote(&ty));
                        self.error("E0201", f.span, message);
                        return self.err(span);
                    }
                },
            }
        };
        let args = self.arguments(args, &params, span);
        self.progress();
        mk(ExprKind::CallValue(Box::new(f), args), ret, span)
    }

    /// What the context says about a closure's parameters and result.
    fn closure_hint(&self, wanted: Option<&Ty>) -> Option<(Vec<Ty>, Ty)> {
        let wanted = self.at(wanted?);
        match &wanted {
            Ty::Fn(params, ret) => return Some((params.clone(), (**ret).clone())),
            Ty::Dyn(tr, assoc) if (FN..=FN_ONCE).contains(&tr.id) => {
                let Ty::Tuple(params) = self.at(&tr.args[0]) else { return None };
                return Some((params, assoc[0].1.clone()));
            }
            Ty::Infer(_) => {}
            _ => return None,
        }
        self.goals.iter().find_map(|g| match g {
            Goal::Holds(p, _) if self.at(&p.ty) == wanted && (FN..=FN_ONCE).contains(&p.tr.id) => {
                let Ty::Tuple(params) = self.at(&p.tr.args[0]) else { return None };
                Some((params, p.assoc.first()?.1.clone()))
            }
            _ => None,
        })
    }

    fn closure(
        &mut self,
        takes: bool,
        params: &'a [(ast::Pat, Option<ast::Type>)],
        ret: Option<&'a ast::Type>,
        body: &'a ast::Expr,
        wanted: Option<&Ty>,
        span: Span,
    ) -> Expr {
        let hint = self.closure_hint(wanted).filter(|h| h.0.len() == params.len());
        let mut tys = Vec::new();
        for (i, (p, t)) in params.iter().enumerate() {
            let ty = match (t, &hint) {
                (Some(t), _) => {
                    let ty = self.ty(t);
                    self.ck.sized(&ty, t.span);
                    ty
                }
                (None, Some((ps, _))) => self.full(&ps[i]),
                (None, None) => self.any(p.span),
            };
            tys.push(ty);
        }
        let ret = match (ret, hint) {
            (Some(t), _) => self.ty(t),
            (None, Some((_, r))) => r,
            (None, None) => self.any(body.span),
        };
        let first = self.locals.len();
        let tasks = self.tasks.clone();
        let outer = self.outside(Outside { ret: Some(ret.clone()), tasks, ..Outside::default() });
        let (pats, body) = self.scoped(|s| {
            let mut names = Vec::new();
            let pats =
                params.iter().zip(&tys).map(|((p, _), t)| s.pattern(p, t, &mut names)).collect();
            s.bind_names(names);
            let body = s.expr(body, Some(&ret));
            (pats, s.coerce(body, &ret))
        });
        self.back(outer);
        self.make_closure(takes, tys, ret, pats, body, first, span)
    }

    #[allow(clippy::too_many_arguments)]
    fn make_closure(
        &mut self,
        takes: bool,
        params: Vec<Ty>,
        ret: Ty,
        pats: Vec<tir::Pat>,
        body: Expr,
        first: LocalId,
        span: Span,
    ) -> Expr {
        let id = self.ck.closures.len();
        let (kind, keeps) = (FnKind::Fn, Vec::new());
        self.ck.closures.push(ClosureDef {
            params,
            ret,
            kind,
            keeps,
            changes: false,
            looks: false,
            captures: Vec::new(),
        });
        self.closures.push(id);
        let locals = first..self.locals.len();
        let code = tir::ClosureCode { params: pats, ret: Ty::Error, body, locals, takes, kind };
        let args = self.generics.iter().enumerate().map(|(i, g)| g.param(i));
        let ty = Ty::Closure(id, args.collect());
        mk(ExprKind::Closure { id, captures: Vec::new(), code: Some(Box::new(code)) }, ty, span)
    }

    /// `Some` as a value means `|x| Some(x)`.
    fn constructor_value(&mut self, adt: AdtId, variant: usize, args: Vec<Ty>, span: Span) -> Expr {
        let fields = &self.ck.adts[adt].variants[variant].fields;
        let tys: Vec<Ty> = fields.iter().map(|f| f.ty.clone()).collect();
        let hidden: Vec<_> = fields.iter().map(|f| (f.visible, f.name.clone())).collect();
        for (visible, name) in hidden {
            self.seen(visible, &Ident { name, span });
        }
        let tys: Vec<Ty> = tys.iter().map(|t| self.inst(t, &args, span)).collect();
        let first = self.locals.len();
        let mut pats = Vec::new();
        let mut fields = Vec::new();
        for (i, ty) in tys.iter().enumerate() {
            let id = self.local("value", ty.clone(), false, span);
            let kind = tir::PatKind::Bind(id, tir::Bind::Move, None);
            pats.push(tir::Pat { kind, ty: ty.clone(), span });
            fields.push((i, mk(ExprKind::Local(id), ty.clone(), span)));
        }
        let ret = Ty::Adt(adt, args);
        let body = mk(ExprKind::Adt { adt, variant, fields, base: None }, ret.clone(), span);
        self.make_closure(false, tys, ret, pats, body, first, span)
    }

    /// The types of a call, which also has to meet the function's bounds.
    pub fn signature(&mut self, id: FnId, targs: &[Ty], span: Span) -> (Vec<Ty>, Ty) {
        let f = &self.ck.fns[id];
        let (params, ret) = (f.params.clone(), f.ret.clone());
        let preds: Vec<Pred> = f.outer_preds.iter().chain(&f.preds).cloned().collect();
        self.require(&preds, targs, span);
        // A trait's function also works on a `dyn` value, which is always behind a reference.
        let first = self.ck.fns[id].in_trait.is_some() as usize;
        for (i, t) in targs.iter().enumerate().skip(first) {
            if !self.ck.fns[id].generics.get(i).is_some_and(|g| g.r#unsized) {
                self.later.push(Later::Sized(t.clone(), span));
            }
        }
        // Whoever writes a call does not see the services that it passes on.
        let own = self.ck.fns[id].ast.params.len();
        let params = params[..own].iter().map(|t| self.inst(t, targs, span)).collect();
        (params, self.inst(&ret, targs, span))
    }

    pub fn method(
        &mut self,
        recv: &'a ast::Expr,
        name: &Ident,
        targs: &'a [ast::GenericArg],
        args: &'a [ast::Expr],
        span: Span,
    ) -> Expr {
        let out = self.find_method(recv, name, targs, args, span);
        if let ExprKind::Call(id, ..) = &out.kind {
            self.ck.note_def(name.span, Def::Fn(*id));
        }
        out
    }

    /// Whether a type behind references has a method of its own that takes a reference. It comes
    /// before what traits give to all types.
    fn has_own(&self, ty: &Ty, name: &str) -> bool {
        let mut ty = self.at(ty);
        while let Ty::Ref(_, t) | Ty::Box(t) = ty {
            ty = self.at(&t);
        }
        let by_ref = |f: &FnId| matches!(self.ck.fns[*f].self_kind, Some(SelfKind::Ref(_)));
        let Some(home) = home(&ty) else { return false };
        self.ck
            .impls
            .get(&home)
            .is_some_and(|all| all.iter().any(|i| i.fns.get(name).is_some_and(by_ref)))
    }

    fn find_method(
        &mut self,
        recv: &'a ast::Expr,
        name: &Ident,
        targs: &'a [ast::GenericArg],
        args: &'a [ast::Expr],
        span: Span,
    ) -> Expr {
        let recv = self.expr(recv, None);
        // A number whose type is still open becomes the default one here.
        if let Ty::Infer(v) = self.at(&recv.ty) {
            match self.vars[v].kind {
                VarKind::Int => self.unify(&recv.ty, &Ty::Int(IntTy::I32)),
                VarKind::Float => self.unify(&recv.ty, &Ty::Float(64)),
                VarKind::Any => {
                    self.progress();
                    if let Ty::Infer(_) = self.at(&recv.ty) {
                        return self.unknown(recv.span);
                    }
                    true
                }
            };
        }
        if marked(&name.name) {
            self.choose_member(&recv);
        }
        let mut place = recv.clone();
        loop {
            place.ty = self.at(&place.ty);
            let ty = place.ty.clone();
            // The library has some of these as well, for paths such as `Vec::len`.
            let known = matches!(
                ty,
                Ty::Vec(_)
                    | Ty::Array(..)
                    | Ty::Slice(_)
                    | Ty::Str
                    | Ty::String
                    | Ty::Int(_)
                    | Ty::Float(_)
                    | Ty::Char
            );
            if known && let Some(e) = self.builtin_method(&place, name, args, span) {
                return e;
            }
            if let Some((true, id, impl_args)) = self.find_impl(&ty, &name.name, span) {
                return self.user_method(id, impl_args, place, name, targs, args, span);
            }
            if let Some(e) = self.builtin_method(&place, name, args, span) {
                return e;
            }
            let own = matches!(&ty, Ty::Ref(_, t) if self.has_own(t, &name.name));
            let mut found = if own { vec![] } else { self.find_trait(&ty, &name.name, true, span) };
            if let (Ty::Ref(_, inner), [tr]) = (&ty, &found[..]) {
                // `x.next()` with `x: &mut I` is about `I`, although `&mut I` has `next` as well.
                let id = self.ck.traits[tr.id].fns[&name.name];
                self.close_number(inner);
                let by_ref = matches!(self.ck.fns[id].self_kind, Some(SelfKind::Ref(_)));
                if by_ref && !self.find_trait(inner, &name.name, true, span).is_empty() {
                    // Nobody will find out what these were.
                    for a in &tr.args {
                        if let Ty::Infer(v) = a {
                            self.vars[*v].value = Some(Ty::Error);
                        }
                    }
                    found.clear();
                }
            }
            match &found[..] {
                [] => {}
                [tr] => {
                    let id = self.ck.traits[tr.id].fns[&name.name];
                    let all = std::iter::once(ty).chain(tr.args.iter().cloned()).collect();
                    return self.user_method(id, all, place, name, targs, args, span);
                }
                several => {
                    self.ambiguous(&name.name, &several.to_vec(), name.span);
                    return self.err(span);
                }
            }
            match ty {
                Ty::Ref(_, t) | Ty::Box(t) => {
                    let s = place.span;
                    place = mk(ExprKind::Deref(Box::new(place)), *t, s);
                    continue;
                }
                Ty::Error | Ty::Never => return self.err(span),
                Ty::Infer(_) => return self.unknown(recv.span),
                _ => {}
            }
            // Lists have the methods of slices as well, and a `String` those of `str`.
            let whole = match &place.ty {
                Ty::Vec(t) | Ty::Array(t, _) => Ty::Slice(t.clone()),
                Ty::String => Ty::Str,
                _ => break,
            };
            let Some((true, id, impl_args)) = self.find_impl(&whole, &name.name, span) else {
                break;
            };
            let mutable = matches!(self.ck.fns[id].self_kind, Some(SelfKind::Ref(true)));
            let list = self.borrow(place, mutable);
            let ty = Ty::Ref(mutable, Box::new(whole.clone()));
            let view = mk(ExprKind::Unsize(Box::new(list)), ty, recv.span);
            let place = mk(ExprKind::Deref(Box::new(view)), whole, recv.span);
            return self.user_method(id, impl_args, place, name, targs, args, span);
        }
        for a in args {
            self.expr(a, None);
        }
        let mut d = Diagnostic::error(
            "E0207",
            name.span,
            format!("{} has no method `{}`", self.quote(&place.ty), name.name),
        );
        if let Ty::Adt(id, _) = &place.ty
            && self.ck.adts[*id]
                .variants
                .iter()
                .any(|v| v.fields.iter().any(|f| f.name == name.name))
        {
            d = d.help("a field has that name; leave out the parentheses");
        } else if !marked(&name.name) {
            let all = self.members(&place);
            let mut names: Vec<&str> =
                all.iter().filter(|c| c.kind != Kind::Field).map(|c| c.name.as_str()).collect();
            names.sort();
            names.dedup();
            if let Some(near) = similar(&name.name, names.iter().copied()) {
                d = d.help(format!("did you mean `{near}`?"));
            } else if (1..=16).contains(&names.len()) {
                d = d.help(format!("it has `{}`", names.join("`, `")));
            }
        }
        self.ck.diags.push(d);
        self.err(span)
    }

    #[allow(clippy::too_many_arguments)]
    fn user_method(
        &mut self,
        id: FnId,
        impl_args: Vec<Ty>,
        place: Expr,
        name: &Ident,
        targs: &[ast::GenericArg],
        args: &'a [ast::Expr],
        span: Span,
    ) -> Expr {
        let all = self.fn_args(id, impl_args, targs, name.span);
        let f = &self.ck.fns[id];
        let Some(kind) = f.self_kind else {
            let message = format!("`{}` does not take `self`, so it is not a method", name.name);
            let on = self.show(&place.ty);
            let d = Diagnostic::error("E0207", name.span, message)
                .help(format!("call it as `{on}::{}(..)`", name.name));
            self.ck.diags.push(d);
            return self.err(span);
        };
        let (needs, visible) = (f.needs.clone(), f.visible);
        let (params, ret) = self.signature(id, &all, span);
        self.seen(visible, name);
        self.check_unsafe(id, name.span);
        self.check_fixed(id, name.span);
        self.no_drop(id, name.span);
        self.check_needs(&needs, &name.name, span);
        let recv = match kind {
            SelfKind::Value => place,
            SelfKind::Ref(m) => self.borrow(place, m),
        };
        let mut out = vec![recv];
        out.extend(self.arguments(args, &params[1..], span));
        out.extend(self.given(&needs, span));
        self.progress();
        mk(ExprKind::Call(id, all, out), ret, span)
    }

    pub fn borrow(&mut self, place: Expr, mutable: bool) -> Expr {
        if mutable {
            self.need_mut(&place);
        }
        let (ty, span) = (Ty::Ref(mutable, Box::new(place.ty.clone())), place.span);
        mk(ExprKind::Ref(mutable, Box::new(place)), ty, span)
    }
}

/// Whether operators on a type come from traits.
fn is_user(ty: &Ty) -> bool {
    matches!(ty, Ty::Adt(..) | Ty::Param(..) | Ty::Assoc(..) | Ty::Opaque(..))
}

/// Whether solving the open parts of both types could make them equal.
fn could_match(a: &Ty, b: &Ty) -> bool {
    match (a, b) {
        (Ty::Infer(_) | Ty::Error, _) | (_, Ty::Infer(_) | Ty::Error) => true,
        (Ty::Adt(x, xs), Ty::Adt(y, ys)) => {
            x == y && xs.iter().zip(ys).all(|(a, b)| could_match(a, b))
        }
        (Ty::Tuple(xs), Ty::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(a, b)| could_match(a, b))
        }
        (Ty::Array(a, n), Ty::Array(b, m)) => could_match(n, m) && could_match(a, b),
        (Ty::Ref(m, a), Ty::Ref(n, b)) | (Ty::Ptr(m, a), Ty::Ptr(n, b)) => {
            m == n && could_match(a, b)
        }
        (Ty::Fn(..), Ty::Fn(..)) => true,
        (Ty::Vec(a), Ty::Vec(b)) | (Ty::Box(a), Ty::Box(b)) | (Ty::Slice(a), Ty::Slice(b)) => {
            could_match(a, b)
        }
        _ => a == b,
    }
}

/// Puts a loop's check before `inner`, and gives the statement that has to run before the loop.
fn checked(check: tir::LoopCheck, inner: Expr) -> (tir::Stmt, Expr) {
    let (span, ty, last) = (inner.span, inner.ty.clone(), check.last);
    let unit = |kind| tir::Stmt::Expr(mk(kind, Ty::unit(), span));
    let check = unit(ExprKind::LoopCheck(Box::new(check)));
    let inner = mk(ExprKind::Block(vec![check], Some(Box::new(inner))), ty, span);
    (unit(ExprKind::LoopStart(last)), inner)
}
