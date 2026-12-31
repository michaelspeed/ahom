//! Checks contracts: clauses of functions, invariants of structs and loops, and examples.
//!
//! A contract only looks at values. It cannot change anything outside of itself or use a service,
//! and nothing moves when it reads a value.

use crate::body::{Body, Old, mk};
use crate::builtins::TRIED;
use crate::capture::Uses;
use crate::defs::Checker;
use crate::fail::Handler;
use crate::tir::{self, Clause, Contract, Expr, ExprKind, FnId, FnKind, LocalId, Modifies};
use crate::ty::{AdtId, Pred, Ty};
use ahom_syntax::ast::{self, ClauseKind, ParamKind, StmtKind};
use ahom_syntax::{Diagnostic, Span};

/// The contract of a function, or `None` if it has no clauses.
pub fn check_contract(ck: &mut Checker, id: FnId) -> Option<Contract> {
    let ast = ck.fns[id].ast;
    let plain = |c: &ast::Clause| {
        matches!(c.kind, ClauseKind::Needs(_) | ClauseKind::Fails(_) | ClauseKind::Example(_))
    };
    let refined = ck.fns[id].refined.clone();
    if ast.clauses.iter().all(plain) && refined.is_empty() {
        return None;
    }
    let before = ck.diags.len();
    let f = &ck.fns[id];
    let preds: Vec<Pred> = f.outer_preds.iter().chain(&f.preds).cloned().collect();
    let (module, generics, self_ty) = (f.module, f.generics.clone(), f.self_ty.clone());
    let (assoc, params, ret) = (f.assoc.clone(), f.params.clone(), f.ret.clone());
    ck.enter(&preds);
    let params: Vec<Ty> = params.iter().map(|t| ck.normalize(t)).collect();
    let ret = ck.normalize(&ret);
    let mut b = Body::new(ck, module, generics, self_ty, None, Some(Vec::new()));
    b.assoc = assoc;
    b.pure = true;
    let mut pats = Vec::new();
    let mut names = Vec::new();
    let mut muts = Vec::new();
    for (i, (p, ty)) in ast.params.iter().zip(&params).enumerate() {
        let name = match &p.kind {
            ParamKind::Typed(pat, _) => match &pat.kind {
                ast::PatKind::Bind { name, .. } => Some(name.name.clone()),
                _ => None,
            },
            _ => Some("self".to_string()),
        };
        let mut ty = ty.clone();
        if let Ty::Ref(m @ true, _) = &mut ty {
            let text = b.text(p.span);
            muts.push((i, name.clone().unwrap_or(text)));
            // A contract sees what is behind it, but cannot change it.
            *m = name.is_none();
        }
        pats.push(match &p.kind {
            ParamKind::Typed(pat, _) => b.pattern(pat, &ty, &mut names),
            _ => {
                let id = b.local("self", ty.clone(), false, p.span);
                names.push(("self".to_string(), id));
                tir::Pat { kind: tir::PatKind::Bind(id, tir::Bind::Move, None), ty, span: p.span }
            }
        });
    }
    b.entry = b.locals.len();
    b.scopes.push(names);
    let mut out = Contract {
        name: ast.name.name.clone(),
        params: Vec::new(),
        locals: 0,
        requires: Vec::new(),
        olds: Vec::new(),
        result: None,
        ensures: Vec::new(),
        modifies: None,
        decreases: None,
    };
    for (i, alias) in &refined {
        let Some(i) = i else { continue };
        let span = ast.params[*i].span;
        let tir::PatKind::Bind(local, _, None) = pats[*i].kind else {
            b.error("E0002", span, "a parameter of a refined type needs a name");
            continue;
        };
        let name = b.locals[local].name.clone();
        let place = mk(ExprKind::Local(local), params[*i].clone(), span);
        out.requires.push(b.refinement(*alias, place, &name));
    }
    for c in &ast.clauses {
        match &c.kind {
            ClauseKind::Requires(e) => {
                let e = b.clause(e, Some(&Ty::Bool));
                out.requires.push(e);
            }
            ClauseKind::Decreases(e) => {
                let e = b.clause(e, None);
                if out.decreases.replace(e).is_some() {
                    b.error(
                        "E0002",
                        c.span,
                        "a second `decreases`; use a tuple for several values",
                    );
                }
            }
            ClauseKind::Modifies(es) => {
                let places = es.iter().map(|e| b.expr(e, None)).collect();
                let m = Modifies { span: c.span, places, params: std::mem::take(&mut muts) };
                if out.modifies.replace(m).is_some() {
                    b.error("E0002", c.span, "a second `modifies`; list all places in one");
                }
            }
            _ => {}
        }
    }
    b.can_old = true;
    let promises = ast.clauses.iter().any(|c| matches!(c.kind, ClauseKind::Ensures(_)));
    if promises || refined.iter().any(|r| r.0.is_none()) {
        if promises && let Some(old) = b.find_local("result") {
            let span = b.locals[old].span;
            b.error("E0102", span, "`result` stands for what the function returns in `ensures`");
        }
        let whole = b.local("result", ret.clone(), false, ast.name.span);
        out.result = Some(whole);
        let (id, ret) = match crate::fail::parts(&ret) {
            Some((good, _)) => (b.local("result", good.clone(), false, ast.name.span), good),
            None => (whole, ret),
        };
        for (_, alias) in refined.iter().filter(|r| r.0.is_none()) {
            let place = mk(ExprKind::Local(id), ret.clone(), ast.name.span);
            out.ensures.push(b.refinement(*alias, place, "result"));
        }
        b.scopes.push(vec![("result".to_string(), id)]);
    }
    for c in &ast.clauses {
        if let ClauseKind::Ensures(e) = &c.kind {
            let e = b.clause(e, Some(&Ty::Bool));
            out.ensures.push(e);
        }
    }
    if let Some(whole) = out.result
        && let ty @ Ty::Adt(TRIED, _) = b.locals[whole].ty.clone()
    {
        for c in &mut out.ensures {
            unless_failed(c, whole, &ty);
        }
    }
    b.fin_contract(&mut out, pats);
    drop_repeats(ck, before);
    Some(out)
}

/// A function that fails gives no value, so it does not have to ensure anything about one.
fn unless_failed(c: &mut Clause, whole: LocalId, ty: &Ty) {
    let Ty::Adt(_, args) = ty else { unreachable!() };
    let span = c.expr.span;
    let pat = |kind, ty: &Ty| tir::Pat { kind, ty: ty.clone(), span };
    let name = pat(tir::PatKind::Bind(whole + 1, tir::Bind::Move, None), &args[0]);
    let done = pat(tir::PatKind::Variant(TRIED, 0, vec![name]), ty);
    let holds = std::mem::replace(&mut c.expr, mk(ExprKind::Error, Ty::Error, span));
    let arms = vec![
        tir::Arm { pat: done, guard: None, body: holds },
        tir::Arm {
            pat: pat(tir::PatKind::Wild, ty),
            guard: None,
            body: mk(ExprKind::Bool(true), Ty::Bool, span),
        },
    ];
    let whole = Box::new(mk(ExprKind::Local(whole), ty.clone(), span));
    c.expr = mk(ExprKind::Match(whole, arms), Ty::Bool, span);
}

/// The invariants of a struct.
pub fn check_invariants(ck: &mut Checker, id: AdtId) -> Option<Contract> {
    let adt = &ck.adts[id];
    let (invariants, refined) = (adt.invariants, adt.refined.clone());
    if !adt.has_invariant() {
        return None;
    }
    let (module, generics, preds) = (adt.module, adt.generics.clone(), adt.preds.clone());
    let (name, span) = (adt.name.clone(), adt.span);
    let fields: Vec<(String, Ty)> =
        adt.variants[0].fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect();
    let args = generics.iter().enumerate().map(|(i, g)| g.param(i)).collect();
    let ty = Ty::Adt(id, args);
    ck.enter(&preds);
    let mut b = Body::new(ck, module, generics, Some(ty.clone()), None, Some(Vec::new()));
    b.pure = true;
    let ty = ty.shared();
    let this = b.local("self", ty.clone(), false, span);
    b.scopes.push(vec![("self".to_string(), this)]);
    let mut requires = Vec::new();
    for (i, alias) in refined {
        let (field, field_ty) = &fields[i];
        let this = mk(ExprKind::Local(this), ty.clone(), span);
        let Ty::Ref(_, inner) = &ty else { unreachable!() };
        let this = mk(ExprKind::Deref(Box::new(this)), (**inner).clone(), span);
        let place = mk(ExprKind::Field(Box::new(this), i), field_ty.clone(), span);
        requires.push(b.refinement(alias, place, &format!("self.{field}")));
    }
    requires.extend(invariants.iter().map(|e| b.clause(e, Some(&Ty::Bool))));
    let mut out = Contract {
        name,
        params: Vec::new(),
        locals: 0,
        requires,
        olds: Vec::new(),
        result: None,
        ensures: Vec::new(),
        modifies: None,
        decreases: None,
    };
    let kind = tir::PatKind::Bind(this, tir::Bind::Move, None);
    b.fin_contract(&mut out, vec![tir::Pat { kind, ty, span }]);
    Some(out)
}

/// Checks the condition of a refined type by itself, in case nothing uses the type.
pub fn check_refinement(ck: &mut Checker, id: usize) {
    let (ast, module) = (ck.aliases[id].ast, ck.aliases[id].module);
    let (Some(_), Some(t), true) = (&ast.refinement, &ast.ty, ast.generics.params.is_empty())
    else {
        return;
    };
    let before = ck.diags.len();
    let ty = ck.refined_ty(t, &mut crate::defs::TyScope::new(module, &[])).0;
    // The type itself was read before.
    ck.diags.truncate(before);
    ck.sized(&ty, t.span);
    ck.enter(&[]);
    let mut b = Body::new(ck, module, Vec::new(), None, None, Some(Vec::new()));
    b.scopes.push(Vec::new());
    let this = b.local("self", ty.clone(), false, ast.name.span);
    let place = mk(ExprKind::Local(this), ty, ast.name.span);
    let mut c = b.refinement(id, place, "self");
    b.settle_all();
    b.fin_clause(&mut c);
    b.check_kinds();
}

/// The `example` clauses of a function. They stand outside of it, so they cannot use its parameters.
pub fn check_examples(ck: &mut Checker, id: FnId) -> Vec<tir::Example> {
    let ast = ck.fns[id].ast;
    let (module, name) = (ck.fns[id].module, ast.name.name.clone());
    // Only a type that is the same for every call can be meant by `Self`.
    let self_ty = ck.fns[id].self_ty.clone().filter(|t| !t.any(|t| matches!(t, Ty::Param(..))));
    let mut out = Vec::new();
    for c in &ast.clauses {
        let ClauseKind::Example(e) = &c.kind else { continue };
        ck.enter(&[]);
        let mut b = Body::new(ck, module, Vec::new(), self_ty.clone(), None, Some(Vec::new()));
        b.pure = true;
        b.scopes.push(Vec::new());
        let mut clause = b.clause(e, Some(&Ty::Bool));
        b.settle_all();
        b.fin_clause(&mut clause);
        b.check_kinds();
        let locals = b.locals.len();
        let (name, clause) = (name.clone(), Some(clause));
        let (params, names) = (Vec::new(), Vec::new());
        out.push(tir::Example {
            name,
            span: c.span,
            locals,
            clause,
            body: None,
            params,
            names,
            orders: false,
            bench: false,
        });
    }
    out
}

pub fn check_test<'a>(
    ck: &mut Checker<'a>,
    module: usize,
    test: &'a ast::TestItem,
) -> tir::Example {
    ck.enter(&[]);
    let unit = Ty::unit();
    let given = test.params.as_deref().unwrap_or(&[]);
    let mut tys = Vec::new();
    for p in given {
        let ParamKind::Typed(_, t) = &p.kind else {
            ck.error("E0002", p.span, "a test has no `self`");
            continue;
        };
        let ty = ck.plain_ty(t, module);
        ck.sized(&ty, t.span);
        tys.push(ty);
    }
    let mut b = Body::new(ck, module, Vec::new(), None, Some(unit.clone()), None);
    let (mut params, mut names, mut bound) = (Vec::new(), Vec::new(), Vec::new());
    let typed = given.iter().filter_map(|p| match &p.kind {
        ParamKind::Typed(pat, _) => Some(pat),
        _ => None,
    });
    for (pat, ty) in typed.zip(&tys) {
        names.push(b.text(pat.span));
        params.push(b.pattern(pat, ty, &mut bound));
    }
    b.scopes.push(bound);
    b.handlers.push(Handler::Panic { what: "the test", row: None });
    let e = b.block(&test.body, Some(&unit));
    let expr = b.coerce(e, &unit);
    let expr = b.with_host(expr);
    let mut body = tir::Body { locals: 0, ty: unit.clone(), expr };
    b.finish(&mut params, &mut body);
    let name = match &test.name.kind {
        ast::LitKind::Str(s) => s.clone(),
        _ => String::new(),
    };
    let (span, locals) = (test.name.span, body.locals);
    let orders = ck.orders.contains(&test.name.span);
    let bench = ck.benches.contains(&test.name.span);
    let body = Some(body.expr);
    tir::Example { name, span, locals, clause: None, body, params, names, orders, bench }
}

/// The parameters are checked again for a contract, and would report the same mistakes.
fn drop_repeats(ck: &mut Checker, before: usize) {
    let new = ck.diags.split_off(before);
    for d in new {
        if !ck.diags.iter().any(|o| o.span == d.span && o.code == d.code) {
            ck.diags.push(d);
        }
    }
}

/// What a piece of code can leave. Code that runs at another time cannot leave what is around it.
#[derive(Default)]
pub struct Outside {
    pub ret: Option<Ty>,
    pub loops: Vec<crate::body::LoopCx>,
    pub handlers: Vec<Handler>,
    pub defers: Vec<(usize, bool)>,
    pub tasks: Vec<crate::tir::LocalId>,
}

impl<'a> Body<'_, 'a> {
    /// Takes away what the code around this place could leave.
    pub fn outside(&mut self, new: Outside) -> Outside {
        Outside {
            ret: std::mem::replace(&mut self.ret, new.ret),
            loops: std::mem::replace(&mut self.loops, new.loops),
            handlers: std::mem::replace(&mut self.handlers, new.handlers),
            defers: std::mem::replace(&mut self.defers, new.defers),
            tasks: std::mem::replace(&mut self.tasks, new.tasks),
        }
    }

    pub fn back(&mut self, old: Outside) {
        self.outside(old);
    }

    fn text(&self, span: Span) -> String {
        self.ck.source(span)
    }

    /// Checks one condition or measure, which only looks at values.
    pub fn clause(&mut self, e: &'a ast::Expr, wanted: Option<&Ty>) -> Clause {
        let outer = self.outside(Outside::default());
        let pure = std::mem::replace(&mut self.pure, true);
        let clause = self.condition(e, wanted);
        self.back(outer);
        self.pure = pure;
        clause
    }

    /// The condition that a refined type sets for the value at `place`.
    pub fn refinement(&mut self, alias: usize, place: Expr, name: &str) -> Clause {
        let def = &self.ck.aliases[alias];
        let (ast, module) = (def.ast, def.module);
        let e = ast.refinement.as_ref().expect("it is refined");
        // The condition was written elsewhere, and sees none of the names here.
        let outer = (
            std::mem::replace(&mut self.module, module),
            std::mem::take(&mut self.generics),
            self.self_ty.take(),
            std::mem::take(&mut self.scopes),
            std::mem::take(&mut self.can_old),
        );
        let first = self.locals.len();
        let (ty, span) = (place.ty.clone(), place.span);
        let this = self.local("self", ty.clone(), false, span);
        self.scopes.push(vec![("self".to_string(), this)]);
        let mut c = self.clause(e, Some(&Ty::Bool));
        (self.module, self.generics, self.self_ty, self.scopes, self.can_old) = outer;
        let kind = tir::PatKind::Bind(this, tir::Bind::Move, None);
        let bind = tir::Stmt::Let { pat: tir::Pat { kind, ty, span }, init: place, els: None };
        let at = c.expr.span;
        c.expr = mk(ExprKind::Block(vec![bind], Some(Box::new(c.expr))), Ty::Bool, at);
        c.locals.start = first;
        c.refined = Some((ast.name.name.clone(), name.to_string()));
        c
    }

    /// Checks that the value of `e` belongs to refined types.
    pub fn refine(&mut self, e: Expr, aliases: &[usize]) -> Expr {
        if aliases.is_empty() {
            return e;
        }
        let (ty, span) = (e.ty.clone(), e.span);
        let id = self.local("value", ty.clone(), false, span);
        let kind = tir::PatKind::Bind(id, tir::Bind::Move, None);
        let pat = tir::Pat { kind, ty: ty.clone(), span };
        let mut stmts = vec![tir::Stmt::Let { pat, init: e, els: None }];
        let read = mk(ExprKind::Local(id), ty.clone(), span);
        for a in aliases {
            let c = self.refinement(*a, read.clone(), "self");
            let check = mk(ExprKind::Assert(Box::new(c)), Ty::unit(), span);
            stmts.push(tir::Stmt::Expr(check));
        }
        mk(ExprKind::Block(stmts, Some(Box::new(read))), ty, span)
    }

    /// Like `clause`, for `assert`, which is ordinary code.
    pub fn condition(&mut self, e: &'a ast::Expr, wanted: Option<&Ty>) -> Clause {
        let first = self.locals.len();
        let expr = self.scoped(|s| match wanted {
            Some(t) => s.check(e, t),
            None => {
                let e = s.expr(e, None);
                s.peel(e)
            }
        });
        Clause {
            expr,
            text: self.text(e.span),
            locals: first..self.locals.len(),
            pure: self.pure,
            refined: None,
            shown: Vec::new(),
        }
    }

    /// `old(e)`: what `e` was when the function started.
    pub fn old(&mut self, args: &'a [ast::Expr], span: Span) -> Expr {
        let [e] = args else {
            self.error("E0204", span, "`old` takes one value");
            return self.err(span);
        };
        if !self.can_old {
            let message = "`old` has a meaning only in `ensures` and in the contract of a loop";
            self.error("E0101", span, message);
            return self.err(span);
        }
        let inside = self.locals.len();
        let e = self.expr(e, None);
        let ty = match self.at(&e.ty) {
            Ty::Ref(_, t) => Ty::Ref(false, t),
            t => t,
        };
        self.later.push(crate::body::Later::Sized(ty.clone(), span));
        let id = self.local("old", ty.clone(), false, span);
        self.olds.push(Old { id, expr: e, inside: inside..id });
        mk(ExprKind::Local(id), ty, span)
    }

    /// Reads the contract at the start of a loop's body.
    pub fn loop_check(&mut self, body: &'a ast::Block) -> Option<tir::LoopCheck> {
        let mut invariants = Vec::new();
        let mut decreases = None;
        for s in &body.stmts {
            match &s.kind {
                StmtKind::Invariant(e) => invariants.push(self.clause(e, Some(&Ty::Bool))),
                StmtKind::Decreases(e) => {
                    let e = self.clause(e, None);
                    if decreases.replace(e).is_some() {
                        let message = "a second `decreases`; use a tuple for several values";
                        self.error("E0002", s.span, message);
                    }
                }
                _ => break,
            }
            self.read_clauses.push(s.span);
        }
        if invariants.is_empty() && decreases.is_none() {
            return None;
        }
        let last = self.local("decreases", Ty::unit(), false, body.span);
        Some(tir::LoopCheck { invariants, decreases, last })
    }

    fn fin_contract(&mut self, c: &mut Contract, mut pats: Vec<tir::Pat>) {
        self.settle_all();
        self.fin_params(&mut pats);
        c.params = pats;
        for clause in c.requires.iter_mut().chain(&mut c.ensures) {
            self.fin_clause(clause);
        }
        if let Some(d) = &mut c.decreases {
            self.fin_measure(d);
        }
        if let Some(m) = &mut c.modifies {
            for p in &mut m.places {
                self.place(p);
                if !self.changeable(p, &m.params) && p.ty != Ty::Error {
                    let d = Diagnostic::error("E0403", p.span, "`modifies` cannot list this")
                        .help("list parts of the function's `&mut` parameters, as in `self.count`");
                    self.ck.diags.push(d);
                }
            }
        }
        c.olds = self.fin_olds();
        self.check_kinds();
        c.locals = self.locals.len();
    }

    /// Whether a place is part of what a `&mut` parameter points to.
    fn changeable(&self, e: &Expr, params: &[(usize, String)]) -> bool {
        match &e.kind {
            ExprKind::Local(id) => {
                *id < self.entry && params.iter().any(|p| p.1 == self.locals[*id].name)
            }
            ExprKind::Field(e, _) | ExprKind::Deref(e) | ExprKind::Index(e, _) => {
                self.changeable(e, params)
            }
            _ => false,
        }
    }

    pub fn fin_measure(&mut self, c: &mut Clause) {
        self.fin_clause(c);
        let ok = match &c.expr.ty {
            Ty::Int(_) | Ty::Error => true,
            Ty::Tuple(ts) => !ts.is_empty() && ts.iter().all(|t| matches!(t, Ty::Int(_))),
            _ => false,
        };
        if !ok {
            let message = format!(
                "`decreases` takes an integer or a tuple of integers, not `{}`",
                self.ck.show(&c.expr.ty)
            );
            self.error("E0201", c.expr.span, message);
        }
    }

    pub fn fin_olds(&mut self) -> Vec<(LocalId, Expr)> {
        let olds = std::mem::take(&mut self.olds);
        let mut out = Vec::new();
        let pure = std::mem::replace(&mut self.pure, true);
        for mut o in olds {
            self.place(&mut o.expr);
            let mut uses = Uses::new(o.inside, &[]);
            uses.walk(&mut o.expr);
            for (local, (_, span)) in uses.found {
                if local >= self.entry {
                    let name = &self.locals[local].name;
                    let message = format!("`{name}` did not exist when the function started");
                    let d = Diagnostic::error("E0403", span, message)
                        .help("write `old(xs)[i]` to pick a part of an old value");
                    self.ck.diags.push(d);
                }
            }
            out.push((o.id, o.expr));
        }
        self.pure = pure;
        out
    }

    pub fn fin_clause(&mut self, c: &mut Clause) {
        let pure = std::mem::replace(&mut self.pure, c.pure);
        self.value(&mut c.expr);
        self.pure = pure;
        let olds: Vec<LocalId> = self.olds.iter().map(|o| o.id).collect();
        let whole = c.expr.span;
        if c.pure {
            let mut uses = Uses::new(c.locals.clone(), &olds);
            uses.walk(&mut c.expr);
            for (local, (used, span)) in uses.found {
                let told = |d: &Diagnostic| {
                    d.span.file == whole.file && d.span.lo >= whole.lo && d.span.hi <= whole.hi
                };
                if used == FnKind::Mut && !self.ck.diags.iter().any(told) {
                    let name = &self.locals[local].name;
                    let message = format!("a contract cannot change `{name}`");
                    self.error("E0403", span, message);
                }
            }
        }
        if let (Some((alias, name)), ExprKind::Block(stmts, _)) = (&c.refined, &c.expr.kind)
            && let Some(tir::Stmt::Let { init, .. }) = stmts.first()
        {
            c.text = format!("{name}: {alias}` where `{}", c.text);
            c.shown = vec![(name.clone(), init.clone())];
            return;
        }
        let mut shown = Vec::new();
        self.seen_places(&mut c.expr.clone(), &c.locals, &olds, &mut shown);
        c.shown = shown;
    }

    /// Collects the variables and fields that a condition talks about.
    fn seen_places(
        &self,
        e: &mut Expr,
        own: &std::ops::Range<LocalId>,
        olds: &[LocalId],
        out: &mut Vec<(String, Expr)>,
    ) {
        fn root(e: &Expr) -> Option<LocalId> {
            match &e.kind {
                ExprKind::Local(id) => Some(*id),
                ExprKind::Field(e, _) | ExprKind::Deref(e) => root(e),
                _ => None,
            }
        }
        if let Some(id) = root(e) {
            let callable = matches!(e.ty, Ty::Closure(..) | Ty::Fn(..));
            // `result` as it is inside: a value or a failure. The condition itself is about the value.
            let inner = matches!(self.at(&e.ty), Ty::Adt(TRIED, _));
            if (!own.contains(&id) || olds.contains(&id)) && !callable && !inner {
                let text = self.text(e.span);
                if !out.iter().any(|(t, _)| *t == text) {
                    out.push((text, Expr { moves: false, ..e.clone() }));
                }
            }
            return;
        }
        for c in e.children() {
            self.seen_places(c, own, olds, out);
        }
    }

    /// Reports a change to a field of a struct with invariants, from outside its own functions.
    pub fn guard_field(&mut self, on: &Ty, span: Span) {
        let Ty::Adt(id, _) = self.at(on) else { return };
        let inside = matches!(&self.self_ty, Some(Ty::Adt(own, _)) if *own == id);
        if !self.ck.adts[id].has_invariant() || inside {
            return;
        }
        let name = self.ck.adts[id].name.clone();
        let message = format!("only functions of `{name}` can change its fields");
        let d = Diagnostic::error("E0404", span, message)
            .see(self.ck.adts[id].span, "it has invariants or refined types to keep")
            .help(format!("add a method to `{name}` that makes this change"));
        self.ck.diags.push(d);
    }

    /// The same for names in a pattern that borrow such a field as `&mut`.
    pub fn guard_pat(&mut self, p: &tir::Pat) {
        fn borrows(p: &mut tir::Pat) -> bool {
            matches!(p.kind, tir::PatKind::Bind(_, tir::Bind::Ref(true), _))
                || p.children().into_iter().any(borrows)
        }
        let mut p = p.clone();
        if let tir::PatKind::Variant(..) = p.kind
            && p.children().into_iter().any(borrows)
        {
            let (ty, span) = (p.ty.clone(), p.span);
            self.guard_field(&ty, span);
        }
        for c in p.children() {
            self.guard_pat(c);
        }
    }
}
