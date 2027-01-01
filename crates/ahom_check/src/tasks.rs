//! `scope`, `spawn` and `race`, which turn into calls of `std::sync`.
//!
//! The tasks of a scope can use everything that lives longer than the scope. The borrow check sees
//! this because the scope holds what its tasks borrow, and is still in use when it ends.

use crate::body::{Body, mk};
use crate::defs::{Checker, Def};
use crate::tir::{Bind, Expr, ExprKind, FnId, LocalId, Pat, PatKind, Stmt};
use crate::ty::Ty;
use ahom_syntax::ast;
use ahom_syntax::{Diagnostic, Span};

impl Checker<'_> {
    /// Finds the functions that tasks turn into.
    pub fn find_tasks(&mut self) {
        for name in ["new_scope", "spawn", "new_race", "run", "finish"] {
            let def = self.std_def("sync", name);
            let Some(Def::Fn(id)) = def else { unreachable!("`std::sync::{name}` exists") };
            self.tasks.push(id);
        }
    }

    /// Whether what the last argument of this function borrows stays in use as long as the scope
    /// that the first one refers to.
    pub fn joins_scope(&self, id: FnId) -> bool {
        id == self.tasks[1] || id == self.tasks[3]
    }
}

impl<'a> Body<'_, 'a> {
    fn std_call(&mut self, which: usize, args: Vec<Expr>, ty: Option<&Ty>, span: Span) -> Expr {
        let id = self.ck.tasks[which];
        let targs = self.fn_args(id, Vec::new(), &[], span);
        let (params, ret) = self.signature(id, &targs, span);
        for (p, a) in params.iter().zip(&args) {
            self.unify(p, &a.ty);
        }
        if let Some(ty) = ty {
            self.unify(ty, &ret);
        }
        mk(ExprKind::Call(id, targs, args), ret, span)
    }

    fn put(&mut self, name: &str, init: Expr, stmts: &mut Vec<Stmt>) -> LocalId {
        let (ty, span) = (init.ty.clone(), init.span);
        let id = self.local(name, ty.clone(), false, span);
        let pat = Pat { kind: PatKind::Bind(id, Bind::Move, None), ty, span };
        stmts.push(Stmt::Let { pat, init, els: None });
        id
    }

    fn lent(&self, id: LocalId, span: Span) -> Expr {
        let ty = self.locals[id].ty.clone();
        let it = mk(ExprKind::Local(id), ty.clone(), span);
        mk(ExprKind::Ref(false, Box::new(it)), ty.shared(), span)
    }

    fn no_tasks(&mut self, span: Span) -> bool {
        if self.pure {
            self.error("E0503", span, "a contract only looks at values, and cannot start tasks");
        }
        self.pure
    }

    pub fn scope(&mut self, b: &'a ast::Block, wanted: Option<&Ty>, span: Span) -> Expr {
        if self.no_tasks(span) {
            return self.err(span);
        }
        let mut stmts = Vec::new();
        let made = self.std_call(0, Vec::new(), None, span);
        let id = self.put("scope", made, &mut stmts);
        // Closures take this reference with them, also those with `move`.
        let lent = self.lent(id, span);
        let id = self.put("tasks", lent, &mut stmts);
        self.tasks.push(id);
        let body = self.block(b, wanted);
        self.tasks.pop();
        let ty = body.ty.clone();
        mk(ExprKind::Block(stmts, Some(Box::new(body))), ty, span)
    }

    /// `spawn(f)`
    pub fn spawn(&mut self, targs: Vec<Ty>, args: &'a [ast::Expr], span: Span) -> Expr {
        let Some(&scope) = self.tasks.last() else {
            let d = Diagnostic::error("E0503", span, "`spawn` belongs in a `scope`")
                .help("the end of `scope { .. }` waits for the tasks that were started in it");
            self.ck.diags.push(d);
            args.iter().for_each(|a| drop(self.expr(a, None)));
            return self.err(span);
        };
        let id = self.ck.tasks[1];
        let (params, ret) = self.signature(id, &targs, span);
        let mut all = vec![mk(ExprKind::Local(scope), self.locals[scope].ty.clone(), span)];
        // The new task cannot start others for the scope that waits for it.
        let task = matches!(args.first().map(|a| &a.kind), Some(ast::ExprKind::Closure { .. }));
        let outer = if task { std::mem::take(&mut self.tasks) } else { self.tasks.clone() };
        all.extend(self.arguments(args, &params[1..], span));
        self.tasks = outer;
        self.progress();
        mk(ExprKind::Call(id, targs, all), ret, span)
    }

    /// Each way of a `race` is a closure already.
    pub fn race(&mut self, ways: &'a [ast::Expr], wanted: Option<&Ty>, span: Span) -> Expr {
        if self.no_tasks(span) {
            return self.err(span);
        }
        if ways.is_empty() {
            self.error("E0503", span, "a `race` needs at least one way to an end");
            return self.err(span);
        }
        let mut stmts = Vec::new();
        let made = self.std_call(2, Vec::new(), None, span);
        let first = self.put("first", made, &mut stmts);
        let made = self.std_call(0, Vec::new(), None, span);
        let scope = self.put("scope", made, &mut stmts);
        let mut result = None;
        for w in ways {
            let id = self.ck.tasks[3];
            let targs = self.fn_args(id, Vec::new(), &[], span);
            let (params, _) = self.signature(id, &targs, span);
            let args = vec![self.lent(scope, span), self.lent(first, span)];
            self.unify(&params[1], &args[1].ty);
            match (&result, wanted) {
                (None, Some(w)) => drop(self.unify(&targs[0], w)),
                (Some(r), _) => drop(self.unify(&targs[0], r)),
                _ => {}
            }
            result = Some(targs[0].clone());
            let mut args = args;
            args.push(self.check(w, &params[2]));
            self.progress();
            stmts.push(Stmt::Expr(mk(ExprKind::Call(id, targs, args), Ty::unit(), w.span)));
        }
        let moved = |s: &Self, id: LocalId| {
            let mut e = mk(ExprKind::Local(id), s.locals[id].ty.clone(), span);
            e.moves = true;
            e
        };
        let args = vec![moved(self, scope), moved(self, first)];
        let end = self.std_call(4, args, result.as_ref(), span);
        let ty = end.ty.clone();
        mk(ExprKind::Block(stmts, Some(Box::new(end))), ty, span)
    }
}
