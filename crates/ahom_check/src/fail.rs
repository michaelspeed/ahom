//! Failures with types, and code that runs when a block is left.
//!
//! A function with `fails { A, B }` gives a `Tried<T, A, B, !, ..>`, an enum of the prelude that
//! programs do not see. `try` is a loop that runs once, which a failure inside of it leaves early.

use crate::body::{Body, mk};
use crate::builtins::{OPTION, RESULT, TRIED};
use crate::contract::Outside;
use crate::defs::{Def, Ns};
use crate::tir::{self, Bind, Expr, ExprKind, LoopId, Pat, PatKind, Stmt};
use crate::ty::{Cap, Ty};
use ahom_syntax::ast::{self, Block};
use ahom_syntax::{Diagnostic, Span};

/// A function can fail in this many ways.
pub const MOST: usize = 8;

/// Where a failure goes.
#[derive(Clone)]
pub enum Handler {
    /// Out of the function, which lists these types.
    Row(Vec<Ty>),
    /// It ends the program. Only a test may fail with any type.
    Panic { what: &'static str, row: Option<Vec<Ty>> },
    /// Out of a `try`. The types are found on the way. One with a single type gives a `Result`.
    Try { id: LoopId, row: Vec<Ty>, single: Option<Ty>, value: Ty, defers: usize },
}

/// The result of a function that can fail.
pub fn tried(ty: Ty, row: &[Ty]) -> Ty {
    let mut args = vec![ty];
    args.extend(row.iter().cloned());
    args.resize(MOST + 1, Ty::Never);
    Ty::Adt(TRIED, args)
}

/// Splits the result of a function that can fail into its value and its failures.
pub fn parts(ty: &Ty) -> Option<(Ty, Vec<Ty>)> {
    let Ty::Adt(TRIED, args) = ty else { return None };
    let row = args[1..].iter().filter(|t| **t != Ty::Never).cloned().collect();
    Some((args[0].clone(), row))
}

fn variant(adt: usize, variant: usize, value: Expr, ty: Ty) -> Expr {
    let span = value.span;
    mk(ExprKind::Adt { adt, variant, fields: vec![(0, value)], base: None }, ty, span)
}

fn unit(span: Span) -> Expr {
    mk(ExprKind::Tuple(Vec::new()), Ty::unit(), span)
}

impl<'a> Body<'_, 'a> {
    /// Leaves the function with a value.
    pub fn give_back(&mut self, value: Option<Expr>, span: Span) -> Expr {
        let value = match (self.handlers.first(), self.ret.clone()) {
            (Some(Handler::Row(row)), Some(ret)) => {
                let ty = tried(ret, row);
                Some(variant(TRIED, 0, value.unwrap_or_else(|| unit(span)), ty))
            }
            _ => value,
        };
        self.leave(value, 0, false, span, ExprKind::Return)
    }

    /// Runs what was deferred since `from`, and then leaves.
    pub fn leave(
        &mut self,
        value: Option<Expr>,
        from: usize,
        failed: bool,
        span: Span,
        how: impl FnOnce(Option<Box<Expr>>) -> ExprKind,
    ) -> Expr {
        let mut stmts = Vec::new();
        let value = self.run_defers(value, from, failed, &mut stmts);
        let out = mk(how(value.map(Box::new)), Ty::Never, span);
        if stmts.is_empty() {
            return out;
        }
        mk(ExprKind::Block(stmts, Some(Box::new(out))), Ty::Never, span)
    }

    /// The value is computed first, and kept while the deferred code runs.
    pub fn run_defers(
        &mut self,
        value: Option<Expr>,
        from: usize,
        failed: bool,
        stmts: &mut Vec<Stmt>,
    ) -> Option<Expr> {
        let due = self.defers[from..].iter().rev().filter(|d| failed || !d.1);
        let due: Vec<usize> = due.map(|d| d.0).collect();
        if due.is_empty() || value.as_ref().is_some_and(|v| self.at(&v.ty) == Ty::Never) {
            return value;
        }
        let value = value.map(|v| {
            let (pat, kept) = self.bound(&v.ty.clone(), v.span);
            stmts.push(Stmt::Let { pat, init: v, els: None });
            kept
        });
        stmts.push(Stmt::RunDefers(due));
        value
    }

    pub fn defer(&mut self, on_failure: bool, e: &'a ast::Expr, span: Span) -> Stmt {
        let nowhere = match self.handlers.last() {
            None => true,
            Some(Handler::Panic { row: Some(row), .. }) => row.is_empty(),
            _ => false,
        };
        if on_failure && nowhere && !self.returns_result() {
            let d = Diagnostic::warning("W0504", span, "nothing here can fail, so this never runs")
                .help("`defer` runs every time that the block is left");
            self.ck.diags.push(d);
        }
        if self.pure {
            self.error("E0502", span, "a contract only looks at values, and has nothing to defer");
        }
        let outer = self.outside(Outside::default());
        let e = self.expr(e, None);
        self.back(outer);
        let id = self.next_defer;
        self.next_defer += 1;
        self.defers.push((id, on_failure));
        Stmt::Defer(id, e)
    }

    fn returns_result(&self) -> bool {
        let ret = self.ret.as_ref().map(|t| self.at(t));
        matches!(ret, Some(Ty::Adt(RESULT | OPTION, _) | Ty::Infer(_)))
    }

    /// A new variable for a value, and a use of it.
    fn bound(&mut self, ty: &Ty, span: Span) -> (Pat, Expr) {
        let id = self.local("value", ty.clone(), false, span);
        let kind = PatKind::Bind(id, Bind::Move, None);
        (Pat { kind, ty: ty.clone(), span }, mk(ExprKind::Local(id), ty.clone(), span))
    }

    /// Refuses a call that can fail when nothing looks at that.
    pub fn handled(&mut self, e: Expr) -> Expr {
        let Some((_, row)) = parts(&self.full(&e.ty)) else { return e };
        let message = format!("this call can fail with {}", self.list(&row));
        let d = Diagnostic::error("E0502", e.span, message)
            .help("`?` after it passes the failure on, and `catch { .. }` handles it");
        self.ck.diags.push(d);
        self.err(e.span)
    }

    fn list(&self, row: &[Ty]) -> String {
        let names: Vec<String> = row.iter().map(|t| format!("`{}`", self.show(t))).collect();
        match names.split_last() {
            Some((last, [])) => last.clone(),
            Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
            None => "nothing".into(),
        }
    }

    /// An operand of `?` or `catch`, which can be a call that fails.
    fn fallible(&mut self, e: &'a ast::Expr) -> Expr {
        match &e.kind {
            ast::ExprKind::Call(f, args) => self.call(f, args, None, e.span),
            ast::ExprKind::MethodCall { recv, name, targs, args } => {
                self.method(recv, name, targs, args, e.span)
            }
            ast::ExprKind::Paren(e) => self.fallible(e),
            _ => self.expr(e, None),
        }
    }

    pub fn question(&mut self, e: &'a ast::Expr, span: Span) -> Expr {
        let e = self.fallible(e);
        let (adt, args) = match self.at(&e.ty) {
            Ty::Adt(id @ (OPTION | RESULT | TRIED), args) => (id, args),
            Ty::Error => return self.err(span),
            Ty::Never => return e,
            other => {
                let found = self.quote(&other);
                let message =
                    format!("`?` needs an `Option`, a `Result` or a call that fails, not {found}");
                self.error("E0201", e.span, message);
                return self.err(span);
            }
        };
        let ty = e.ty.clone();
        let whole = |variant, pats| Pat {
            kind: PatKind::Variant(adt, variant, pats),
            ty: ty.clone(),
            span,
        };
        let (pat, value) = self.bound(&args[0], span);
        let good = if adt == OPTION { 1 } else { 0 };
        let mut arms = vec![tir::Arm { pat: whole(good, vec![pat]), guard: None, body: value }];
        if adt == OPTION {
            let body = self.give_none(span);
            arms.push(tir::Arm { pat: whole(0, Vec::new()), guard: None, body });
        }
        for (i, t) in args.iter().enumerate().skip(1) {
            if self.at(t) == Ty::Never && adt == TRIED {
                continue;
            }
            let (pat, value) = self.bound(t, span);
            let body = self.fail_with(value, span);
            arms.push(tir::Arm { pat: whole(i, vec![pat]), guard: None, body });
        }
        mk(ExprKind::Match(Box::new(e), arms), args[0].clone(), span)
    }

    fn give_none(&mut self, span: Span) -> Expr {
        let Some(ret) = self.ret.clone() else {
            self.error("E0002", span, "there is nothing to return from here");
            return self.err(span);
        };
        if let Some(Handler::Try { .. }) = self.handlers.last() {
            let d = Diagnostic::error("E0502", span, "a `None` is not a failure inside of `try`")
                .help("`let Some(x) = .. else { fail .. };` says what the failure is");
            self.ck.diags.push(d);
            return self.err(span);
        }
        match self.at(&ret) {
            Ty::Adt(OPTION, _) => {}
            Ty::Error => return self.err(span),
            _ => {
                let found = self.quote(&ret);
                let message =
                    format!("this `?` needs a function that returns `Option`, not {found}");
                self.error("E0201", span, message);
                return self.err(span);
            }
        }
        let kind = ExprKind::Adt { adt: OPTION, variant: 0, fields: Vec::new(), base: None };
        let mut none = mk(kind, ret.clone(), span);
        if let Some(Handler::Row(row)) = self.handlers.first() {
            none = variant(TRIED, 0, none, tried(ret, row));
        }
        self.leave(Some(none), 0, true, span, ExprKind::Return)
    }

    pub fn fail(&mut self, e: &'a ast::Expr, span: Span) -> Expr {
        let wanted = match self.handlers.last() {
            Some(Handler::Row(row) | Handler::Panic { row: Some(row), .. }) if row.len() == 1 => {
                Some(row[0].clone())
            }
            Some(Handler::Try { single: Some(t), .. }) => Some(t.clone()),
            _ => None,
        };
        let e = self.expr(e, wanted.as_ref());
        self.fail_with(e, span)
    }

    /// The position of a type in a row of failures.
    fn slot(&mut self, row: &[Ty], ty: &Ty) -> Option<usize> {
        let ty = self.full(ty);
        if let Some(i) = row.iter().position(|t| self.full(t) == ty) {
            return Some(i);
        }
        // An open type can still become one of them.
        match row {
            [one] if ty.is_open() && self.unify(one, &ty) => Some(0),
            _ => None,
        }
    }

    /// Takes a failure to whoever handles it.
    fn fail_with(&mut self, value: Expr, span: Span) -> Expr {
        let ty = value.ty.clone();
        if matches!(self.at(&ty), Ty::Error | Ty::Never) {
            return value;
        }
        match self.handlers.last().cloned() {
            Some(Handler::Row(row)) => {
                let Some(at) = self.slot(&row, &ty) else { return self.unlisted(&ty, span) };
                let ret = self.ret.clone().expect("a function returns something");
                let failed = variant(TRIED, at + 1, value, tried(ret, &row));
                self.leave(Some(failed), 0, true, span, ExprKind::Return)
            }
            Some(Handler::Panic { what, row }) => {
                if let Some(row) = row
                    && self.slot(&row, &ty).is_none()
                {
                    return self.unlisted(&ty, span);
                }
                self.stop_with(what, value, span)
            }
            Some(Handler::Try { id, row, single: Some(one), value: whole, defers }) => {
                if !self.unify(&one, &ty) {
                    let message = format!(
                        "this fails with {}, but the `try` around it already fails with {}",
                        self.quote(&ty),
                        self.quote(&one)
                    );
                    let d = Diagnostic::error("E0502", span, message)
                        .help("`try { .. } catch { .. }` handles several types");
                    self.ck.diags.push(d);
                    return self.err(span);
                }
                if row.is_empty() {
                    self.note_failure(ty);
                }
                let failed = variant(RESULT, 1, value, whole);
                self.leave(Some(failed), defers, true, span, |v| ExprKind::Break(id, v))
            }
            Some(Handler::Try { id, row, single: None, value: whole, defers }) => {
                let at = match self.slot(&row, &ty) {
                    Some(at) => at,
                    None if row.len() == MOST => {
                        let message = format!("a `try` can fail in at most {MOST} ways");
                        self.error("E0502", span, message);
                        return self.err(span);
                    }
                    None => {
                        let Ty::Adt(_, args) = &whole else { unreachable!() };
                        self.unify(&args[row.len() + 1], &ty);
                        self.note_failure(ty);
                        row.len()
                    }
                };
                let failed = variant(TRIED, at + 1, value, whole);
                self.leave(Some(failed), defers, true, span, |v| ExprKind::Break(id, v))
            }
            None => self.give_err(value, span),
        }
    }

    fn note_failure(&mut self, ty: Ty) {
        if let Some(Handler::Try { row, .. }) = self.handlers.last_mut() {
            row.push(ty);
        }
    }

    /// Without `fails`, a failure can still become the `Err` that a function returns.
    fn give_err(&mut self, value: Expr, span: Span) -> Expr {
        let Some(ret) = self.ret.clone() else {
            let d = Diagnostic::error("E0502", span, "a failure cannot leave this place")
                .help("handle it here with `catch { .. }`");
            self.ck.diags.push(d);
            return self.err(span);
        };
        match self.at(&ret) {
            Ty::Adt(RESULT, args) => {
                if !self.unify(&args[1], &value.ty) {
                    self.mismatch(span, &args[1], &value.ty);
                    return self.err(span);
                }
                let failed = variant(RESULT, 1, value, ret);
                self.leave(Some(failed), 0, true, span, ExprKind::Return)
            }
            Ty::Error => self.err(span),
            _ => self.unlisted(&value.ty, span),
        }
    }

    fn unlisted(&mut self, ty: &Ty, span: Span) -> Expr {
        let name = self.show(ty);
        let message = format!("this can fail with `{name}`, which the function does not list");
        let d = Diagnostic::error("E0502", span, message).help(format!(
            "add `{name}` to `fails {{ .. }}` in the function's header, or handle it with `catch`"
        ));
        self.ck.diags.push(d);
        self.err(span)
    }

    /// Ends the program with the failure as its message.
    fn stop_with(&mut self, what: &str, value: Expr, span: Span) -> Expr {
        self.later.push(crate::body::Later::Has(value.ty.clone(), Cap::Debug, span, "text"));
        let ty = value.ty.clone().shared();
        let expr = mk(ExprKind::Ref(false, Box::new(value)), ty, span);
        let parts = vec![
            tir::TextPart::Text(format!("{what} failed with ")),
            tir::TextPart::Value { expr, debug: true },
        ];
        let text = mk(ExprKind::Text(parts), Ty::String, span);
        let mut stmts = Vec::new();
        let text = self.run_defers(Some(text), 0, true, &mut stmts).unwrap();
        let text = mk(ExprKind::Ref(false, Box::new(text)), Ty::String.shared(), span);
        let text = mk(ExprKind::Unsize(Box::new(text)), Ty::str_ref(), span);
        let stop = mk(ExprKind::Builtin(tir::Builtin::Panic, vec![text]), Ty::Never, span);
        mk(ExprKind::Block(stmts, Some(Box::new(stop))), Ty::Never, span)
    }

    /// The loop that stands for a `try`. `value` is the type it gives, and `good` what is inside.
    fn try_loop(
        &mut self,
        b: &'a Block,
        value: Ty,
        good: &Ty,
        single: Option<Ty>,
    ) -> (Expr, Vec<Ty>) {
        let (id, defers) = (self.new_loop(), self.defers.len());
        let adt = if single.is_some() { RESULT } else { TRIED };
        let row = Vec::new();
        self.handlers.push(Handler::Try { id, row, single, value: value.clone(), defers });
        let body = self.block(b, Some(good));
        let body = self.coerce(body, good);
        let Some(Handler::Try { row, .. }) = self.handlers.pop() else { unreachable!() };
        let done = variant(adt, 0, body, value.clone());
        let done = mk(ExprKind::Break(id, Some(Box::new(done))), Ty::Never, b.span);
        (mk(ExprKind::Loop(id, Box::new(done)), value, b.span), row)
    }

    /// `try { .. }` by itself gives a `Result`.
    pub fn try_expr(&mut self, b: &'a Block, wanted: Option<&Ty>, span: Span) -> Expr {
        let (good, bad) = match wanted.map(|t| self.at(t)) {
            Some(Ty::Adt(RESULT, args)) => (args[0].clone(), args[1].clone()),
            _ => (self.any(span), self.any(span)),
        };
        let value = Ty::Adt(RESULT, vec![good.clone(), bad.clone()]);
        let (e, row) = self.try_loop(b, value, &good, Some(bad.clone()));
        if row.is_empty() && matches!(self.at(&bad), Ty::Infer(_)) {
            self.unify(&bad, &Ty::Never);
        }
        e
    }

    pub fn catch(
        &mut self,
        e: &'a ast::Expr,
        arms: &'a [ast::Arm],
        wanted: Option<&Ty>,
        span: Span,
    ) -> Expr {
        let (e, row) = match &e.kind {
            ast::ExprKind::Try(b) => {
                let good = wanted.cloned().unwrap_or_else(|| self.any(span));
                let mut args = vec![good.clone()];
                args.extend((0..MOST).map(|_| self.any(span)));
                let (e, row) = self.try_loop(b, Ty::Adt(TRIED, args.clone()), &good, None);
                for t in &args[row.len() + 1..] {
                    self.unify(t, &Ty::Never);
                }
                (e, row)
            }
            _ => {
                let e = self.fallible(e);
                let row = match self.at(&e.ty) {
                    Ty::Adt(RESULT, args) => vec![args[1].clone()],
                    Ty::Adt(TRIED, args) => {
                        args[1..].iter().filter(|t| self.at(t) != Ty::Never).cloned().collect()
                    }
                    Ty::Error => return self.err(span),
                    _ => Vec::new(),
                };
                (e, row)
            }
        };
        if row.is_empty() {
            if !self.ck.diags.iter().any(Diagnostic::is_error) {
                self.error("E0502", e.span, "this cannot fail, so there is nothing to catch");
            }
            return self.err(span);
        }
        let Ty::Adt(adt, args) = self.at(&e.ty) else { unreachable!() };
        let ty = e.ty.clone();
        let (pat, value) = self.bound(&args[0], span);
        let pat = Pat { kind: PatKind::Variant(adt, 0, vec![pat]), ty: ty.clone(), span };
        let mut out = vec![tir::Arm { pat, guard: None, body: value }];
        let mut result = match wanted {
            Some(t) => Some(t.clone()),
            None if self.at(&args[0]) == Ty::Never => None,
            None => Some(args[0].clone()),
        };
        // What the call gives has to fit as well.
        if let Some(t) = &result {
            let body = out.pop().unwrap();
            out.push(tir::Arm { body: self.coerce(body.body, t), ..body });
        }
        for arm in arms {
            let Some(at) = self.caught(arm, &row) else { continue };
            let wrap = |pat: Pat| match at {
                None => pat,
                Some(i) => {
                    let span = pat.span;
                    Pat { kind: PatKind::Variant(adt, i + 1, vec![pat]), ty: ty.clone(), span }
                }
            };
            let of = at.map_or(ty.clone(), |i| row[i].clone());
            let arm = self.arm(arm, &of, &mut result, wrap);
            out.push(arm);
        }
        let ty = result.unwrap_or(Ty::Never);
        mk(ExprKind::Match(Box::new(e), out), ty, span)
    }

    /// Which failure an arm is about. `Some(None)` means every one.
    fn caught(&mut self, arm: &'a ast::Arm, row: &[Ty]) -> Option<Option<usize>> {
        let ty = match &arm.ty {
            Some(t) => Some(self.ty(t)),
            None if matches!(arm.pat.kind, ast::PatKind::Wild) => return Some(None),
            None if row.len() == 1 => return Some(Some(0)),
            None => self.pat_type(&arm.pat)?,
        };
        let Some(ty) = ty else {
            let message = format!("this could be {}", self.list(row));
            let d = Diagnostic::error("E0502", arm.pat.span, message)
                .help("write the type after the name, as in `e: Problem => ..`");
            self.ck.diags.push(d);
            return None;
        };
        if ty == Ty::Error {
            return None;
        }
        let at = row.iter().position(|t| match (&self.full(t), &ty) {
            (Ty::Adt(a, _), Ty::Adt(b, _)) if arm.ty.is_none() => a == b,
            (a, b) => a == b,
        });
        if at.is_none() {
            let message = format!("this fails with {}, not {}", self.list(row), self.quote(&ty));
            self.error("E0502", arm.pat.span, message);
            return None;
        }
        Some(at)
    }

    /// The type of the values that a pattern can match, if the pattern says so. Gives `None` after
    /// an error.
    fn pat_type(&mut self, p: &'a ast::Pat) -> Option<Option<Ty>> {
        let own;
        let path = match &p.kind {
            ast::PatKind::Bind { name, sub: None, .. } if self.is_constructor(&name.name) => {
                let segments = vec![ast::Segment { ident: name.clone(), args: Vec::new() }];
                own = ast::Path { global: false, segments, span: p.span };
                &own
            }
            ast::PatKind::Paren(p) | ast::PatKind::Bind { sub: Some(p), .. } => {
                return self.pat_type(p);
            }
            ast::PatKind::Or(ps) => return self.pat_type(ps.first()?),
            ast::PatKind::Path(p) | ast::PatKind::TupleStruct(p, _) => p,
            ast::PatKind::Struct { path, .. } => path,
            _ => return Some(None),
        };
        if let Ok((Def::Const(id), _)) = self.ck.resolve(self.module, path, Ns::Value) {
            return Some(Some(self.ck.consts[id].ty.clone()));
        }
        let (adt, _, args) = self.constructor(path)?;
        Some(Some(Ty::Adt(adt, args)))
    }
}

/// Puts the deferred code at the places where blocks are left.
pub fn expand(e: &mut Expr) {
    let mut known = Vec::new();
    place(e, &mut known);
}

fn place(e: &mut Expr, known: &mut Vec<(usize, Expr)>) {
    let ExprKind::Block(stmts, tail) = &mut e.kind else {
        for c in e.children() {
            place(c, known);
        }
        return;
    };
    let mut out = Vec::new();
    for mut s in std::mem::take(stmts) {
        match &mut s {
            Stmt::Defer(..) => {
                let Stmt::Defer(id, mut e) = s else { unreachable!() };
                place(&mut e, known);
                known.push((id, e));
                continue;
            }
            Stmt::RunDefers(ids) => {
                for id in ids.iter() {
                    // A block that is refused may hold none.
                    if let Some((_, e)) = known.iter().find(|k| k.0 == *id) {
                        out.push(Stmt::Expr(e.clone()));
                    }
                }
                continue;
            }
            Stmt::Expr(e) => place(e, known),
            Stmt::Let { init, els, .. } => {
                place(init, known);
                els.iter_mut().for_each(|e| place(e, known));
            }
            Stmt::Declare { .. } => {}
        }
        out.push(s);
    }
    *stmts = out;
    tail.iter_mut().for_each(|e| place(e, known));
}
