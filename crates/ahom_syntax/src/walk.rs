//! Visits every expression of a syntax tree.

use crate::ast::*;

/// Calls `f` with each expression, from the outside in. `f` returns whether to leave out what is
/// inside. Items within blocks are not visited, since they cannot see what is around them.
pub fn expr(e: &mut Expr, f: &mut dyn FnMut(&mut Expr) -> bool) {
    if f(e) {
        return;
    }
    match &mut e.kind {
        ExprKind::Lit(_) | ExprKind::Path(_) | ExprKind::Continue(_) => {}
        ExprKind::Text(parts) => {
            for p in parts {
                if let StrPart::Expr { expr: e, .. } = p {
                    expr(e, f);
                }
            }
        }
        ExprKind::Struct { fields, base, .. } => {
            fields.iter_mut().filter_map(|x| x.1.as_mut()).for_each(|e| expr(e, f));
            base.iter_mut().for_each(|e| expr(e, f));
        }
        ExprKind::Tuple(es) | ExprKind::Array(es) | ExprKind::Race(es) => {
            es.iter_mut().for_each(|e| expr(e, f))
        }
        ExprKind::Paren(e)
        | ExprKind::Unary(_, e)
        | ExprKind::Ref(_, e)
        | ExprKind::Cast(e, _)
        | ExprKind::Field(e, _)
        | ExprKind::Question(e)
        | ExprKind::Fail(e)
        | ExprKind::Closure { body: e, .. } => expr(e, f),
        ExprKind::Repeat(a, b)
        | ExprKind::Binary(_, a, b)
        | ExprKind::Assign(_, a, b)
        | ExprKind::Index(a, b) => {
            expr(a, f);
            expr(b, f);
        }
        ExprKind::Range { lo, hi, .. } => {
            lo.iter_mut().chain(hi).for_each(|e| expr(e, f));
        }
        ExprKind::Call(e, es) | ExprKind::MethodCall { recv: e, args: es, .. } => {
            expr(e, f);
            es.iter_mut().for_each(|e| expr(e, f));
        }
        ExprKind::Catch(e, all) | ExprKind::Match(e, all) => {
            expr(e, f);
            for a in all {
                a.guard.iter_mut().for_each(|e| expr(e, f));
                expr(&mut a.body, f);
            }
        }
        ExprKind::Block(b)
        | ExprKind::Unsafe(b)
        | ExprKind::Try(b)
        | ExprKind::Scope(b)
        | ExprKind::Loop { body: b, .. } => block(b, f),
        ExprKind::If { cond, then, els } => {
            conditions(cond, f);
            block(then, f);
            els.iter_mut().for_each(|e| expr(e, f));
        }
        ExprKind::While { cond, body, .. } => {
            conditions(cond, f);
            block(body, f);
        }
        ExprKind::For { iter, body, .. } => {
            expr(iter, f);
            block(body, f);
        }
        ExprKind::Break(_, e) | ExprKind::Return(e) => e.iter_mut().for_each(|e| expr(e, f)),
        ExprKind::Provide(es, b) => {
            es.iter_mut().for_each(|e| expr(e, f));
            block(b, f);
        }
    }
}

fn conditions(cs: &mut [Cond], f: &mut dyn FnMut(&mut Expr) -> bool) {
    for c in cs {
        match c {
            Cond::Let(_, e) | Cond::Expr(e) => expr(e, f),
        }
    }
}

pub fn block(b: &mut Block, f: &mut dyn FnMut(&mut Expr) -> bool) {
    for s in &mut b.stmts {
        match &mut s.kind {
            StmtKind::Let { init, els, .. } => {
                init.iter_mut().for_each(|e| expr(e, f));
                els.iter_mut().for_each(|b| block(b, f));
            }
            StmtKind::Expr { expr: e, .. }
            | StmtKind::Defer { expr: e, .. }
            | StmtKind::Invariant(e)
            | StmtKind::Decreases(e) => expr(e, f),
            StmtKind::Ghost(b) => block(b, f),
            StmtKind::Item(_) => {}
        }
    }
    b.tail.iter_mut().for_each(|e| expr(e, f));
}
