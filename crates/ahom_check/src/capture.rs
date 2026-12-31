//! Finds the variables that a closure uses from outside, and how.

use crate::tir::{Bind, Expr, ExprKind, FnKind, LocalId, Pat, PatKind, Stmt};
use ahom_syntax::Span;
use std::collections::BTreeMap;
use std::ops::Range;

/// Looking at a variable, changing it, and moving it away ask for `Fn`, `FnMut` and `FnOnce`.
pub struct Uses {
    pub found: BTreeMap<LocalId, (FnKind, Span)>,
    inside: Range<LocalId>,
    /// Variables for `old(..)` and for the services of the system. They have numbers inside, but belong to the function.
    olds: Vec<LocalId>,
}

impl Uses {
    pub fn new(inside: Range<LocalId>, olds: &[LocalId]) -> Uses {
        Uses { found: BTreeMap::new(), inside, olds: olds.to_vec() }
    }

    fn add(&mut self, id: LocalId, used: FnKind, span: Span) {
        if self.inside.contains(&id) && !self.olds.contains(&id) {
            return;
        }
        let e = self.found.entry(id).or_insert((used, span));
        if used > e.0 {
            *e = (used, span);
        }
    }

    /// `e` is used as a value.
    pub fn walk(&mut self, e: &mut Expr) {
        if e.kind.is_place() {
            let used = if e.moves { FnKind::Once } else { FnKind::Fn };
            return self.place(e, used);
        }
        match &mut e.kind {
            ExprKind::Ref(m, e) => self.place(e, if *m { FnKind::Mut } else { FnKind::Fn }),
            ExprKind::Assign(_, place, value) => {
                self.walk(value);
                self.place(place, FnKind::Mut);
            }
            ExprKind::Let(p, e) => {
                let used = bound(p);
                self.place(e, used);
            }
            ExprKind::Match(e, arms) => {
                let used = arms.iter_mut().map(|a| bound(&mut a.pat)).max();
                self.place(e, used.unwrap_or(FnKind::Fn));
                for a in arms {
                    a.guard.iter_mut().for_each(|g| self.walk(g));
                    self.walk(&mut a.body);
                }
            }
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    match s {
                        Stmt::Declare { .. } | Stmt::RunDefers(_) => {}
                        Stmt::Expr(e) | Stmt::Defer(_, e) => self.walk(e),
                        Stmt::Let { pat, init, els } => {
                            let used = bound(pat);
                            self.place(init, used);
                            els.iter_mut().for_each(|e| self.walk(e));
                        }
                    }
                }
                tail.iter_mut().for_each(|e| self.walk(e));
            }
            ExprKind::Adt { fields, base, .. } => {
                fields.iter_mut().for_each(|f| self.walk(&mut f.1));
                if let Some(b) = base {
                    let moves = b.fields.iter().any(|f| f.2);
                    self.place(&mut b.expr, if moves { FnKind::Once } else { FnKind::Fn });
                }
            }
            ExprKind::Closure { captures, .. } => {
                for c in captures {
                    let used = match c.how {
                        Bind::Copy | Bind::Ref(false) => FnKind::Fn,
                        Bind::Ref(true) => FnKind::Mut,
                        Bind::Move => FnKind::Once,
                    };
                    self.add(c.local, used, c.span);
                }
            }
            _ => e.children().into_iter().for_each(|e| self.walk(e)),
        }
    }

    fn place(&mut self, e: &mut Expr, used: FnKind) {
        let span = e.span;
        match &mut e.kind {
            ExprKind::Local(id) => self.add(*id, used, span),
            ExprKind::Field(e, _) | ExprKind::Deref(e) => self.place(e, used),
            ExprKind::Index(e, i) | ExprKind::Slice(e, i) => {
                self.place(e, used);
                self.walk(i);
            }
            _ => self.walk(e),
        }
    }
}

/// What the names in a pattern do with the value it is matched against.
fn bound(p: &mut Pat) -> FnKind {
    let own = match &p.kind {
        PatKind::Bind(_, Bind::Move, _) => FnKind::Once,
        PatKind::Bind(_, Bind::Ref(true), _) => FnKind::Mut,
        _ => FnKind::Fn,
    };
    p.children().into_iter().map(bound).max().unwrap_or(FnKind::Fn).max(own)
}
