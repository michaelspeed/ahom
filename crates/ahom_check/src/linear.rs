//! Checks that each value of a `linear struct` is used up exactly once. Moves already see to it
//! that this happens at most once, so what is left is to find values that are still there at the
//! end.

use crate::builtins::{OPTION, RESULT, TRIED};
use crate::defs::{Checker, SelfKind};
use crate::flow::{Act, Flow, Kind, Place};
use crate::tir::{FnId, LocalId, Pat, PatKind};
use crate::ty::Ty;
use ahom_syntax::{Diagnostic, Span};
use std::collections::BTreeSet;

impl Checker<'_> {
    /// Whether values of the type have to be used up.
    pub fn is_linear(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Adt(OPTION | RESULT | TRIED, args) => args.iter().any(|t| self.is_linear(t)),
            Ty::Adt(id, _) => self.adts[*id].linear,
            Ty::Tuple(ts) => ts.iter().any(|t| self.is_linear(t)),
            _ => false,
        }
    }

    /// Whether the type puts a linear value where nothing would see to it that it is used up.
    fn hides_linear(&self, ty: &Ty) -> bool {
        let lost = |t: &Ty| self.is_linear(t) || self.hides_linear(t);
        match ty {
            Ty::Vec(t)
            | Ty::Box(t)
            | Ty::Array(t, _)
            | Ty::Slice(t)
            | Ty::Range(t)
            | Ty::Iter(t) => lost(t),
            Ty::Adt(OPTION | RESULT | TRIED, ts) | Ty::Tuple(ts) => {
                ts.iter().any(|t| self.hides_linear(t))
            }
            Ty::Adt(_, args) => args.iter().any(lost),
            Ty::Ref(_, t) | Ty::Ptr(_, t) => self.hides_linear(t),
            Ty::Closure(id, args) => {
                self.closures[*id].captures.iter().any(|(_, t)| lost(&t.subst(args)))
            }
            _ => false,
        }
    }

    /// The fields of ordinary types.
    pub fn check_linear_fields(&mut self, id: usize) {
        let adt = &self.adts[id];
        let mut diags = Vec::new();
        for f in adt.variants.iter().flat_map(|v| &v.fields) {
            if self.is_linear(&f.ty) && !adt.linear {
                let message = "only a `linear struct` can hold a linear value";
                diags.push(Diagnostic::error("E0412", f.span, message));
            } else if self.hides_linear(&f.ty) {
                diags.push(hidden(f.span));
            }
        }
        if adt.linear && !adt.caps.is_empty() {
            let copies =
                adt.caps.iter().any(|c| matches!(c, crate::ty::Cap::Copy | crate::ty::Cap::Clone));
            if copies {
                let message = "a linear value stands for one thing, so it cannot be copied";
                diags.push(Diagnostic::error("E0412", adt.span, message));
            }
        }
        self.diags.extend(diags);
    }
}

fn hidden(span: Span) -> Diagnostic {
    Diagnostic::error("E0412", span, "a linear value cannot be kept here")
        .help("it can be in a variable, a tuple, an `Option`, a `Result` or a `linear struct`")
}

impl Flow<'_, '_> {
    fn no_linear(&self) -> bool {
        !self.ck.adts.iter().any(|a| a.linear)
    }

    pub fn linear_type(&mut self, ty: &Ty, span: Span) {
        if !self.no_linear() && self.ck.hides_linear(ty) {
            self.diags.push(hidden(span));
        }
    }

    pub fn linear_variable(&mut self, id: LocalId, ty: &Ty, span: Span) {
        if self.no_linear() {
            return;
        }
        // A closure is reported where it is made.
        if !matches!(ty, Ty::Closure(..)) {
            self.linear_type(ty, span);
        }
        if self.ck.is_linear(ty) {
            self.linear.entry(id).or_insert(span);
        }
    }

    /// A value that is computed for nothing.
    pub fn linear_unused(&mut self, ty: &Ty, span: Span) {
        if !self.no_linear() && self.ck.is_linear(ty) {
            self.diags.push(self.unused(ty, span));
        }
    }

    fn unused(&self, ty: &Ty, span: Span) -> Diagnostic {
        let message = format!("this `{}` has to be used up", self.ck.show(ty));
        Diagnostic::error("E0412", span, message)
            .help("give it to a function that takes it, or take it apart with `let`")
    }

    /// Generic code may drop its values.
    pub fn linear_call(&mut self, id: FnId, targs: &[Ty], span: Span) {
        if self.no_linear() {
            return;
        }
        let f = &self.ck.fns[id];
        // A trait's function may work on a linear value, unless it could take it and lose it.
        let own =
            f.in_trait.is_some() && !(f.ast.body.is_some() && f.self_kind == Some(SelfKind::Value));
        let rest = if own { &targs[1..] } else { targs };
        // Nothing can be moved out of a shared reference.
        let looks = f.preds.is_empty()
            && f.self_kind != Some(SelfKind::Value)
            && f.params.iter().all(|t| matches!(t, Ty::Ref(false, _)) || !t.is_generic())
            && !targs.iter().any(|t| matches!(t, Ty::Closure(..) | Ty::Fn(..)));
        if looks && !rest.iter().any(|t| self.ck.hides_linear(t)) {
            return;
        }
        if rest.iter().any(|t| self.ck.is_linear(t) || self.ck.hides_linear(t)) {
            let message =
                format!("`{}` works on every type, so it could lose a linear value", f.name);
            self.diags.push(
                Diagnostic::error("E0412", span, message)
                    .help("take the value apart with `match` or `let` instead"),
            );
        }
    }

    /// On the way where a pattern does not fit, there may be nothing left to use up.
    pub fn linear_missed(&mut self, pat: &Pat, p: &Place) {
        if p.path.is_empty() && self.linear.contains_key(&p.root) && !self.leaves_linear(pat) {
            self.whole(Kind::Peek, p.root, pat.span);
        }
    }

    /// Whether a value that does not fit the pattern may be linear.
    fn leaves_linear(&self, p: &Pat) -> bool {
        match (&p.kind, &p.ty) {
            _ if !self.can_miss(p) => false,
            (PatKind::Bind(_, _, Some(p)), _) => self.leaves_linear(p),
            (PatKind::Or(ps), _) => ps.iter().all(|p| self.leaves_linear(p)),
            (PatKind::Variant(id @ (OPTION | RESULT | TRIED), at, ps), Ty::Adt(_, args)) => {
                let others = self.ck.adts[*id].variants.iter().enumerate().filter(|(i, _)| i != at);
                let mut fields = others.flat_map(|(_, v)| &v.fields);
                fields.any(|f| self.ck.is_linear(&f.ty.subst(args)))
                    || ps.iter().any(|p| self.leaves_linear(p))
            }
            (_, ty) => self.ck.is_linear(ty),
        }
    }

    fn can_miss(&self, p: &Pat) -> bool {
        match &p.kind {
            PatKind::Wild | PatKind::Bind(_, _, None) => false,
            PatKind::Bind(_, _, Some(p)) | PatKind::Deref(p) => self.can_miss(p),
            PatKind::Tuple(ps) => ps.iter().any(|p| self.can_miss(p)),
            PatKind::Variant(id, _, ps) => {
                self.ck.adts[*id].is_enum || ps.iter().any(|p| self.can_miss(p))
            }
            PatKind::Or(ps) => ps.iter().all(|p| self.can_miss(p)),
            PatKind::Lit(_) | PatKind::Range(..) | PatKind::Slice(..) => true,
        }
    }

    /// The names of a pattern do not own anything before its guard has decided.
    pub fn linear_peek(&mut self, p: &Pat) {
        match &p.kind {
            PatKind::Bind(id, _, sub) => {
                if self.linear.contains_key(id) {
                    self.whole(Kind::Peek, *id, p.span);
                }
                sub.iter().for_each(|p| self.linear_peek(p));
            }
            PatKind::Deref(p) => self.linear_peek(p),
            PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => {
                ps.iter().for_each(|p| self.linear_peek(p))
            }
            _ => {}
        }
    }

    /// Parts that a pattern skips while it takes the rest.
    pub fn linear_skipped(&mut self, p: &Pat) {
        if matches!(p.kind, PatKind::Wild) {
            self.linear_unused(&p.ty.clone(), p.span);
        }
    }

    pub fn check_linear(&mut self) {
        if self.linear.is_empty() {
            return;
        }
        let vars: Vec<LocalId> = self.linear.keys().copied().collect();
        let step = |s: &mut BTreeSet<LocalId>, a: &Act| {
            if !a.path.is_empty() || !self.linear.contains_key(&a.root) {
                return;
            }
            match a.kind {
                Kind::Write => drop(s.insert(a.root)),
                Kind::Move(_) | Kind::Spent | Kind::Peek | Kind::Declare | Kind::End => {
                    s.remove(&a.root);
                }
                _ => {}
            }
        };
        // The variables that may have a value at the start of each block that is reached.
        let mut states: Vec<Option<BTreeSet<LocalId>>> = vec![None; self.blocks.len()];
        states[0] = Some(BTreeSet::new());
        let mut todo = vec![0];
        while let Some(b) = todo.pop() {
            let mut s = states[b].clone().unwrap();
            self.blocks[b].acts.iter().for_each(|a| step(&mut s, a));
            for &n in &self.blocks[b].next {
                let old = states[n].take();
                let new = match &old {
                    Some(o) => o | &s,
                    None => s.clone(),
                };
                if old.as_ref() != Some(&new) {
                    todo.push(n);
                }
                states[n] = Some(new);
            }
        }
        let mut found: Vec<(LocalId, Kind, Span)> = Vec::new();
        for (b, s) in self.blocks.iter().zip(states) {
            let Some(mut s) = s else { continue };
            for a in &b.acts {
                let lost = matches!(a.kind, Kind::End | Kind::Write) && a.path.is_empty();
                if lost && s.contains(&a.root) && !found.iter().any(|f| f.0 == a.root) {
                    found.push((a.root, a.kind, a.span));
                }
                step(&mut s, a);
            }
        }
        for v in vars {
            let Some((_, kind, at)) = found.iter().find(|f| f.0 == v) else { continue };
            let span = self.linear[&v];
            let name = self.ck.source(span);
            let name = name.strip_prefix("mut ").unwrap_or(&name);
            let message = format!("`{name}` has to be used up");
            let end = if *kind == Kind::End {
                "it may still be there when it ends here"
            } else {
                "it may still be there when it is replaced here"
            };
            let d = Diagnostic::error("E0412", span, message)
                .see(*at, end)
                .help("on every way, give it to a function that takes it, or take it apart");
            self.diags.push(d);
        }
    }
}
