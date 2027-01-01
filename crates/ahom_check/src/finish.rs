//! The last pass over a body, when every type is known.

use crate::body::{Body, KindOf, Later, VarKind};
use crate::capture::Uses;
use crate::exhaust::{Cx, P, lower};
use crate::tir::{self, Arm, Bind, Expr, ExprKind, FnKind, Lit, Pat, PatKind, Stmt, TextPart};
use crate::ty::{Cap, FN, FN_MUT, IntTy, Ty};
use ahom_syntax::ast::{BinOp, UnOp};
use ahom_syntax::{Diagnostic, Span};

impl Body<'_, '_> {
    pub fn finish(&mut self, params: &mut [Pat], body: &mut tir::Body) {
        self.settle_all();
        self.fin_params(params);
        self.value(&mut body.expr);
        self.check_kinds();
        crate::fail::expand(&mut body.expr);
        body.locals = self.locals.len();
    }

    pub fn fin_params(&mut self, params: &mut [Pat]) {
        for p in params.iter_mut() {
            self.fin_pat(p);
            self.irrefutable(p, "a parameter");
        }
    }

    /// Decides every type that is still open, and checks what waited for that.
    pub fn settle_all(&mut self) {
        self.progress();
        self.default_numbers();
        self.progress();
        self.default_numbers();
        // What is left depends on types that nothing else says anything about.
        // Report each unknown type once, and only if nothing else went wrong in this body.
        let errors = self.ck.diags.iter().any(|d| d.is_error());
        let mut reported: Vec<Span> = Vec::new();
        for v in 0..self.vars.len() {
            if self.vars[v].value.is_none() {
                let span = self.vars[v].span;
                if !errors && !reported.contains(&span) {
                    let d = Diagnostic::error("E0202", span, "this type cannot be worked out")
                        .help("write it down, as in `let x: Vec<u8> = ..`");
                    self.ck.diags.push(d);
                    reported.push(span);
                }
                self.vars[v].value = Some(Ty::Error);
            }
        }
        for l in std::mem::take(&mut self.later) {
            self.settle(l);
        }
        self.sync_closures();
    }

    pub fn check_kinds(&mut self) {
        for (id, wanted, span) in std::mem::take(&mut self.kinds) {
            let c = &self.ck.closures[id];
            let message = match (wanted, c.kind) {
                (KindOf::Pointer, _) if c.changes || !c.keeps.is_empty() || c.looks => {
                    "this closure uses variables from outside, so it is not a plain function"
                }
                (KindOf::Trait(k), found) if found > k => match (found, k) {
                    (FnKind::Once, _) => {
                        "this closure can only be called once, because it moves something out"
                    }
                    _ => "this closure changes something, so it is `FnMut` and not `Fn`",
                },
                _ => continue,
            };
            self.error("E0205", span, message);
        }
    }

    /// How a call uses what it calls.
    fn call_kind(&self, ty: &Ty) -> FnKind {
        match ty {
            Ty::Closure(id, _) => self.ck.closures[*id].kind,
            Ty::Fn(..) => FnKind::Fn,
            _ => {
                let bounds = self.ck.own_bounds(ty);
                let all = self.ck.env.iter().chain(&bounds).filter(|p| p.ty == *ty);
                match all.map(|p| p.tr.id).filter(|i| *i >= FN).min() {
                    Some(FN) | None => FnKind::Fn,
                    Some(FN_MUT) => FnKind::Mut,
                    _ => FnKind::Once,
                }
            }
        }
    }

    fn default_numbers(&mut self) {
        for v in 0..self.vars.len() {
            if self.vars[v].value.is_none() {
                self.vars[v].value = match self.vars[v].kind {
                    VarKind::Int => Some(Ty::Int(IntTy::I32)),
                    VarKind::Float => Some(Ty::Float(64)),
                    VarKind::Any => None,
                };
            }
        }
    }

    fn settle(&mut self, l: Later) {
        match l {
            Later::Sized(ty, span) => {
                let ty = self.full(&ty);
                if let Ty::Param(i, name) = &ty
                    && self.generics.get(*i).is_some_and(|g| g.r#unsized)
                {
                    let message = format!("`{name}` may have no fixed size");
                    let help = format!("use a reference, `&{name}`, or leave out `?Sized`");
                    self.ck.diags.push(Diagnostic::error("E0201", span, message).help(help));
                }
                self.ck.sized(&ty, span);
            }
            Later::Has(ty, cap, span, why) => {
                let ty = self.full(&ty);
                if self.ck.has(&ty, cap, false) {
                    return;
                }
                let name = self.ck.show(&ty);
                let message = match (cap, why) {
                    (Cap::Display, _) => format!("`{name}` has no plain text form"),
                    (Cap::Copy, _) => {
                        format!("`{name}` cannot be repeated, since it is not `Copy`")
                    }
                    (Cap::Eq | Cap::Ord, op) if op != "method" => {
                        format!("`{op}` needs `{}`, which `{name}` does not have", cap.name())
                    }
                    _ => format!("`{name}` does not have `{}`", cap.name()),
                };
                let mut d = Diagnostic::error("E0205", span, message);
                if cap == Cap::Display && self.ck.has(&ty, Cap::Debug, false) {
                    d = d.help("write `{..:?}` for the form meant for debugging");
                } else if let Ty::Adt(..) = ty {
                    let cap = if cap == Cap::Display { Cap::Debug } else { cap };
                    d = d.help(format!("add `#[derive({})]` to it", cap.name()));
                }
                self.ck.diags.push(d);
            }
            Later::Num(ty, op, span) => {
                let ty = self.full(&ty);
                let bits = matches!(
                    op,
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr
                );
                let ok = match ty {
                    Ty::Int(_) | Ty::Error => true,
                    Ty::Float(_) => !bits,
                    Ty::Bool => matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor),
                    _ => false,
                };
                if !ok {
                    let message =
                        format!("`{}` does not work on `{}`", op.text(), self.ck.show(&ty));
                    let mut d = Diagnostic::error("E0205", span, message);
                    if matches!(&ty, Ty::String) || ty == Ty::str_ref() {
                        d = d.help("join text with an insertion, as in `\"{a}{b}\"`");
                    }
                    self.ck.diags.push(d);
                }
            }
            Later::Neg(ty, span) => {
                let ty = self.full(&ty);
                let ok = match ty {
                    Ty::Int(t) => t.signed(),
                    Ty::Float(_) | Ty::Error | Ty::Never => true,
                    _ => false,
                };
                if !ok {
                    let message = format!("`{}` has no negative values", self.ck.show(&ty));
                    self.error("E0205", span, message);
                }
            }
            Later::Not(ty, span) => {
                let ty = self.full(&ty);
                if !matches!(ty, Ty::Int(_) | Ty::Bool | Ty::Error | Ty::Never) {
                    let message = format!("`!` does not work on `{}`", self.ck.show(&ty));
                    self.error("E0205", span, message);
                }
            }
            Later::Int(ty, span) => {
                let ty = self.full(&ty);
                if !matches!(ty, Ty::Int(_) | Ty::Error | Ty::Never) {
                    let message = format!("expected an integer, found `{}`", self.ck.show(&ty));
                    self.error("E0201", span, message);
                }
            }
            Later::Cast(from, to, span) => {
                let (from, to) = (self.full(&from), self.full(&to));
                let ok = match (&from, &to) {
                    (Ty::Error | Ty::Never, _) | (_, Ty::Error) => true,
                    (Ty::Int(_) | Ty::Float(_), Ty::Int(_) | Ty::Float(_)) => true,
                    (Ty::Bool | Ty::Char, Ty::Int(_)) => true,
                    (Ty::Int(IntTy::U8), Ty::Char) => true,
                    (Ty::Ref(m, a), Ty::Ptr(n, b)) => a == b && (*m || !n),
                    (Ty::Ptr(..), Ty::Ptr(..) | Ty::Int(IntTy::Usize)) => true,
                    (Ty::Int(IntTy::Usize) | Ty::Fn(..), Ty::Ptr(..)) => true,
                    _ => false,
                };
                if !ok {
                    let message = format!(
                        "`{}` cannot be converted to `{}`",
                        self.ck.show(&from),
                        self.ck.show(&to)
                    );
                    self.error("E0201", span, message);
                }
            }
        }
    }

    /// Finishes an expression whose value is used.
    pub fn value(&mut self, e: &mut Expr) {
        self.place(e);
        if !e.kind.is_place() {
            return;
        }
        if matches!(e.ty, Ty::Str | Ty::Slice(_) | Ty::Dyn(..)) {
            let message = format!("`{}` has no fixed size", self.ck.show(&e.ty));
            let d = Diagnostic::error("E0201", e.span, message).help("borrow it with `&`");
            self.ck.diags.push(d);
            return;
        }
        e.moves = !self.pure && !self.ck.has(&e.ty, Cap::Copy, false);
        if e.moves {
            self.can_move(e, e.span);
        }
    }

    /// Whether a value has to stay in one piece, because its destructor needs all of it.
    fn whole(&self, ty: &Ty) -> bool {
        matches!(ty, Ty::Adt(id, _) if self.ck.has_destructor(*id))
    }

    /// The first name that would move a part out of such a value.
    fn torn(&self, p: &Pat) -> Option<(Span, Ty)> {
        if self.whole(&p.ty)
            && let PatKind::Variant(_, _, ps) = &p.kind
        {
            let found = ps.iter().find_map(|p| moving(p, false)).filter(|m| !m.2);
            return found.map(|m| (m.0, m.1));
        }
        match &p.kind {
            PatKind::Bind(_, _, Some(p)) => self.torn(p),
            PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => {
                ps.iter().find_map(|p| self.torn(p))
            }
            PatKind::Slice(a, b) => {
                a.iter().chain(b.iter().flat_map(|(_, b)| b)).find_map(|p| self.torn(p))
            }
            _ => None,
        }
    }

    /// Reports moving out of something that is only borrowed or indexed.
    fn can_move(&mut self, e: &Expr, span: Span) {
        let mut at = e;
        loop {
            let from = match &at.kind {
                ExprKind::Field(inner, _) if self.whole(&inner.ty) => {
                    "in a value with a destructor"
                }
                ExprKind::Field(inner, _) => {
                    at = inner;
                    continue;
                }
                ExprKind::Deref(inner) if matches!(inner.ty, Ty::Box(_)) => {
                    at = inner;
                    continue;
                }
                ExprKind::Deref(inner) if matches!(inner.ty, Ty::Ptr(..)) => "behind a pointer",
                ExprKind::Deref(inner) if matches!(inner.kind, ExprKind::Static(_)) => {
                    "in a `static`"
                }
                ExprKind::Deref(_) => "behind a reference",
                ExprKind::Index(..) | ExprKind::Slice(..) => "inside a list",
                _ => return,
            };
            let ty = self.ck.show(&e.ty);
            let mut d = Diagnostic::error(
                "E0402",
                span,
                format!("this would move a `{ty}` that is {from}"),
            );
            d = if self.ck.has(&e.ty, Cap::Clone, false) {
                d.help("borrow it with `&`, or copy it with `.clone()`")
            } else {
                d.help("borrow it with `&`")
            };
            self.ck.diags.push(d);
            return;
        }
    }

    /// Finishes an expression that may be used as a place.
    pub fn place(&mut self, e: &mut Expr) {
        e.ty = self.full(&e.ty);
        self.ck.note_type(e.span, &e.ty);
        let span = e.span;
        match &mut e.kind {
            ExprKind::Int(v) => {
                if let Ty::Int(t) = e.ty
                    && *v as u128 > t.max()
                {
                    self.too_big(*v as u128, false, t, span);
                }
            }
            ExprKind::Unary(op, inner) => {
                if let (UnOp::Neg, ExprKind::Int(v)) = (*op, &inner.kind) {
                    let v = *v as u128;
                    inner.ty = self.full(&inner.ty);
                    if let Ty::Int(t) = e.ty
                        && t.signed()
                    {
                        if v > t.max() + 1 {
                            self.too_big(v, true, t, span);
                        }
                        e.kind = ExprKind::Int((v as i128).wrapping_neg());
                    }
                    return;
                }
                self.value(inner);
            }
            ExprKind::Text(parts) => {
                for p in parts {
                    if let TextPart::Value { expr, .. } = p {
                        self.value(expr);
                    }
                }
            }
            ExprKind::Tuple(es) | ExprKind::Array(es) | ExprKind::Builtin(_, es) => {
                es.iter_mut().for_each(|e| self.value(e))
            }
            ExprKind::Call(_, targs, es) => {
                targs.iter_mut().for_each(|t| *t = self.full(t));
                es.iter_mut().for_each(|e| self.value(e));
            }
            ExprKind::Param(_) => {}
            ExprKind::Const(_, targs) => targs.iter_mut().for_each(|t| *t = self.full(t)),
            ExprKind::Adt { fields, base, .. } => {
                fields.iter_mut().for_each(|(_, e)| self.value(e));
                if let Some(b) = base {
                    self.place(&mut b.expr);
                    for (i, ty, moves) in &mut b.fields {
                        *ty = self.full(ty);
                        *moves = !self.pure && !self.ck.has(ty, Cap::Copy, false);
                        if *moves && b.expr.kind.is_place() {
                            let kind = ExprKind::Field(b.expr.clone(), *i);
                            let f = Expr { kind, ty: ty.clone(), span: b.expr.span, moves: true };
                            self.can_move(&f, b.expr.span);
                        }
                    }
                }
            }
            ExprKind::Binary(_, a, b) => {
                self.value(a);
                self.value(b);
            }
            ExprKind::Assign(_, a, b) => {
                self.value(b);
                self.place(a);
            }
            ExprKind::Range { lo, hi, .. } => {
                lo.iter_mut().chain(hi).for_each(|e| self.value(e));
            }
            ExprKind::Repeat(e)
            | ExprKind::Cast(e)
            | ExprKind::Unsize(e)
            | ExprKind::ToDyn(e, _) => self.value(e),
            ExprKind::FnValue(_, targs) => targs.iter_mut().for_each(|t| *t = self.full(t)),
            ExprKind::CallDyn(_, es) => es.iter_mut().for_each(|e| self.value(e)),
            ExprKind::CallValue(f, es) => {
                es.iter_mut().for_each(|e| self.value(e));
                self.place(f);
                let kind = self.call_kind(&f.ty);
                // `Box<dyn FnOnce()>` is used up as a whole.
                if let (FnKind::Once, Ty::Dyn(..), ExprKind::Deref(inner)) =
                    (kind, &f.ty, &mut f.kind)
                {
                    **f = (**inner).clone();
                }
                if kind == FnKind::Once || matches!(f.ty, Ty::Fn(..)) {
                    self.value(f);
                    return;
                }
                if kind == FnKind::Mut && f.kind.is_place() {
                    self.need_mut(f);
                }
                let m = kind == FnKind::Mut;
                let (ty, span) = (Ty::Ref(m, Box::new(f.ty.clone())), f.span);
                let inner = std::mem::replace(&mut f.kind, ExprKind::Error);
                let place = Expr { kind: inner, ty: f.ty.clone(), span, moves: f.moves };
                **f = Expr { kind: ExprKind::Ref(m, Box::new(place)), ty, span, moves: false };
            }
            ExprKind::Closure { id, captures, code } => {
                let code = code.as_mut().unwrap();
                for p in &mut code.params {
                    self.fin_pat(p);
                    self.irrefutable(p, "a parameter");
                }
                self.value(&mut code.body);
                let mut olds: Vec<_> = self.olds.iter().map(|o| o.id).collect();
                olds.extend(&self.host_locals);
                let mut uses = Uses::new(code.locals.clone(), &olds);
                uses.walk(&mut code.body);
                for (local, (used, at)) in uses.found {
                    let ty = self.full(&self.locals[local].ty.clone());
                    let copy = self.pure || self.ck.has(&ty, Cap::Copy, false);
                    code.kind = code.kind.max(used);
                    let how = match used {
                        // It keeps the service that was there when it was made.
                        _ if self.locals[local].service => Bind::Copy,
                        _ if code.takes && copy => Bind::Copy,
                        _ if code.takes => Bind::Move,
                        FnKind::Fn => Bind::Ref(false),
                        FnKind::Mut => Bind::Ref(true),
                        FnKind::Once => Bind::Move,
                    };
                    captures.push(tir::Capture { local, how, ty, span: at });
                }
                let c = &mut self.ck.closures[*id];
                c.kind = code.kind;
                c.changes = code.kind != FnKind::Fn;
                c.looks = captures.iter().any(|c| matches!(c.how, Bind::Ref(_)));
                let keeps = captures.iter().filter(|c| !matches!(c.how, Bind::Ref(_)));
                c.captures = captures.iter().map(|c| (c.how, c.ty.clone())).collect();
                c.keeps = keeps.map(|c| c.ty.clone()).collect();
            }
            ExprKind::Field(inner, _) | ExprKind::Ref(_, inner) => self.place(inner),
            ExprKind::Deref(inner) => self.place(inner),
            ExprKind::Index(a, i) | ExprKind::Slice(a, i) => {
                self.place(a);
                self.value(i);
            }
            ExprKind::Block(stmts, tail) => {
                for s in stmts {
                    match s {
                        Stmt::Declare { local, .. } => {
                            let ty = self.locals[*local].ty.clone();
                            self.full(&ty);
                        }
                        Stmt::RunDefers(_) => {}
                        Stmt::Expr(e) | Stmt::Defer(_, e) => {
                            // `x;` only names a place, and moves nothing.
                            if e.kind.is_place() { self.place(e) } else { self.value(e) }
                        }
                        Stmt::Let { pat, init, els } => {
                            self.place(init);
                            self.fin_pat(pat);
                            self.moved_by(pat, init);
                            match els {
                                Some(e) => self.value(e),
                                None => self.irrefutable(pat, "`let`"),
                            }
                        }
                    }
                }
                if let Some(e) = tail {
                    self.value(e);
                }
            }
            ExprKind::Let(p, e) => {
                self.place(e);
                self.fin_pat(p);
                self.moved_by(p, e);
            }
            ExprKind::If(c, a, b) => {
                self.value(c);
                self.value(a);
                if let Some(b) = b {
                    self.value(b);
                }
            }
            ExprKind::Match(subject, arms) => {
                self.place(subject);
                for a in arms.iter_mut() {
                    self.fin_pat(&mut a.pat);
                    self.moved_by(&a.pat, subject);
                    if let Some(g) = &mut a.guard {
                        self.value(g);
                    }
                    self.value(&mut a.body);
                }
                self.exhaustive(&subject.ty, arms, subject.span);
            }
            ExprKind::LoopCheck(c) => {
                c.invariants.iter_mut().for_each(|c| self.fin_clause(c));
                c.decreases.iter_mut().for_each(|c| self.fin_measure(c));
            }
            ExprKind::Assert(c) => self.fin_clause(c),
            ExprKind::Loop(_, b) => self.value(b),
            ExprKind::While(_, c, b) => {
                self.value(c);
                self.value(b);
            }
            ExprKind::For { pat, iter, body, .. } => {
                self.value(iter);
                self.fin_pat(pat);
                self.irrefutable(pat, "`for`");
                self.value(body);
            }
            ExprKind::Break(_, v) | ExprKind::Return(v) => {
                if let Some(v) = v {
                    self.value(v);
                }
            }
            ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::Static(_)
            | ExprKind::Local(_)
            | ExprKind::LoopStart(_)
            | ExprKind::Continue(_)
            | ExprKind::Error => {}
        }
    }

    fn too_big(&mut self, v: u128, negative: bool, t: IntTy, span: Span) {
        let sign = if negative { "-" } else { "" };
        let message = format!("`{sign}{v}` does not fit in `{}`", t.name());
        let help = format!("it holds {} to {}", t.min(), t.max());
        self.ck.diags.push(Diagnostic::error("E0203", span, message).help(help));
    }

    fn fin_pat(&mut self, p: &mut Pat) {
        p.ty = self.full(&p.ty);
        self.ck.note_type(p.span, &p.ty);
        match &mut p.kind {
            PatKind::Bind(_, how, sub) => {
                if *how == Bind::Move && (self.pure || self.ck.has(&p.ty, Cap::Copy, false)) {
                    *how = Bind::Copy;
                }
                if let Some(s) = sub {
                    self.fin_pat(s);
                    if *how == Bind::Move && binds(s) {
                        self.error(
                            "E0402",
                            p.span,
                            "this would move the value and use a part of it",
                        );
                    }
                }
            }
            PatKind::Lit(l) => self.lit_fits(l, &p.ty, p.span),
            PatKind::Range(a, b, _) => {
                self.lit_fits(a, &p.ty, p.span);
                self.lit_fits(b, &p.ty, p.span);
            }
            PatKind::Deref(p) => self.fin_pat(p),
            PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => {
                ps.iter_mut().for_each(|p| self.fin_pat(p))
            }
            PatKind::Slice(a, b) => {
                a.iter_mut().for_each(|p| self.fin_pat(p));
                if let Some((middle, back)) = b {
                    middle.iter_mut().for_each(|p| self.fin_pat(p));
                    back.iter_mut().for_each(|p| self.fin_pat(p));
                }
            }
            PatKind::Wild => {}
        }
    }

    fn lit_fits(&mut self, l: &Lit, ty: &Ty, span: Span) {
        if let (Lit::Int(v), Ty::Int(t)) = (l, ty) {
            let fits = match t {
                IntTy::U128 => true,
                _ => *v >= t.min() && (*v < 0 || *v as u128 <= t.max()),
            };
            if !fits {
                let message = format!("`{v}` does not fit in `{}`", t.name());
                self.error("E0203", span, message);
            }
        }
    }

    /// Reports names that would move parts out of a borrowed subject.
    fn moved_by(&mut self, p: &Pat, subject: &Expr) {
        self.guard_pat(p);
        if self.pure {
            return;
        }
        if let Some((span, ty)) = self.torn(p) {
            let ty = self.ck.show(&ty);
            let message = format!("this would move a `{ty}` that is in a value with a destructor");
            let d = Diagnostic::error("E0402", span, message)
                .help("match on a reference to the value, with `&`");
            self.ck.diags.push(d);
        } else if let Some((span, ty, borrowed)) = moving(p, false) {
            if borrowed {
                let message =
                    format!("this would move a `{}` that is behind a reference", self.ck.show(&ty));
                let d = Diagnostic::error("E0402", span, message)
                    .help("leave out the `&` in the pattern to bind a reference instead");
                self.ck.diags.push(d);
            } else if subject.kind.is_place() {
                let e = Expr { ty, ..subject.clone() };
                self.can_move(&e, span);
            }
        }
    }

    fn irrefutable(&mut self, p: &Pat, place: &str) {
        if has_error(&p.ty) || self.has_errors() {
            return;
        }
        let row = vec![lower(p)];
        if let P::Wild = row[0] {
            return;
        }
        let adts = self.ck.take_shapes();
        let cx = Cx { adts: &adts };
        let missed = cx.useful(&[row], &[P::Wild], std::slice::from_ref(&p.ty));
        self.ck.shapes = Some(adts);
        if let Some(w) = missed {
            let message =
                format!("{place} needs a pattern that always matches, but `{}` does not", w[0]);
            let mut d = Diagnostic::error("E0302", p.span, message);
            if place == "`let`" {
                d = d.help("add `else { .. }` for the other values, or use `match`");
            }
            self.ck.diags.push(d);
        }
    }

    fn has_errors(&self) -> bool {
        self.ck.diags.iter().any(|d| d.is_error() && !["E0301", "E0302"].contains(&d.code))
    }

    fn exhaustive(&mut self, ty: &Ty, arms: &[Arm], span: Span) {
        if has_error(ty) || self.has_errors() {
            return;
        }
        let adts = self.ck.take_shapes();
        let cx = Cx { adts: &adts };
        let tys = std::slice::from_ref(ty);
        let mut rows: Vec<Vec<P>> = Vec::new();
        for a in arms {
            let row = vec![lower(&a.pat)];
            if cx.useful(&rows, &row, tys).is_none() {
                let d = Diagnostic::warning("W0303", a.pat.span, "this arm can never run")
                    .help("the arms above it cover every value that it matches");
                self.ck.diags.push(d);
            }
            if a.guard.is_none() {
                rows.push(row);
            }
        }
        let missed = cx.useful(&rows, &[P::Wild], tys);
        self.ck.shapes = Some(adts);
        if let Some(w) = missed {
            let what = match ty {
                Ty::Adt(crate::builtins::TRIED, _) => "`catch`",
                _ => "`match`",
            };
            let message = format!("this {what} does not cover `{}`", w[0]);
            let d = Diagnostic::error("E0301", span, message)
                .help(format!("add an arm for `{}`, or `_` for all other values", w[0]));
            self.ck.diags.push(d);
        }
    }
}

fn has_error(ty: &Ty) -> bool {
    let mut found = false;
    ty.map(&mut |t| {
        found |= *t == Ty::Error;
        None
    });
    found
}

fn binds(p: &Pat) -> bool {
    match &p.kind {
        PatKind::Bind(..) => true,
        PatKind::Deref(p) => binds(p),
        PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => ps.iter().any(binds),
        PatKind::Slice(a, b) => {
            a.iter().any(binds)
                || b.as_ref().is_some_and(|(m, b)| m.is_some() || b.iter().any(binds))
        }
        _ => false,
    }
}

/// The first name that moves its value, and whether it stands behind a reference.
fn moving(p: &Pat, borrowed: bool) -> Option<(Span, Ty, bool)> {
    match &p.kind {
        PatKind::Bind(_, Bind::Move, _) => Some((p.span, p.ty.clone(), borrowed)),
        PatKind::Bind(_, _, Some(p)) => moving(p, borrowed),
        PatKind::Deref(p) => moving(p, true),
        PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => {
            ps.iter().find_map(|p| moving(p, borrowed))
        }
        PatKind::Slice(a, b) => {
            a.iter().chain(b.iter().flat_map(|(_, back)| back)).find_map(|p| moving(p, borrowed))
        }
        _ => None,
    }
}
