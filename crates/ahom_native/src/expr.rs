//! Expressions and statements.

use crate::data::{dyn_call, fail, param_types};
use crate::frame::{At, End, Gen, Known, Loop, Place, Want};
use crate::layout::{is_unsized, reg};
use ahom_check::tir::{BinOp, Bind, Expr, ExprKind, Stmt, TextPart, UnOp};
use ahom_check::ty::{IntTy, Ty};
use ahom_syntax::Span;
use cranelift_codegen::ir::{
    Block, InstBuilder, Type, Value,
    condcodes::{FloatCC, IntCC},
    types,
};

pub type Res<T = ()> = Result<T, String>;

impl Gen<'_, '_, '_> {
    /// Computes a value. It is given back if it is wanted in a register.
    pub fn expr(&mut self, e: &Expr, want: Want) -> Res<Option<Value>> {
        if matches!(e.kind, ExprKind::Block(..)) {
            return self.expr_here(e, want);
        }
        let before = self.from_source(e.span);
        let v = self.expr_here(e, want);
        self.b.set_srcloc(before);
        v
    }

    fn expr_here(&mut self, e: &Expr, want: Want) -> Res<Option<Value>> {
        let span = e.span;
        if let (Ty::Closure(id, _), Want::Reg(_)) = (&e.ty, want) {
            // Used as a plain function, which is only allowed if it captures nothing.
            self.discard(e)?;
            let f = self.cx.bare(*id)?;
            let f = self.func(f);
            return Ok(Some(self.b.ins().func_addr(types::I64, f)));
        }
        match &e.kind {
            ExprKind::Block(stmts, tail) => {
                self.push();
                for s in stmts {
                    self.stmt(s)?;
                }
                let v = match tail {
                    Some(t) => self.expr(t, want)?,
                    None => self.unit(want),
                };
                self.pop();
                return Ok(v);
            }
            ExprKind::If(c, a, b) => {
                let (yes, no) = (self.b.create_block(), self.b.create_block());
                let done = self.merge(want);
                self.cond(c, yes, no)?;
                self.b.switch_to_block(yes);
                let v = match b {
                    Some(_) => self.expr(a, want)?,
                    None => {
                        self.discard(a)?;
                        self.unit(want)
                    }
                };
                self.jump(done, v);
                self.b.switch_to_block(no);
                let v = match b {
                    Some(b) => self.expr(b, want)?,
                    None => self.unit(want),
                };
                self.jump(done, v);
                return Ok(self.at_merge(done));
            }
            ExprKind::Match(subject, arms) => {
                let p = self.place(subject)?;
                let done = self.merge(want);
                for a in arms {
                    let next = self.b.create_block();
                    self.test(&a.pat, p, next);
                    if let Some(g) = &a.guard {
                        // Nothing is moved until the guard agrees.
                        self.bind(&a.pat, p, false);
                        let (yes, no) = (self.b.create_block(), self.b.create_block());
                        self.cond(g, yes, no)?;
                        self.b.switch_to_block(no);
                        let mut owners = Vec::new();
                        self.owners(&a.pat, &mut owners);
                        for (at, ty) in owners {
                            self.zero(at, self.size(&ty));
                        }
                        self.b.ins().jump(next, &[]);
                        self.b.switch_to_block(yes);
                    }
                    self.bind(&a.pat, p, true);
                    let v = self.expr(&a.body, want)?;
                    self.jump(done, v);
                    self.b.switch_to_block(next);
                }
                self.panic("no arm matches", span);
                self.unreachable();
                return Ok(self.at_merge(done));
            }
            ExprKind::Loop(id, body) => {
                let (head, exit) = (self.b.create_block(), self.merge(want));
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(head);
                let depth = self.depth();
                self.push();
                self.loops.push(Loop { id: *id, want, exit, next: head, depth });
                self.discard(body)?;
                self.loops.pop();
                self.pop();
                self.b.ins().jump(head, &[]);
                return Ok(self.at_merge(exit));
            }
            ExprKind::While(id, c, body) => {
                let (head, exit) = (self.b.create_block(), self.b.create_block());
                let (yes, no) = (self.b.create_block(), self.b.create_block());
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(head);
                let depth = self.depth();
                self.push();
                self.cond(c, yes, no)?;
                self.b.switch_to_block(no);
                self.leave(depth);
                self.b.ins().jump(exit, &[]);
                self.b.switch_to_block(yes);
                let none = Want::Mem(At::Mem(Value::from_u32(0), 0));
                self.loops.push(Loop { id: *id, want: none, exit, next: head, depth });
                self.discard(body)?;
                self.loops.pop();
                self.pop();
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(exit);
                return Ok(self.unit(want));
            }
            ExprKind::For { id, pat, iter, body } => {
                self.for_loop(*id, pat, iter, body)?;
                return Ok(self.unit(want));
            }
            ExprKind::Break(id, v) => {
                let l = self.loops.iter().rfind(|l| l.id == *id).expect("inside of the loop");
                let (to, exit, depth) = (l.want, l.exit, l.depth);
                let v = match v {
                    Some(v) => self.expr(v, to)?,
                    None => self.unit(to),
                };
                self.leave(depth);
                self.jump(exit, v);
                return Ok(self.dead(want));
            }
            ExprKind::Continue(id) => {
                let l = self.loops.iter().rfind(|l| l.id == *id).expect("inside of the loop");
                let (next, depth) = (l.next, l.depth);
                self.leave(depth);
                self.b.ins().jump(next, &[]);
                return Ok(self.dead(want));
            }
            ExprKind::Return(v) => {
                let v = match v {
                    Some(v) => self.expr(v, self.ret)?,
                    None => self.unit(self.ret),
                };
                let exit = self.exit;
                self.jump(exit, v);
                return Ok(self.dead(want));
            }
            ExprKind::Call(id, _, es) => {
                let f = &self.cx.p.fns[*id];
                let args = self.args(es, &param_types(f), false)?;
                let deep = match self.frame {
                    crate::scan::FrameId::Fn(i) => {
                        self.cx.circular[*id] && self.cx.groups[i] == self.cx.groups[*id]
                    }
                    // Contracts and closures are not counted as callers.
                    _ => true,
                };
                self.site(span, deep);
                return Ok(self.call(self.cx.fns[*id], &args, &f.body.ty, want));
            }
            ExprKind::CallValue(callee, es) => {
                let (params, ret) = self.callable(&callee.ty)?;
                let args = self.args(es, &params, self.cx.jumps(callee))?;
                let (at, ty) = self.operand(callee)?;
                self.site(span, true);
                return self.call_on(at.into(), &ty, &args, &params, &ret, want);
            }
            ExprKind::CallDyn(slot, es) => {
                let tys: Vec<Ty> = es.iter().map(|e| e.ty.clone()).collect();
                let mut args = self.args(es, &tys, false)?;
                let fat = At::Mem(args[0], 0);
                args[0] = self.load(fat, types::I64);
                let table = self.load(fat.add(8), types::I64);
                let code = self.load(At::Mem(table, 16 + 8 * *slot as i32), types::I64);
                let sig = self.cx.sig(true, &tys[1..], &e.ty);
                let sig = self.b.import_signature(sig);
                self.site(span, true);
                return Ok(self.call_address(code, sig, &args, &e.ty, want));
            }
            ExprKind::Const(id, _) => {
                let ty = &self.cx.p.consts[*id].ty;
                return Ok(self.call(self.cx.consts[*id], &[], ty, want));
            }
            ExprKind::Static(id) => {
                let f = self.cx.getter(*id)?;
                let f = self.func(f);
                let i = self.b.ins().call(f, &[]);
                let v = self.b.inst_results(i)[0];
                return Ok(self.give(v, want));
            }
            ExprKind::Builtin(b, es) => return self.builtin(*b, es, e, want),
            ExprKind::Cast(inner) => return self.cast(inner, &e.ty, span, want),
            ExprKind::LoopStart(last) => {
                let at = match self.slots.get(last) {
                    Some(at) => *at,
                    None => {
                        let at = self.raw_slot(8, 8);
                        self.register(at, &Ty::unit(), End::Measure);
                        self.slots.insert(*last, at);
                        at
                    }
                };
                let a = self.addr(at);
                self.rt("loop_start", &[a]);
                return Ok(self.unit(want));
            }
            ExprKind::LoopCheck(c) => {
                self.loop_check(c)?;
                return Ok(self.unit(want));
            }
            ExprKind::Assert(c) => {
                self.assert(c, span)?;
                return Ok(self.unit(want));
            }
            ExprKind::Error => return Err(fail("a part of it was never checked")),
            ExprKind::Let(..) | ExprKind::Binary(BinOp::And | BinOp::Or | BinOp::Implies, ..) => {
                let (yes, no) = (self.b.create_block(), self.b.create_block());
                let done = self.merge(Want::Reg(types::I8));
                self.cond(e, yes, no)?;
                for (b, v) in [(yes, 1), (no, 0)] {
                    self.b.switch_to_block(b);
                    let v = self.b.ins().iconst(types::I8, v);
                    self.jump(done, Some(v));
                }
                let v = self.at_merge(done).unwrap();
                return Ok(self.give(v, want));
            }
            k if k.is_place() => {
                let p = self.place(e)?;
                return Ok(self.read(p.at, &e.ty, e.moves, want));
            }
            _ => {}
        }
        if reg(&e.ty).is_some() {
            let v = self.simple(e)?;
            return Ok(self.give(v, want));
        }
        let at = match want {
            Want::Mem(at) => at,
            Want::Reg(_) => self.slot_of(&e.ty),
        };
        self.into(e, at)?;
        Ok(self.unit(want))
    }

    /// The value of code that has none.
    pub fn unit(&mut self, want: Want) -> Option<Value> {
        match want {
            Want::Reg(r) => Some(self.none(r)),
            Want::Mem(_) => None,
        }
    }

    pub fn give(&mut self, v: Value, want: Want) -> Option<Value> {
        match want {
            Want::Reg(_) => Some(v),
            Want::Mem(at) => {
                self.store(at, v);
                None
            }
        }
    }

    pub fn scalar(&mut self, e: &Expr, r: Type) -> Res<Value> {
        Ok(self.expr(e, Want::Reg(r))?.expect("asked for a register"))
    }

    /// The value in memory of its own, which ends with the scope.
    pub fn own(&mut self, e: &Expr) -> Res<At> {
        let at = self.slot_of(&e.ty);
        self.expr(e, Want::Mem(at))?;
        self.register(at, &e.ty, End::Drop);
        Ok(at)
    }

    /// Where a value is that is only looked at, and its type. Text and lists are looked at through
    /// a reference.
    pub fn operand(&mut self, e: &Expr) -> Res<(At, Ty)> {
        if let Some(r) = reg(&e.ty) {
            let v = self.scalar(e, r)?;
            return Ok((self.var(r, v), e.ty.clone()));
        }
        if e.kind.is_place() && !e.moves {
            let p = self.place(e)?;
            return Ok(self.whole(p, &e.ty));
        }
        Ok((self.own(e)?, e.ty.clone()))
    }

    /// Looks through references, as long as what is behind them has a known size.
    pub fn peel(&mut self, (mut at, mut ty): (At, Ty)) -> (At, Ty) {
        while let Ty::Ref(_, to) = &ty {
            if is_unsized(to) {
                break;
            }
            at = At::Mem(self.load(at, types::I64), 0);
            ty = (**to).clone();
        }
        (at, ty)
    }

    /// Computes something for what it does.
    pub fn discard(&mut self, e: &Expr) -> Res {
        if e.kind.is_place() && !e.moves {
            self.place(e)?;
        } else if let Some(r) = reg(&e.ty) {
            self.scalar(e, r)?;
        } else {
            let at = self.slot_of(&e.ty);
            self.expr(e, Want::Mem(at))?;
            self.drop_value(at, &e.ty);
        }
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> Res {
        let e = match s {
            Stmt::Expr(e) | Stmt::Let { init: e, .. } => e,
            _ => return self.stmt_here(s),
        };
        if matches!(e.kind, ExprKind::Block(..)) {
            return self.stmt_here(s);
        }
        let before = self.from_source(e.span);
        self.stmt_here(s)?;
        self.b.set_srcloc(before);
        Ok(())
    }

    fn stmt_here(&mut self, s: &Stmt) -> Res {
        match s {
            Stmt::Expr(e) => self.discard(e)?,
            Stmt::Defer(..) | Stmt::RunDefers(_) => unreachable!("gone after checking"),
            Stmt::Declare { local, .. } => {
                let ty = self.cx.infos[&self.frame].types.get(local).cloned();
                if let Some(ty) = ty {
                    self.declare(*local, &ty, true);
                }
            }
            Stmt::Let { pat, init, els } => {
                use ahom_check::tir::PatKind;
                if let PatKind::Bind(id, Bind::Copy | Bind::Move, None) = pat.kind
                    && !init.kind.is_place()
                {
                    self.named(id, pat.span);
                    let at = self.declare(id, &pat.ty, false);
                    let want = reg(&pat.ty).map_or(Want::Mem(at), Want::Reg);
                    if let Some(v) = self.expr(init, want)? {
                        self.store(at, v);
                    }
                    self.declare(id, &pat.ty, true);
                    return Ok(());
                }
                if matches!(pat.kind, PatKind::Wild) && !init.kind.is_place() {
                    return self.discard(init);
                }
                let p = self.place(init)?;
                if let Some(els) = els {
                    let (no, go) = (self.b.create_block(), self.b.create_block());
                    self.test(pat, p, no);
                    self.b.ins().jump(go, &[]);
                    self.b.switch_to_block(no);
                    self.discard(els)?;
                    self.unreachable();
                    self.b.switch_to_block(go);
                }
                self.bind(pat, p, true);
            }
        }
        Ok(())
    }

    /// Goes one of two ways.
    pub fn cond(&mut self, e: &Expr, yes: Block, no: Block) -> Res {
        match &e.kind {
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or | BinOp::Implies), a, b) => {
                let more = self.b.create_block();
                match op {
                    BinOp::And => self.cond(a, more, no)?,
                    BinOp::Or => self.cond(a, yes, more)?,
                    _ => self.cond(a, more, yes)?,
                }
                self.b.switch_to_block(more);
                self.cond(b, yes, no)
            }
            ExprKind::Unary(UnOp::Not, a) => self.cond(a, no, yes),
            ExprKind::Let(pat, on) => {
                let p = self.place(on)?;
                self.test(pat, p, no);
                self.bind(pat, p, true);
                self.b.ins().jump(yes, &[]);
                Ok(())
            }
            _ => {
                let v = self.scalar(e, types::I8)?;
                self.b.ins().brif(v, yes, &[], no, &[]);
                Ok(())
            }
        }
    }

    // Places

    /// The place that an expression names, or a new one that holds its value.
    pub fn place(&mut self, e: &Expr) -> Res<Place> {
        let span = e.span;
        Ok(match &e.kind {
            ExprKind::Local(id) => match self.slots.get(id) {
                Some(at) => (*at).into(),
                // Only in code that never runs.
                None => self.declare(*id, &e.ty, false).into(),
            },
            ExprKind::Field(inner, i) => {
                let p = self.place(inner)?;
                self.field(p, &inner.ty, 0, *i)
            }
            ExprKind::Deref(inner) => {
                let p = self.place(inner)?;
                self.target(p.at, &e.ty)
            }
            ExprKind::Index(base, i) => {
                let p = self.place(base)?;
                let i = self.scalar(i, types::I64)?;
                let (first, len, ty) = self.items(p, &base.ty);
                let bad = self.b.ins().icmp(IntCC::UnsignedGreaterThanOrEqual, i, len);
                self.guard(bad, |g| {
                    let loc = g.loc(span);
                    g.rt("bounds", &[i, len, loc]);
                });
                self.item(first, i, ty).into()
            }
            ExprKind::Slice(base, range) => {
                let p = self.place(base)?;
                let (r, r_ty) = self.operand(range)?;
                let is_text = matches!(base.ty, Ty::Str | Ty::String);
                let (first, len, size) = match &base.ty {
                    Ty::Str => (self.addr(p.at), p.meta.expect("text has a length"), 1),
                    Ty::String => {
                        (self.load(p.at, types::I64), self.load(p.at.add(16), types::I64), 1)
                    }
                    ty => {
                        let (first, len, t) = self.items(p, ty);
                        (first, len, self.size(t))
                    }
                };
                let out = self.raw_slot(16, 8);
                let (d, r, o, loc) =
                    (self.desc(&r_ty), self.addr(r), self.addr(out), self.loc(span));
                let text = self.b.ins().iconst(types::I8, is_text as i64);
                self.rt("part", &[d, r, first, text, len, o, loc]);
                let lo = self.load(out, types::I64);
                let n = self.load(out.add(8), types::I64);
                let o = self.b.ins().imul_imm(lo, size as i64);
                Place { at: At::Mem(self.b.ins().iadd(first, o), 0), meta: Some(n) }
            }
            _ => match reg(&e.ty) {
                Some(r) => {
                    let v = self.scalar(e, r)?;
                    self.var(r, v).into()
                }
                None => self.own(e)?.into(),
            },
        })
    }

    pub fn read(&mut self, at: At, ty: &Ty, moves: bool, want: Want) -> Option<Value> {
        if let Some(r) = reg(ty) {
            let v = self.load(at, r);
            return self.give(v, want);
        }
        let Want::Mem(to) = want else { return self.unit(want) };
        if moves {
            self.take(at, to, ty);
        } else if self.drops(ty) {
            // Contracts look at values by copying them.
            let (d, a, t) = (self.desc(ty), self.addr(at), self.addr(to));
            self.rt("dup", &[d, a, t]);
        } else {
            self.copy(at, to, self.size(ty));
        }
        None
    }

    // Calls

    /// Computes arguments. The function that is called owns them. With `more`, something after
    /// them may leave the code early.
    pub fn args(&mut self, es: &[Expr], tys: &[Ty], more: bool) -> Res<Vec<Value>> {
        fn simple(e: &Expr) -> bool {
            match &e.kind {
                ExprKind::Local(_) => true,
                ExprKind::Field(e, _) | ExprKind::Deref(e) => simple(e),
                _ => false,
            }
        }
        // `v.push(v.len())`: the first argument is only borrowed once the others are there.
        let late =
            es.len() > 1 && matches!(&es[0].kind, ExprKind::Ref(true, place) if simple(place));
        let order: Vec<usize> =
            if late { (1..es.len()).chain([0]).collect() } else { (0..es.len()).collect() };
        let mut out = vec![Value::from_u32(0); es.len()];
        let mut held = Vec::new();
        for (n, &i) in order.iter().enumerate() {
            let ty = &tys[i];
            if let Some(r) = reg(ty) {
                out[i] = self.scalar(&es[i], r)?;
                continue;
            }
            let at = self.slot_of(ty);
            self.expr(&es[i], Want::Mem(at))?;
            let leaves = more || order[n + 1..].iter().any(|j| self.cx.jumps(&es[*j]));
            if leaves && self.drops(ty) {
                self.register(at, ty, End::Drop);
                held.push((i, at));
            } else {
                out[i] = self.addr(at);
            }
        }
        for (i, at) in held {
            let to = self.slot_of(&tys[i]);
            self.take(at, to, &tys[i]);
            out[i] = self.addr(to);
        }
        Ok(out)
    }

    /// What a value takes and gives when it is called.
    pub fn callable(&self, ty: &Ty) -> Res<(Vec<Ty>, Ty)> {
        Ok(match ty {
            Ty::Ref(_, to) | Ty::Box(to) => self.callable(to)?,
            Ty::Closure(id, _) => {
                let c = &self.cx.p.closures[*id];
                (c.params.iter().map(|p| p.ty.clone()).collect(), c.ret.clone())
            }
            Ty::Fn(params, ret) => (params.clone(), (**ret).clone()),
            _ => dyn_call(ty).ok_or_else(|| fail(format!("a call of {ty:?}")))?,
        })
    }

    /// Calls a function or closure, or what a reference or box to one leads to.
    pub fn call_on(
        &mut self,
        mut p: Place,
        mut ty: &Ty,
        args: &[Value],
        params: &[Ty],
        ret: &Ty,
        want: Want,
    ) -> Res<Option<Value>> {
        loop {
            match ty {
                Ty::Ref(_, to) | Ty::Box(to) => {
                    p = self.target(p.at, to);
                    ty = to;
                }
                Ty::Closure(id, _) => {
                    let mut all = vec![self.addr(p.at)];
                    all.extend_from_slice(args);
                    return Ok(self.call(self.cx.closures[*id], &all, ret, want));
                }
                Ty::Dyn(..) => {
                    let mut all = vec![self.addr(p.at)];
                    all.extend_from_slice(args);
                    let table = p.meta.expect("comes with a table");
                    let code = self.load(At::Mem(table, 8), types::I64);
                    let sig = self.cx.sig(true, params, ret);
                    let sig = self.b.import_signature(sig);
                    return Ok(self.call_address(code, sig, &all, ret, want));
                }
                Ty::Fn(..) => {
                    let code = self.load(p.at, types::I64);
                    let sig = self.cx.sig(false, params, ret);
                    let sig = self.b.import_signature(sig);
                    return Ok(self.call_address(code, sig, args, ret, want));
                }
                _ => return Err(fail(format!("a call of {ty:?}"))),
            }
        }
    }

    // Values in memory

    /// Computes the parts of a value in place. If a later part may leave the code early, the ones
    /// before it wait in memory of their own, so that they are dropped then.
    pub fn build(&mut self, items: Vec<(At, Ty, &Expr)>, more: bool) -> Res {
        let last = items.iter().rposition(|i| self.cx.jumps(i.2));
        let mut held = Vec::new();
        for (i, (at, ty, e)) in items.into_iter().enumerate() {
            let leaves = more || last.is_some_and(|l| i < l);
            if let Some(r) = reg(&ty) {
                let v = self.scalar(e, r)?;
                self.store(at, v);
            } else if leaves && self.drops(&ty) {
                held.push((self.own(e)?, at, ty));
            } else {
                self.expr(e, Want::Mem(at))?;
            }
        }
        for (from, to, ty) in held {
            self.take(from, to, &ty);
        }
        Ok(())
    }

    fn into(&mut self, e: &Expr, at: At) -> Res {
        let span = e.span;
        match &e.kind {
            ExprKind::Int(v) => self.big(*v, at),
            ExprKind::Text(parts) => {
                let out = if self.cx.jumps(e) { self.temp(&Ty::String) } else { at };
                self.empty(out, 1);
                for p in parts {
                    match p {
                        TextPart::Text(s) => self.add_text(out, s),
                        TextPart::Value { expr, debug } => {
                            let v = self.operand(expr)?;
                            self.add_value(out, v, *debug, expr.span);
                        }
                    }
                }
                if out != at {
                    self.take(out, at, &Ty::String);
                }
            }
            ExprKind::Str(s) => self.str_at(s, at),
            ExprKind::Tuple(es) => {
                let l = self.cx.layouts.of(&e.ty);
                let items = es.iter().enumerate();
                let items = items.map(|(i, e)| (at.add(l.fields[0][i]), e.ty.clone(), e));
                self.build(items.collect(), false)?;
            }
            ExprKind::Array(es) => {
                let Ty::Array(t, _) = &e.ty else { unreachable!() };
                let size = self.size(t);
                let items = es.iter().enumerate();
                let items = items.map(|(i, e)| (at.add(i as u64 * size), (**t).clone(), e));
                self.build(items.collect(), false)?;
            }
            ExprKind::Repeat(v) => {
                let n = e.ty.len().unwrap();
                let ty = &v.ty;
                let from = match reg(ty) {
                    Some(r) => {
                        let v = self.scalar(v, r)?;
                        self.var(r, v)
                    }
                    None => self.own(v)?,
                };
                let first = self.addr(at);
                let zero = self.int(0);
                let i = self.var(types::I64, zero);
                let (head, exit) = (self.b.create_block(), self.b.create_block());
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(head);
                let now = self.load(i, types::I64);
                let more = self.b.ins().icmp_imm(IntCC::UnsignedLessThan, now, n as i64);
                self.need(more, exit);
                let to = self.item(first, now, ty);
                self.read(from, ty, false, Want::Mem(to));
                let now = self.b.ins().iadd_imm(now, 1);
                self.store(i, now);
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(exit);
            }
            ExprKind::Adt { adt, variant, fields, base } => {
                let a = &self.cx.p.adts[*adt];
                let tys = &a.variants[*variant].fields;
                let l = self.cx.layouts.of(&e.ty);
                let to = |i: usize| at.add(l.fields[*variant][i]);
                let items = fields.iter().map(|(i, e)| (to(*i), tys[*i].1.clone(), e)).collect();
                self.build(items, base.as_ref().is_some_and(|b| self.cx.jumps(&b.expr)))?;
                if let Some(b) = base {
                    let p = self.place(&b.expr)?;
                    for (i, ty, moves) in &b.fields {
                        let from = self.field(p, &b.expr.ty, 0, *i);
                        let want = Want::Mem(to(*i));
                        self.read(from.at, ty, *moves, want);
                    }
                }
                if a.is_enum {
                    let tag = self.b.ins().iconst(types::I32, *variant as i64);
                    self.store(at, tag);
                }
                if let Some(alive) = l.alive {
                    let one = self.b.ins().iconst(types::I8, 1);
                    self.store(at.add(alive), one);
                }
                if let Some(f) = self.cx.invariants[*adt] {
                    let quiet = self.known(Known::Quiet);
                    let (go, done) = (self.b.create_block(), self.b.create_block());
                    self.b.ins().brif(quiet, done, &[], go, &[]);
                    self.b.switch_to_block(go);
                    let args = [self.addr(at), self.name(""), self.loc(span)];
                    let f = self.func(f);
                    self.b.ins().call(f, &args);
                    self.b.ins().jump(done, &[]);
                    self.b.switch_to_block(done);
                }
            }
            ExprKind::Range { lo, hi, inclusive } => {
                let Ty::Range(t) = &e.ty else { unreachable!() };
                let size = self.size(t);
                let mut items = Vec::new();
                for (i, end) in [lo, hi].into_iter().enumerate() {
                    if let Some(end) = end {
                        items.push((at.add(i as u64 * size), (**t).clone(), &**end));
                    } else {
                        self.zero(at.add(i as u64 * size), size);
                    }
                }
                self.build(items, false)?;
                for (i, v) in [lo.is_some(), hi.is_some(), *inclusive].into_iter().enumerate() {
                    let v = self.b.ins().iconst(types::I8, v as i64);
                    self.store(at.add(2 * size + i as u64), v);
                }
            }
            ExprKind::Closure { id, captures, .. } => {
                let l = self.cx.layouts.of(&Ty::Closure(*id, Vec::new()));
                for (i, c) in captures.iter().enumerate() {
                    let to = at.add(l.fields[0][i]);
                    let from = match self.slots.get(&c.local) {
                        Some(at) => *at,
                        None => self.declare(c.local, &c.ty, false),
                    };
                    match c.how {
                        Bind::Ref(_) => {
                            let a = self.addr(from);
                            self.store(to, a);
                        }
                        how => drop(self.read(from, &c.ty, how == Bind::Move, Want::Mem(to))),
                    }
                }
            }
            ExprKind::ToDyn(inner, table) => {
                let (Ty::Ref(_, from) | Ty::Box(from), Ty::Ref(_, to) | Ty::Box(to)) =
                    (&inner.ty, &e.ty)
                else {
                    return Err(fail("an odd `dyn`"));
                };
                self.expr(inner, Want::Mem(at))?;
                let table = self.cx.table(*table, from, to)?;
                let table = self.data(table);
                self.store(at.add(8), table);
            }
            ExprKind::Ref(_, inner) => {
                let p = self.place(inner)?;
                let a = self.addr(p.at);
                self.store(at, a);
                self.store(at.add(8), p.meta.expect("only these are not in a register"));
            }
            ExprKind::Unsize(inner) => {
                let (from, ty) = self.operand(inner)?;
                let Ty::Ref(_, to) = &ty else { return Err(fail("an odd conversion")) };
                if is_unsized(to) {
                    self.copy(from, at, 16);
                    return Ok(());
                }
                let p = self.target(from, to);
                let (first, len) = match &**to {
                    Ty::String => {
                        (self.load(p.at, types::I64), self.load(p.at.add(16), types::I64))
                    }
                    list => {
                        let (first, len, _) = self.items(p, list);
                        (first, len)
                    }
                };
                self.store(at, first);
                self.store(at.add(8), len);
            }
            ExprKind::Assign(op, place, value) => self.assign(*op, place, value, span)?,
            ExprKind::Unary(op, v) => {
                let from = self.own(v)?;
                self.big_unary(*op, from, at, &e.ty, span);
            }
            ExprKind::Binary(op, a, b) => {
                let x = self.own(a)?;
                let y = self.operand(b)?;
                self.big_op(*op, &e.ty, x, y, at, span);
            }
            other => return Err(fail(format!("{other:?}"))),
        }
        Ok(())
    }

    fn assign(&mut self, op: Option<BinOp>, place: &Expr, value: &Expr, span: Span) -> Res {
        let ty = &place.ty;
        let Some(r) = reg(ty) else {
            if let Some(op) = op {
                let v = self.operand(value)?;
                let p = self.place(place)?;
                let old = self.slot_of(ty);
                self.copy(p.at, old, self.size(ty));
                self.big_op(op, ty, old, v, p.at, span);
                return Ok(());
            }
            let v = self.slot_of(ty);
            self.expr(value, Want::Mem(v))?;
            if self.cx.jumps(place) {
                self.register(v, ty, End::Drop);
            }
            let p = self.place(place)?;
            self.drop_value(p.at, ty);
            self.take(v, p.at, ty);
            return Ok(());
        };
        let Some(op) = op else {
            let v = self.scalar(value, r)?;
            let p = self.place(place)?;
            self.store(p.at, v);
            return Ok(());
        };
        let v = self.operand(value)?;
        let p = self.place(place)?;
        let old = self.load(p.at, r);
        let v = self.arith(op, ty, old, v, span);
        self.store(p.at, v);
        Ok(())
    }

    // Values in registers

    pub fn float(&mut self, v: f64, ty: &Ty) -> Value {
        if *ty == Ty::Float(32) {
            self.b.ins().f32const(v as f32)
        } else {
            self.b.ins().f64const(v)
        }
    }

    fn simple(&mut self, e: &Expr) -> Res<Value> {
        let span = e.span;
        let r = reg(&e.ty).unwrap();
        Ok(match &e.kind {
            ExprKind::Int(v) => self.b.ins().iconst(r, *v as i64),
            ExprKind::Float(v) => self.float(*v, &e.ty),
            ExprKind::Bool(v) => self.b.ins().iconst(types::I8, *v as i64),
            ExprKind::Char(v) => self.b.ins().iconst(types::I32, *v as i64),
            ExprKind::FnValue(id, _) => {
                let f = self.func(self.cx.fns[*id]);
                self.b.ins().func_addr(types::I64, f)
            }
            ExprKind::Ref(_, inner) => {
                let p = self.place(inner)?;
                self.addr(p.at)
            }
            ExprKind::Unsize(inner) => self.scalar(inner, r)?,
            ExprKind::Unary(op, v) => {
                let v = self.scalar(v, r)?;
                match (op, &e.ty) {
                    (UnOp::Not, Ty::Bool) => self.b.ins().bxor_imm(v, 1),
                    (UnOp::Not, _) => self.b.ins().bnot(v),
                    (UnOp::Neg, Ty::Int(t)) => {
                        let zero = self.none(r);
                        let (v, bad) = self.int_op(BinOp::Sub, *t, zero, v);
                        self.panic_if(bad, &format!("`-` overflows `{}`", t.name()), span);
                        v
                    }
                    _ => self.b.ins().fneg(v),
                }
            }
            ExprKind::Binary(op, a, b) if op.is_comparison() => {
                let a = self.operand(a)?;
                let b = self.operand(b)?;
                self.glue_site(&a.1, span);
                self.compare_at(*op, a, b)
            }
            ExprKind::Binary(op, a, b) => {
                let a = self.scalar(a, r)?;
                let b = self.operand(b)?;
                self.arith(*op, &e.ty, a, b, span)
            }
            other => return Err(fail(format!("{other:?}"))),
        })
    }

    pub fn arith(&mut self, op: BinOp, ty: &Ty, a: Value, b: (At, Ty), span: Span) -> Value {
        if let (Ty::Int(t), BinOp::Shl | BinOp::Shr) = (ty, op) {
            let Ty::Int(bt) = b.1 else { unreachable!() };
            let (v, bad) = self.shift(op, *t, a, b.0, bt);
            self.panic_if(bad, &format!("`{}` overflows `{}`", op.text(), t.name()), span);
            return v;
        }
        let r = reg(ty).unwrap();
        let b = self.load(b.0, r);
        match ty {
            Ty::Int(t) => match op {
                BinOp::BitAnd => self.b.ins().band(a, b),
                BinOp::BitOr => self.b.ins().bor(a, b),
                BinOp::BitXor => self.b.ins().bxor(a, b),
                _ => {
                    if matches!(op, BinOp::Div | BinOp::Rem) {
                        let zero = self.b.ins().icmp_imm(IntCC::Equal, b, 0);
                        self.panic_if(zero, "division by zero", span);
                    }
                    let (v, bad) = self.int_op(op, *t, a, b);
                    self.panic_if(bad, &format!("`{}` overflows `{}`", op.text(), t.name()), span);
                    v
                }
            },
            Ty::Bool => match op {
                BinOp::BitAnd => self.b.ins().band(a, b),
                BinOp::BitOr => self.b.ins().bor(a, b),
                _ => self.b.ins().bxor(a, b),
            },
            _ => match op {
                BinOp::Add => self.b.ins().fadd(a, b),
                BinOp::Sub => self.b.ins().fsub(a, b),
                BinOp::Mul => self.b.ins().fmul(a, b),
                BinOp::Div => self.b.ins().fdiv(a, b),
                _ => {
                    let (x, y) = (self.wide_float(a), self.wide_float(b));
                    let v = self.rt("rem", &[x, y]);
                    self.narrow_float(v, r)
                }
            },
        }
    }

    pub fn wide_float(&mut self, v: Value) -> Value {
        if self.b.func.dfg.value_type(v) == types::F64 {
            return v;
        }
        self.b.ins().fpromote(types::F64, v)
    }

    pub fn narrow_float(&mut self, v: Value, r: Type) -> Value {
        if r == types::F64 { v } else { self.b.ins().fdemote(r, v) }
    }

    /// The result, and whether it is wrong because it does not exist or does not fit.
    pub fn int_op(&mut self, op: BinOp, t: IntTy, a: Value, b: Value) -> (Value, Value) {
        let i = self.b.ins();
        match (op, t.signed()) {
            (BinOp::Add, true) => i.sadd_overflow(a, b),
            (BinOp::Add, _) => i.uadd_overflow(a, b),
            (BinOp::Sub, true) => i.ssub_overflow(a, b),
            (BinOp::Sub, _) => i.usub_overflow(a, b),
            (BinOp::Mul, true) => i.smul_overflow(a, b),
            (BinOp::Mul, _) => i.umul_overflow(a, b),
            _ => {
                let mut bad = self.b.ins().icmp_imm(IntCC::Equal, b, 0);
                if t.signed() {
                    let low = self.b.ins().icmp_imm(IntCC::Equal, a, t.min() as i64);
                    let minus = self.b.ins().icmp_imm(IntCC::Equal, b, -1);
                    let both = self.b.ins().band(low, minus);
                    bad = self.b.ins().bor(bad, both);
                }
                let r = self.b.func.dfg.value_type(a);
                let one = self.b.ins().iconst(r, 1);
                let b = self.b.ins().select(bad, one, b);
                let v = match (op, t.signed()) {
                    (BinOp::Div, true) => self.b.ins().sdiv(a, b),
                    (BinOp::Div, _) => self.b.ins().udiv(a, b),
                    (_, true) => self.b.ins().srem(a, b),
                    _ => self.b.ins().urem(a, b),
                };
                (v, bad)
            }
        }
    }

    pub fn shift(&mut self, op: BinOp, t: IntTy, a: Value, b: At, bt: IntTy) -> (Value, Value) {
        let bits = t.bits() as i64;
        let (n, mut bad) = if bt.bits() == 128 {
            let (lo, hi) = (self.load(b, types::I64), self.load(b.add(8), types::I64));
            (lo, self.b.ins().icmp_imm(IntCC::NotEqual, hi, 0))
        } else {
            let v = self.load(b, Type::int(bt.bits() as u16).unwrap());
            (self.wide(v, bt), self.b.ins().iconst(types::I8, 0))
        };
        let far = self.b.ins().icmp_imm(IntCC::UnsignedGreaterThanOrEqual, n, bits);
        bad = self.b.ins().bor(bad, far);
        let right = |g: &mut Self, v| {
            if t.signed() { g.b.ins().sshr(v, n) } else { g.b.ins().ushr(v, n) }
        };
        if op == BinOp::Shr {
            return (right(self, a), bad);
        }
        let v = self.b.ins().ishl(a, n);
        // Bits that leave at the top count as overflow.
        let back = right(self, v);
        let lost = self.b.ins().icmp(IntCC::NotEqual, back, a);
        (v, self.b.ins().bor(bad, lost))
    }

    /// A small integer with 64 bits.
    pub fn wide(&mut self, v: Value, t: IntTy) -> Value {
        match (t.bits(), t.signed()) {
            (64, _) => v,
            (_, true) => self.b.ins().sextend(types::I64, v),
            _ => self.b.ins().uextend(types::I64, v),
        }
    }

    // Integers with 128 bits, which live in memory

    pub fn big(&mut self, v: i128, at: At) {
        for (i, half) in [v as i64, (v >> 64) as i64].into_iter().enumerate() {
            let v = self.int(half);
            self.store(at.add(8 * i as u64), v);
        }
    }

    fn big_unary(&mut self, op: UnOp, from: At, to: At, ty: &Ty, span: Span) {
        if op == UnOp::Not {
            for i in [0, 8] {
                let v = self.load(from.add(i), types::I64);
                let v = self.b.ins().bnot(v);
                self.store(to.add(i), v);
            }
            return;
        }
        let zero = self.slot_of(ty);
        self.big(0, zero);
        self.big_op(BinOp::Sub, ty, zero, (from, ty.clone()), to, span);
    }

    pub fn big_op(&mut self, op: BinOp, ty: &Ty, a: At, b: (At, Ty), to: At, span: Span) {
        let Ty::Int(t) = ty else { unreachable!() };
        if matches!(op, BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) {
            for i in [0, 8] {
                let (x, y) = (self.load(a.add(i), types::I64), self.load(b.0.add(i), types::I64));
                let v = match op {
                    BinOp::BitAnd => self.b.ins().band(x, y),
                    BinOp::BitOr => self.b.ins().bor(x, y),
                    _ => self.b.ins().bxor(x, y),
                };
                self.store(to.add(i), v);
            }
            return;
        }
        if matches!(op, BinOp::Div | BinOp::Rem) {
            let (lo, hi) = (self.load(b.0, types::I64), self.load(b.0.add(8), types::I64));
            let any = self.b.ins().bor(lo, hi);
            let zero = self.b.ins().icmp_imm(IntCC::Equal, any, 0);
            self.panic_if(zero, "division by zero", span);
        }
        let ok = self.big_try(op, ty, a, b, to);
        let bad = self.b.ins().icmp_imm(IntCC::Equal, ok, 0);
        self.panic_if(bad, &format!("`{}` overflows `{}`", op.text(), t.name()), span);
    }

    /// Lets the runtime compute. Gives 0 if there is no result.
    pub fn big_try(&mut self, op: BinOp, ty: &Ty, a: At, b: (At, Ty), to: At) -> Value {
        let n = match op {
            BinOp::Add => 0,
            BinOp::Sub => 1,
            BinOp::Mul => 2,
            BinOp::Div => 3,
            BinOp::Rem => 4,
            BinOp::Shl => 5,
            _ => 6,
        };
        let n = self.b.ins().iconst(types::I32, n);
        let args = [n, self.desc(ty), self.addr(a), self.desc(&b.1), self.addr(b.0), self.addr(to)];
        self.rt("int", &args)
    }

    fn cast(&mut self, inner: &Expr, to: &Ty, span: Span, want: Want) -> Res<Option<Value>> {
        let (at, from) = self.operand(inner)?;
        // Addresses stay what they are.
        if matches!(to, Ty::Ptr(..)) || matches!(from, Ty::Ptr(..)) {
            let v = self.load(at, types::I64);
            return Ok(self.give(v, want));
        }
        // Characters are numbers here.
        let source = match from {
            Ty::Char => Ty::Int(IntTy::U32),
            Ty::Bool => Ty::Int(IntTy::U8),
            _ => from.clone(),
        };
        let misfit = |g: &mut Self, bad: Value| {
            g.guard(bad, |g| {
                let name = match to {
                    Ty::Int(t) => t.name(),
                    _ => "char",
                };
                let (name, len) = g.text(name);
                let args = [g.desc(&from), g.addr(at), name, len, g.loc(span)];
                g.rt("misfit", &args);
            });
        };
        let v = match (&source, to) {
            (Ty::Int(a), Ty::Int(b)) if a.bits() < 128 && b.bits() < 128 => {
                let v = self.load(at, reg(&source).unwrap());
                let v = self.wide(v, *a);
                let r = reg(to).unwrap();
                let small = if b.bits() == 64 { v } else { self.b.ins().ireduce(r, v) };
                let back = self.wide(small, *b);
                let mut bad = self.b.ins().icmp(IntCC::NotEqual, v, back);
                if a.signed() != b.signed() {
                    let below = self.b.ins().icmp_imm(IntCC::SignedLessThan, v, 0);
                    bad = self.b.ins().bor(bad, below);
                }
                misfit(self, bad);
                small
            }
            (Ty::Int(a), Ty::Int(b)) => {
                let (lo, hi) = if a.bits() == 128 {
                    (self.load(at, types::I64), self.load(at.add(8), types::I64))
                } else {
                    let v = self.load(at, reg(&source).unwrap());
                    let lo = self.wide(v, *a);
                    let hi = if a.signed() { self.b.ins().sshr_imm(lo, 63) } else { self.int(0) };
                    (lo, hi)
                };
                if b.bits() == 128 {
                    if a.signed() != b.signed() {
                        let below = self.b.ins().icmp_imm(IntCC::SignedLessThan, hi, 0);
                        misfit(self, below);
                    }
                    let out = match want {
                        Want::Mem(at) => at,
                        Want::Reg(_) => self.slot_of(to),
                    };
                    self.store(out, lo);
                    self.store(out.add(8), hi);
                    return Ok(self.unit(want));
                }
                let r = reg(to).unwrap();
                let small = if b.bits() == 64 { lo } else { self.b.ins().ireduce(r, lo) };
                let back = self.wide(small, *b);
                let top = if b.signed() { self.b.ins().sshr_imm(back, 63) } else { self.int(0) };
                let x = self.b.ins().icmp(IntCC::NotEqual, back, lo);
                let y = self.b.ins().icmp(IntCC::NotEqual, top, hi);
                let bad = self.b.ins().bor(x, y);
                misfit(self, bad);
                small
            }
            (Ty::Int(_), Ty::Char) => {
                let v = self.load(at, types::I8);
                self.b.ins().uextend(types::I32, v)
            }
            (Ty::Int(a), Ty::Float(bits)) => {
                let r = reg(to).unwrap();
                if a.bits() == 128 {
                    let bits = self.b.ins().iconst(types::I32, *bits as i64);
                    let args = [self.desc(&source), self.addr(at), bits];
                    let v = self.rt("to_float", &args);
                    self.narrow_float(v, r)
                } else {
                    let v = self.load(at, reg(&source).unwrap());
                    let v = self.wide(v, *a);
                    if a.signed() {
                        self.b.ins().fcvt_from_sint(r, v)
                    } else {
                        self.b.ins().fcvt_from_uint(r, v)
                    }
                }
            }
            (Ty::Float(_), Ty::Float(_)) => {
                let v = self.load(at, reg(&source).unwrap());
                let v = self.wide_float(v);
                self.narrow_float(v, reg(to).unwrap())
            }
            (Ty::Float(_), Ty::Int(_)) => {
                let v = self.load(at, reg(&source).unwrap());
                let v = self.wide_float(v);
                let out = match want {
                    Want::Mem(at) if reg(to).is_none() => at,
                    _ => self.slot_of(to),
                };
                let args = [v, self.desc(to), self.addr(out)];
                let ok = self.rt("from_float", &args);
                let bad = self.b.ins().icmp_imm(IntCC::Equal, ok, 0);
                misfit(self, bad);
                match reg(to) {
                    Some(r) => self.load(out, r),
                    None => return Ok(self.unit(want)),
                }
            }
            _ => return Err(fail(format!("a cast from {from:?} to {to:?}"))),
        };
        Ok(self.give(v, want))
    }

    /// The bits of a number as another kind of number.
    pub fn bits(&mut self, at: At, from: &Ty, to: &Ty, want: Want) -> Res<Option<Value>> {
        // What is no whole number goes through memory.
        let (at, a) = match from {
            Ty::Int(t) => (at, *t),
            Ty::Bool => (at, IntTy::U8),
            _ => {
                let r = reg(from).unwrap();
                let v = self.load(at, r);
                let slot = self.slot_of(from);
                self.store(slot, v);
                (slot, if r == types::F64 { IntTy::U64 } else { IntTy::U32 })
            }
        };
        let b = match to {
            Ty::Int(t) => *t,
            Ty::Float(32) => IntTy::U32,
            _ => IntTy::U64,
        };
        let big = a.bits() == 128;
        let r = if big { types::I64 } else { reg(&Ty::Int(a)).unwrap() };
        let v = self.load(at, r);
        let lo = if big { v } else { self.wide(v, a) };
        if b.bits() == 128 {
            let hi = if big {
                self.load(at.add(8), types::I64)
            } else if a.signed() {
                self.b.ins().sshr_imm(lo, 63)
            } else {
                self.int(0)
            };
            let out = match want {
                Want::Mem(at) => at,
                Want::Reg(_) => self.slot_of(to),
            };
            self.store(out, lo);
            self.store(out.add(8), hi);
            return Ok(self.unit(want));
        }
        let small =
            if b.bits() == 64 { lo } else { self.b.ins().ireduce(reg(&Ty::Int(b)).unwrap(), lo) };
        let Ty::Float(_) = to else { return Ok(self.give(small, want)) };
        let slot = self.slot_of(to);
        self.store(slot, small);
        let v = self.load(slot, reg(to).unwrap());
        Ok(self.give(v, want))
    }

    // Comparing

    /// Compares two values, looking through references.
    pub fn compare_at(&mut self, op: BinOp, a: (At, Ty), b: (At, Ty)) -> Value {
        let (a, b) = (self.peel(a), self.peel(b));
        if let (Some(r), true) = (reg(&a.1), a.1 == b.1)
            && !matches!(a.1, Ty::Fn(..))
        {
            let (x, y) = (self.load(a.0, r), self.load(b.0, r));
            if let Ty::Float(_) = a.1 {
                let cc = match op {
                    BinOp::Eq => FloatCC::Equal,
                    BinOp::Ne => FloatCC::NotEqual,
                    BinOp::Lt => FloatCC::LessThan,
                    BinOp::Le => FloatCC::LessThanOrEqual,
                    BinOp::Gt => FloatCC::GreaterThan,
                    _ => FloatCC::GreaterThanOrEqual,
                };
                return self.b.ins().fcmp(cc, x, y);
            }
            let cc = match op {
                BinOp::Eq => IntCC::Equal,
                BinOp::Ne => IntCC::NotEqual,
                BinOp::Lt => IntCC::SignedLessThan,
                BinOp::Le => IntCC::SignedLessThanOrEqual,
                BinOp::Gt => IntCC::SignedGreaterThan,
                _ => IntCC::SignedGreaterThanOrEqual,
            };
            let signed = matches!(&a.1, Ty::Int(t) if t.signed());
            return self.b.ins().icmp(if signed { cc } else { cc.unsigned() }, x, y);
        }
        let eq = matches!(op, BinOp::Eq | BinOp::Ne);
        let o = self.order(&a, &b, eq);
        // 2 stands for no order.
        match op {
            BinOp::Eq => self.b.ins().icmp_imm(IntCC::Equal, o, 0),
            BinOp::Ne => self.b.ins().icmp_imm(IntCC::NotEqual, o, 0),
            BinOp::Lt => self.b.ins().icmp_imm(IntCC::Equal, o, -1),
            BinOp::Gt => self.b.ins().icmp_imm(IntCC::Equal, o, 1),
            BinOp::Le => self.b.ins().icmp_imm(IntCC::SignedLessThanOrEqual, o, 0),
            _ => self.b.ins().icmp_imm(IntCC::UnsignedLessThanOrEqual, o, 1),
        }
    }

    pub fn order(&mut self, a: &(At, Ty), b: &(At, Ty), eq: bool) -> Value {
        let eq = self.b.ins().iconst(types::I8, eq as i64);
        let args = [self.desc(&a.1), self.addr(a.0), self.desc(&b.1), self.addr(b.0), eq];
        self.rt("order", &args)
    }

    // Text

    pub fn empty(&mut self, at: At, align: u64) {
        for (i, v) in [align as i64, 0, 0].into_iter().enumerate() {
            let v = self.int(v);
            self.store(at.add(8 * i as u64), v);
        }
    }

    pub fn str_at(&mut self, s: &str, at: At) {
        let (p, n) = self.text(s);
        self.store(at, p);
        self.store(at.add(8), n);
    }

    pub fn add_text(&mut self, out: At, s: &str) {
        let (p, n) = self.text(s);
        let out = self.addr(out);
        self.rt("push_str", &[out, p, n]);
    }

    pub fn add_value(&mut self, out: At, v: (At, Ty), debug: bool, span: Span) {
        let v = self.peel(v);
        if !debug && (v.1 == Ty::String || v.1 == Ty::str_ref()) {
            let (p, n) = self.words(v);
            let out = self.addr(out);
            self.rt("push_str", &[out, p, n]);
            return;
        }
        self.glue_site(&v.1, span);
        let debug = self.b.ins().iconst(types::I8, debug as i64);
        let args = [self.desc(&v.1), self.addr(v.0), debug, self.addr(out)];
        self.rt("text", &args);
    }

    /// Where a text is, and its length.
    pub fn words(&mut self, v: (At, Ty)) -> (Value, Value) {
        let (at, ty) = self.peel(v);
        let len = if ty == Ty::String { 16 } else { 8 };
        (self.load(at, types::I64), self.load(at.add(len), types::I64))
    }
}
