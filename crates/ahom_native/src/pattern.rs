//! Patterns, and loops over what can be walked.

use crate::expr::Res;
use crate::frame::{At, End, Gen, Loop, Place, Want};
use crate::layout::{is_unsized, reg};
use ahom_check::tir::{BinOp, Bind, Expr, ExprKind, Lit, LoopId, Pat, PatKind};
use ahom_check::ty::Ty;
use cranelift_codegen::ir::{Block, InstBuilder, Value, condcodes::IntCC, types};

impl Gen<'_, '_, '_> {
    /// What a reference or box at this place leads to.
    pub fn target(&mut self, at: At, to: &Ty) -> Place {
        let p = self.load(at, types::I64);
        let meta = is_unsized(to).then(|| self.load(at.add(8), types::I64));
        Place { at: At::Mem(p, 0), meta }
    }

    pub fn field(&self, p: Place, ty: &Ty, variant: usize, i: usize) -> Place {
        p.at.add(self.cx.layouts.of(ty).fields[variant][i]).into()
    }

    /// The first item of a list, how many there are, and their type.
    pub fn items<'t>(&mut self, p: Place, ty: &'t Ty) -> (Value, Value, &'t Ty) {
        match ty {
            Ty::Array(t, n) => (self.addr(p.at), self.int(n.len().unwrap() as i64), t),
            Ty::Slice(t) => (self.addr(p.at), p.meta.expect("a slice has a length"), t),
            Ty::Vec(t) => (self.load(p.at, types::I64), self.load(p.at.add(16), types::I64), t),
            _ => unreachable!("not a list: {ty:?}"),
        }
    }

    pub fn item(&mut self, first: Value, i: Value, ty: &Ty) -> At {
        let size = self.size(ty) as i64;
        let o = self.b.ins().imul_imm(i, size);
        At::Mem(self.b.ins().iadd(first, o), 0)
    }

    fn literal(&mut self, l: &Lit, ty: &Ty) -> (At, Ty) {
        let v = match l {
            Lit::Int(v) => match reg(ty) {
                Some(r) => self.b.ins().iconst(r, *v as i64),
                None => {
                    let at = self.slot_of(ty);
                    self.big(*v, at);
                    return (at, ty.clone());
                }
            },
            Lit::Float(v) => self.float(*v, ty),
            Lit::Bool(v) => self.b.ins().iconst(types::I8, *v as i64),
            Lit::Char(v) => self.b.ins().iconst(types::I32, *v as i64),
            Lit::Str(s) => {
                let at = self.slot_of(&Ty::str_ref());
                self.str_at(s, at);
                return (at, Ty::str_ref());
            }
        };
        (self.var(reg(ty).unwrap(), v), ty.clone())
    }

    /// A place as something that the runtime can look at: itself, or a reference to it.
    pub fn whole(&mut self, p: Place, ty: &Ty) -> (At, Ty) {
        if !is_unsized(ty) {
            return (p.at, ty.clone());
        }
        let fat = Ty::Ref(false, Box::new(ty.clone()));
        let at = self.slot_of(&fat);
        let a = self.addr(p.at);
        self.store(at, a);
        self.store(at.add(8), p.meta.unwrap());
        (at, fat)
    }

    /// Goes to `no` if the value does not match.
    pub fn test(&mut self, pat: &Pat, p: Place, no: Block) {
        match &pat.kind {
            PatKind::Wild | PatKind::Bind(_, _, None) => {}
            PatKind::Bind(_, _, Some(sub)) => self.test(sub, p, no),
            PatKind::Lit(l) => self.test_lit(BinOp::Eq, p, l, &pat.ty, no),
            PatKind::Range(a, b, inclusive) => {
                self.test_lit(BinOp::Ge, p, a, &pat.ty, no);
                let last = if *inclusive { BinOp::Le } else { BinOp::Lt };
                self.test_lit(last, p, b, &pat.ty, no);
            }
            PatKind::Deref(sub) => {
                let t = self.target(p.at, &sub.ty);
                self.test(sub, t, no);
            }
            PatKind::Tuple(ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    let f = self.field(p, &pat.ty, 0, i);
                    self.test(sub, f, no);
                }
            }
            PatKind::Variant(adt, variant, ps) => {
                if self.cx.p.adts[*adt].is_enum {
                    let tag = self.load(p.at, types::I32);
                    let same = self.b.ins().icmp_imm(IntCC::Equal, tag, *variant as i64);
                    self.need(same, no);
                }
                for (i, sub) in ps.iter().enumerate() {
                    let f = self.field(p, &pat.ty, *variant, i);
                    self.test(sub, f, no);
                }
            }
            PatKind::Slice(front, back) => {
                let (first, len, ty) = self.items(p, &pat.ty);
                let after = back.as_ref().map_or(0, |b| b.1.len());
                let cc =
                    if back.is_some() { IntCC::UnsignedGreaterThanOrEqual } else { IntCC::Equal };
                let fits = self.b.ins().icmp_imm(cc, len, (front.len() + after) as i64);
                self.need(fits, no);
                for (sub, at) in self.parts(front, back, first, len, ty) {
                    self.test(sub, at.into(), no);
                }
            }
            PatKind::Or(ps) => {
                let yes = self.b.create_block();
                for sub in ps {
                    let next = self.b.create_block();
                    self.test(sub, p, next);
                    self.b.ins().jump(yes, &[]);
                    self.b.switch_to_block(next);
                }
                self.b.ins().jump(no, &[]);
                self.b.switch_to_block(yes);
            }
        }
    }

    /// Goes on only if a condition holds.
    pub fn need(&mut self, c: Value, no: Block) {
        let yes = self.b.create_block();
        self.b.ins().brif(c, yes, &[], no, &[]);
        self.b.switch_to_block(yes);
    }

    fn test_lit(&mut self, op: BinOp, p: Place, l: &Lit, ty: &Ty, no: Block) {
        let a = self.whole(p, ty);
        let b = self.literal(l, ty);
        let c = self.compare_at(op, a, b);
        self.need(c, no);
    }

    /// The patterns for single items of a list, each with the place of its item.
    #[allow(clippy::type_complexity)]
    fn parts<'e>(
        &mut self,
        front: &'e [Pat],
        back: &'e Option<(Option<Box<Pat>>, Vec<Pat>)>,
        first: Value,
        len: Value,
        ty: &Ty,
    ) -> Vec<(&'e Pat, At)> {
        let size = self.size(ty);
        let mut out: Vec<(&Pat, At)> = front
            .iter()
            .enumerate()
            .map(|(i, p)| (p, At::Mem(first, 0).add(i as u64 * size)))
            .collect();
        if let Some((_, b)) = back {
            for (i, p) in b.iter().enumerate() {
                let at = self.b.ins().iadd_imm(len, i as i64 - b.len() as i64);
                out.push((p, self.item(first, at, ty)));
            }
        }
        out
    }

    /// Gives values to the names of a pattern that matches. Without `take`, the names only look at
    /// values that stay where they are.
    pub fn bind(&mut self, pat: &Pat, p: Place, take: bool) {
        match &pat.kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => {}
            PatKind::Bind(id, how, sub) => {
                self.named(*id, pat.span);
                if let Some(sub) = sub {
                    self.bind(sub, p, take);
                }
                if let Bind::Ref(m) = how {
                    let ty = Ty::Ref(*m, Box::new(pat.ty.clone()));
                    let to = self.declare(*id, &ty, take);
                    let a = self.addr(p.at);
                    self.store(to, a);
                    if let Some(meta) = p.meta {
                        self.store(to.add(8), meta);
                    }
                    return;
                }
                let to = self.declare(*id, &pat.ty, take);
                if let Some(r) = reg(&pat.ty) {
                    let v = self.load(p.at, r);
                    self.store(to, v);
                } else if take && *how == Bind::Move {
                    self.take(p.at, to, &pat.ty);
                } else if take {
                    self.read(p.at, &pat.ty, false, Want::Mem(to));
                } else {
                    self.copy(p.at, to, self.size(&pat.ty));
                }
            }
            PatKind::Deref(sub) => {
                let t = self.target(p.at, &sub.ty);
                self.bind(sub, t, take);
            }
            PatKind::Tuple(ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    let f = self.field(p, &pat.ty, 0, i);
                    self.bind(sub, f, take);
                }
            }
            PatKind::Variant(_, variant, ps) => {
                for (i, sub) in ps.iter().enumerate() {
                    let f = self.field(p, &pat.ty, *variant, i);
                    self.bind(sub, f, take);
                }
            }
            PatKind::Slice(front, back) => {
                let (first, len, ty) = self.items(p, &pat.ty);
                for (sub, at) in self.parts(front, back, first, len, ty) {
                    self.bind(sub, at.into(), take);
                }
                if let Some((Some(middle), b)) = back {
                    let start = self.int(front.len() as i64);
                    let at = self.item(first, start, ty);
                    let n = self.b.ins().iadd_imm(len, -((front.len() + b.len()) as i64));
                    let meta = matches!(middle.ty, Ty::Slice(_)).then_some(n);
                    self.bind(middle, Place { at, meta }, take);
                }
            }
            PatKind::Or(ps) => {
                let done = self.b.create_block();
                for (i, sub) in ps.iter().enumerate() {
                    let next = self.b.create_block();
                    // One of them matches, so the last one needs no test.
                    if i + 1 < ps.len() {
                        self.test(sub, p, next);
                    }
                    self.bind(sub, p, take);
                    self.b.ins().jump(done, &[]);
                    self.b.switch_to_block(next);
                }
                self.unreachable();
                self.b.switch_to_block(done);
            }
        }
    }

    /// The names of a pattern that hold a value which would be dropped.
    pub fn owners(&self, pat: &Pat, out: &mut Vec<(At, Ty)>) {
        if let PatKind::Bind(id, Bind::Copy | Bind::Move, _) = pat.kind
            && self.drops(&pat.ty)
        {
            out.push((self.slots[&id], pat.ty.clone()));
        }
        pat.clone().children().into_iter().for_each(|p| self.owners(p, out));
    }

    pub fn for_loop(&mut self, id: LoopId, pat: &Pat, iter: &Expr, body: &Expr) -> Res {
        self.walk(iter, &mut |g, item, next, exit| {
            let depth = g.depth() - 1;
            g.bind(pat, item, true);
            g.loops.push(Loop {
                id,
                want: Want::Mem(At::Mem(Value::from_u32(0), 0)),
                exit,
                next,
                depth,
            });
            g.discard(body)?;
            g.loops.pop();
            Ok(())
        })
    }

    /// Hands out each item of a value. The place of the item is its own; `turn` also gets the
    /// blocks for the next item and for the end.
    pub fn walk(
        &mut self,
        src: &Expr,
        turn: &mut dyn FnMut(&mut Self, Place, Block, Block) -> Res,
    ) -> Res {
        let (head, next, exit) =
            (self.b.create_block(), self.b.create_block(), self.b.create_block());
        let span = src.span;
        match &src.ty {
            Ty::Range(t) if reg(t).is_some() => {
                let Ty::Int(int) = **t else { unreachable!() };
                let r = reg(t).unwrap();
                let (lo, hi, has_hi, inclusive) = self.range_parts(src, t)?;
                let at = self.var(r, lo);
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(head);
                let v = self.load(at, r);
                let (gt, eq) = if int.signed() {
                    (IntCC::SignedGreaterThan, IntCC::Equal)
                } else {
                    (IntCC::UnsignedGreaterThan, IntCC::Equal)
                };
                let past = self.b.ins().icmp(gt, v, hi);
                let last = self.b.ins().icmp(eq, v, hi);
                let open = self.b.ins().bxor_imm(inclusive, 1);
                let last = self.b.ins().band(last, open);
                let over = self.b.ins().bor(past, last);
                let over = self.b.ins().band(over, has_hi);
                let go = self.b.create_block();
                self.b.ins().brif(over, exit, &[], go, &[]);
                self.b.switch_to_block(go);
                self.push();
                let item = self.var(r, v);
                turn(self, item.into(), next, exit)?;
                self.pop();
                self.b.ins().jump(next, &[]);
                self.b.switch_to_block(next);
                let v = self.load(at, r);
                let most = self.b.ins().iconst(r, int.max() as i64);
                let full = self.b.ins().icmp(IntCC::Equal, v, most);
                let (stop, go) = (self.b.create_block(), self.b.create_block());
                self.b.ins().brif(full, stop, &[], go, &[]);
                self.b.set_cold_block(stop);
                self.b.switch_to_block(stop);
                self.need_or(has_hi, exit, |g| {
                    let (d, loc) = (g.desc(t), g.loc(span));
                    g.rt("range_end", &[d, loc]);
                });
                self.b.switch_to_block(go);
                let v = self.b.ins().iadd_imm(v, 1);
                self.store(at, v);
                self.b.ins().jump(head, &[]);
            }
            Ty::Ref(_, list) if matches!(**list, Ty::Vec(_) | Ty::Array(..) | Ty::Slice(_)) => {
                let (at, ty) = self.operand(src)?;
                let Ty::Ref(_, list) = &ty else { unreachable!() };
                let p = self.target(at, list);
                let (first, len, t) = self.items(p, list);
                self.count(len, head, next, exit, &mut |g, i, next, exit| {
                    let at = g.item(first, i, t);
                    let a = g.addr(at);
                    let item = g.var(types::I64, a);
                    turn(g, item.into(), next, exit)
                })?;
            }
            Ty::Array(t, n) => {
                let at = self.own(src)?;
                let len = self.int(n.len().unwrap() as i64);
                self.count(len, head, next, exit, &mut |g, i, next, exit| {
                    let first = g.addr(at);
                    let from = g.item(first, i, t);
                    let item = g.item_out(from, t);
                    turn(g, item.into(), next, exit)
                })?;
            }
            Ty::Vec(t) | Ty::Iter(t) | Ty::Range(t) => {
                let at = self.own(src)?;
                let (at, name) = match &src.ty {
                    Ty::Vec(_) => (self.into_items(at, &src.ty), "next"),
                    Ty::Iter(_) => (at, "next"),
                    _ => (at, "range_next"),
                };
                self.b.ins().jump(head, &[]);
                self.b.switch_to_block(head);
                self.push();
                let item = self.slot_of(t);
                let a = self.addr(at);
                let out = self.addr(item);
                let more = if name == "next" {
                    let d = self.desc(t);
                    self.rt(name, &[d, a, out])
                } else {
                    let (d, loc) = (self.desc(&src.ty), self.loc(span));
                    self.rt(name, &[d, a, out, loc])
                };
                self.need(more, exit);
                self.register(item, t, End::Drop);
                let item = match reg(t) {
                    Some(r) => {
                        let v = self.load(item, r);
                        self.var(r, v)
                    }
                    None => item,
                };
                turn(self, item.into(), next, exit)?;
                self.pop();
                self.b.ins().jump(next, &[]);
                self.b.switch_to_block(next);
                self.b.ins().jump(head, &[]);
            }
            other => return Err(crate::data::fail(format!("a loop over {other:?}"))),
        }
        self.b.switch_to_block(exit);
        Ok(())
    }

    fn need_or(&mut self, c: Value, yes: Block, f: impl FnOnce(&mut Self)) {
        let no = self.b.create_block();
        self.b.ins().brif(c, yes, &[], no, &[]);
        self.b.switch_to_block(no);
        f(self);
        self.unreachable();
    }

    /// Moves an item out of a list, to a place that ends with the scope.
    fn item_out(&mut self, from: At, t: &Ty) -> At {
        match reg(t) {
            Some(r) => {
                let v = self.load(from, r);
                self.var(r, v)
            }
            None => {
                let to = self.temp(t);
                self.take(from, to, t);
                to
            }
        }
    }

    #[allow(clippy::type_complexity)]
    fn count(
        &mut self,
        len: Value,
        head: Block,
        next: Block,
        exit: Block,
        turn: &mut dyn FnMut(&mut Self, Value, Block, Block) -> Res,
    ) -> Res {
        let zero = self.int(0);
        let at = self.var(types::I64, zero);
        self.b.ins().jump(head, &[]);
        self.b.switch_to_block(head);
        let i = self.load(at, types::I64);
        let more = self.b.ins().icmp(IntCC::UnsignedLessThan, i, len);
        self.need(more, exit);
        self.push();
        turn(self, i, next, exit)?;
        self.pop();
        self.b.ins().jump(next, &[]);
        self.b.switch_to_block(next);
        let i = self.load(at, types::I64);
        let i = self.b.ins().iadd_imm(i, 1);
        self.store(at, i);
        self.b.ins().jump(head, &[]);
        Ok(())
    }

    /// The start, the end, whether there is an end, and whether it is included.
    fn range_parts(&mut self, e: &Expr, t: &Ty) -> Res<(Value, Value, Value, Value)> {
        let r = reg(t).unwrap();
        if let ExprKind::Range { lo: Some(lo), hi, inclusive } = &e.kind {
            let lo = self.scalar(lo, r)?;
            let end = match hi {
                Some(hi) => self.scalar(hi, r)?,
                None => self.none(r),
            };
            let has = self.b.ins().iconst(types::I8, hi.is_some() as i64);
            let inclusive = self.b.ins().iconst(types::I8, *inclusive as i64);
            return Ok((lo, end, has, inclusive));
        }
        let (at, _) = self.operand(e)?;
        let size = self.size(t);
        let flag = |g: &mut Self, i| g.load(at.add(2 * size + i), types::I8);
        Ok((self.load(at, r), self.load(at.add(size), r), flag(self, 1), flag(self, 2)))
    }
}
