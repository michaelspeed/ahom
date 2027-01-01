//! What the compiler does itself: text, lists, numbers and iterators.

use crate::expr::Res;
use crate::frame::{At, Gen, Want};
use crate::layout::{is_unsized, reg};
use ahom_check::tir::{BinOp, Builtin as B, Expr};
use ahom_check::ty::Ty;
use cranelift_codegen::ir::{
    InstBuilder, Value,
    condcodes::{FloatCC, IntCC},
    types,
};

/// Whether the right side may have another type than the left one.
fn shifts(op: BinOp) -> bool {
    matches!(op, BinOp::Shl | BinOp::Shr)
}

impl Gen<'_, '_, '_> {
    pub fn builtin(&mut self, b: B, es: &[Expr], e: &Expr, want: Want) -> Res<Option<Value>> {
        let span = e.span;
        let ty = &e.ty;
        // Where a result that does not fit in a register goes.
        let out = match want {
            Want::Mem(at) if reg(ty).is_none() => at,
            _ if reg(ty).is_none() => self.slot_of(ty),
            _ => At::Mem(Value::from_u32(0), 0),
        };
        let byte = |g: &mut Self, v: bool| g.b.ins().iconst(types::I8, v as i64);
        let word = |g: &mut Self, v: i64| g.b.ins().iconst(types::I32, v);
        let v = match b {
            B::Assert => unreachable!("an expression of its own"),
            B::Print | B::Eprint => {
                let v = self.operand(&es[0])?;
                let (p, n) = self.words(v);
                let (errors, loc) = (byte(self, b == B::Eprint), self.loc(span));
                self.rt("print", &[p, n, errors, loc]);
                return Ok(self.unit(want));
            }
            B::HostBack => {
                let v = self.operand(&es[0])?;
                let (at, inner) = self.peel(v);
                let payload = self.payload(out, ty);
                let args = [self.desc(&inner), self.addr(at), self.addr(payload), self.loc(span)];
                let ok = self.rt("range_back", &args);
                self.tag(out, ok);
                return Ok(self.unit(want));
            }
            B::HostFloat => {
                let v = self.operand(&es[0])?;
                let (p, n) = self.words(v);
                let payload = self.payload(out, ty);
                let args = [p, n, self.addr(payload)];
                let ok = self.rt("float", &args);
                self.tag(out, ok);
                return Ok(self.unit(want));
            }
            B::HostText => {
                let list = self.operand(&es[0])?;
                let (p, n, _) = self.list(list);
                let payload = self.payload(out, ty);
                let args = [p, n, self.addr(payload)];
                let ok = self.rt("utf8", &args);
                self.tag(out, ok);
                return Ok(self.unit(want));
            }
            B::HostHash => {
                let args = self.consumed(es)?;
                let v = self.held(es, &args, 1);
                let (p, n) = self.words(v);
                self.rt("hash", &[args[0], p, n])
            }
            B::HostEnds => {
                // A range lies in memory like the tuple.
                self.expr(&es[0], Want::Mem(out))?;
                return Ok(self.unit(want));
            }
            B::HostNumber => unreachable!("it is answered before"),
            B::HostBits => {
                let (at, from) = self.operand(&es[0])?;
                return self.bits(at, &from, ty, want);
            }
            B::HostSeed => self.rt("seed", &[]),
            B::Panic => {
                let v = self.operand(&es[0])?;
                let (p, n) = self.words(v);
                let loc = self.loc(span);
                self.rt("panic", &[p, n, loc]);
                self.unreachable();
                return Ok(self.dead(want));
            }
            B::ForAll | B::Exists => self.quantify(b == B::ForAll, &es[0], &es[1])?,
            B::Clone => {
                let v = self.operand(&es[0])?;
                let Ty::Ref(_, to) = &v.1 else { unreachable!() };
                let to = (**to).clone();
                let from = At::Mem(self.load(v.0, types::I64), 0);
                if self.cx.layouts.of(&to).plain {
                    return Ok(self.read(from, &to, false, want));
                }
                self.glue_site(&to, span);
                let args = [self.desc(&to), self.addr(from), self.addr(out)];
                self.rt("clone", &args);
                return Ok(self.unit(want));
            }
            B::ToString => {
                let v = self.operand(&es[0])?;
                self.empty(out, 1);
                self.add_value(out, v, false, span);
                return Ok(self.unit(want));
            }
            B::Cmp => {
                let a = self.operand(&es[0])?;
                let b = self.operand(&es[1])?;
                self.glue_site(&a.1, span);
                let (a, b) = (self.peel(a), self.peel(b));
                let o = self.order(&a, &b, false);
                // Floats without an order count as equal, as they do when sorting.
                let none = self.b.ins().icmp_imm(IntCC::Equal, o, 2);
                let zero = word(self, 0);
                let o = self.b.ins().select(none, zero, o);
                let tag = self.b.ins().iadd_imm(o, 1);
                self.store(out, tag);
                return Ok(self.unit(want));
            }
            B::Has => {
                let list = self.operand(&es[0])?;
                let x = self.operand(&es[1])?;
                self.glue_site(&list.1, span);
                let (first, len, t) = self.list(list);
                let args = [self.desc(&t), first, len, self.desc(&x.1), self.addr(x.0)];
                self.rt("has", &args)
            }
            B::ToVec => {
                let list = self.operand(&es[0])?;
                self.glue_site(&list.1, span);
                let (first, len, t) = self.list(list);
                let args = [self.desc(&t), first, len, byte(self, true), self.addr(out)];
                self.rt("vec_from", &args);
                return Ok(self.unit(want));
            }
            B::VecFrom => {
                let args = self.consumed(es)?;
                let Ty::Array(t, n) = &es[0].ty else { unreachable!() };
                let args = [
                    self.desc(t),
                    args[0],
                    self.int(n.len().unwrap() as i64),
                    byte(self, false),
                    self.addr(out),
                ];
                self.rt("vec_from", &args);
                return Ok(self.unit(want));
            }
            B::Sort | B::Reverse => {
                let list = self.operand(&es[0])?;
                self.glue_site(&list.1, span);
                let (first, len, t) = self.list(list);
                let d = self.desc(&t);
                self.rt(if b == B::Sort { "sort" } else { "reverse" }, &[d, first, len]);
                return Ok(self.unit(want));
            }
            B::Swap => {
                let args = self.consumed(es)?;
                let list = self.held(es, &args, 0);
                let (first, len, t) = self.list(list);
                let args = [self.desc(&t), first, len, args[1], args[2], self.loc(span)];
                self.rt("swap", &args);
                return Ok(self.unit(want));
            }
            B::Wrapping(op) => {
                let Ty::Int(_) = ty else { unreachable!() };
                let args = self.consumed(es)?;
                let r = reg(ty).unwrap_or(types::I128);
                let big = reg(ty).is_none();
                let get = |g: &mut Self, v| if big { g.load(At::Mem(v, 0), r) } else { v };
                let (x, y) = (get(self, args[0]), get(self, args[1]));
                let v = match op {
                    BinOp::Add => self.b.ins().iadd(x, y),
                    BinOp::Sub => self.b.ins().isub(x, y),
                    _ => self.b.ins().imul(x, y),
                };
                if big {
                    self.store(out, v);
                    return Ok(self.unit(want));
                }
                v
            }
            B::Checked(op) => {
                let args = self.consumed(es)?;
                let Ty::Int(t) = es[0].ty else { unreachable!() };
                let payload = self.payload(out, ty);
                let ok = if let Some(r) = reg(&es[0].ty) {
                    let (v, bad) = if shifts(op) {
                        let (b, bt) = self.held(es, &args, 1);
                        let Ty::Int(bt) = bt else { unreachable!() };
                        self.shift(op, t, args[0], b, bt)
                    } else {
                        self.int_op(op, t, args[0], args[1])
                    };
                    debug_assert_eq!(self.b.func.dfg.value_type(v), r);
                    self.store(payload, v);
                    self.b.ins().bxor_imm(bad, 1)
                } else {
                    let b = self.held(es, &args, 1);
                    self.big_try(op, &es[0].ty, At::Mem(args[0], 0), b, payload)
                };
                self.tag(out, ok);
                return Ok(self.unit(want));
            }
            B::Pow => {
                let args = self.consumed(es)?;
                let Ty::Int(t) = ty else { unreachable!() };
                let base = self.held(es, &args, 0);
                let to = if reg(ty).is_some() { self.slot_of(ty) } else { out };
                let args = [self.desc(ty), self.addr(base.0), args[1], self.addr(to)];
                let ok = self.rt("pow", &args);
                let bad = self.b.ins().icmp_imm(IntCC::Equal, ok, 0);
                self.panic_if(bad, &format!("`pow` overflows `{}`", t.name()), span);
                return Ok(self.read(to, ty, false, want));
            }
            B::Abs => {
                let args = self.consumed(es)?;
                match (ty, reg(ty)) {
                    (Ty::Int(t), Some(r)) => {
                        let zero = self.none(r);
                        let below = self.b.ins().icmp_imm(IntCC::SignedLessThan, args[0], 0);
                        let (v, bad) = self.int_op(BinOp::Sub, *t, zero, args[0]);
                        let bad = self.b.ins().band(bad, below);
                        self.panic_if(bad, &format!("`abs` overflows `{}`", t.name()), span);
                        self.b.ins().select(below, v, args[0])
                    }
                    (Ty::Int(t), None) => {
                        let from = At::Mem(args[0], 0);
                        let (minus, done) = (self.b.create_block(), self.b.create_block());
                        self.copy(from, out, 16);
                        let hi = self.load(from.add(8), types::I64);
                        let below = self.b.ins().icmp_imm(IntCC::SignedLessThan, hi, 0);
                        self.b.ins().brif(below, minus, &[], done, &[]);
                        self.b.switch_to_block(minus);
                        let zero = self.slot_of(ty);
                        self.big(0, zero);
                        let ok = self.big_try(BinOp::Sub, ty, zero, (from, ty.clone()), out);
                        let bad = self.b.ins().icmp_imm(IntCC::Equal, ok, 0);
                        self.panic_if(bad, &format!("`abs` overflows `{}`", t.name()), span);
                        self.b.ins().jump(done, &[]);
                        self.b.switch_to_block(done);
                        return Ok(self.unit(want));
                    }
                    _ => self.b.ins().fabs(args[0]),
                }
            }
            B::Min | B::Max => {
                let args = self.consumed(es)?;
                let r = reg(ty);
                if let (Ty::Float(_), Some(r)) = (ty, r) {
                    let (x, y) = (self.wide_float(args[0]), self.wide_float(args[1]));
                    let max = byte(self, b == B::Max);
                    let v = self.rt("least", &[x, y, max]);
                    self.narrow_float(v, r)
                } else {
                    let (x, y) = (self.held(es, &args, 0), self.held(es, &args, 1));
                    let op = if b == B::Min { BinOp::Le } else { BinOp::Gt };
                    let first = self.compare_at(op, x, y);
                    let v = self.b.ins().select(first, args[0], args[1]);
                    if r.is_none() {
                        self.copy(At::Mem(v, 0), out, 16);
                        return Ok(self.unit(want));
                    }
                    v
                }
            }
            B::Sqrt | B::Floor | B::Ceil | B::Round => {
                let r = reg(ty).unwrap();
                let v = self.scalar(&es[0], r)?;
                match b {
                    B::Sqrt => self.b.ins().sqrt(v),
                    B::Floor => self.b.ins().floor(v),
                    B::Ceil => self.b.ins().ceil(v),
                    _ => {
                        let v = self.wide_float(v);
                        let v = self.rt("round", &[v]);
                        self.narrow_float(v, r)
                    }
                }
            }
            B::IsNan => {
                let v = self.scalar(&es[0], reg(&es[0].ty).unwrap())?;
                self.b.ins().fcmp(FloatCC::Unordered, v, v)
            }
            B::IsAlphabetic | B::IsNumeric | B::IsWhitespace => {
                let c = self.scalar(&es[0], types::I32)?;
                let what = match b {
                    B::IsAlphabetic => 0,
                    B::IsNumeric => 1,
                    _ => 2,
                };
                let what = word(self, what);
                self.rt("is", &[c, what])
            }
            B::Len | B::IsEmpty => {
                let v = self.operand(&es[0])?;
                let v = self.peel(v);
                if let Ty::Iter(_) = &v.1 {
                    let it = self.addr(v.0);
                    let n = self.rt("left", &[it]);
                    return Ok(self.give(n, want));
                }
                let len = match &v.1 {
                    Ty::String => self.load(v.0.add(16), types::I64),
                    Ty::Ref(_, to) if **to == Ty::Str => self.load(v.0.add(8), types::I64),
                    _ => self.list(v).1,
                };
                if b == B::Len { len } else { self.b.ins().icmp_imm(IntCC::Equal, len, 0) }
            }
            B::SizeOf => {
                let size = self.size(&es[0].ty);
                self.int(size as i64)
            }
            B::AsPtr => {
                let v = self.operand(&es[0])?;
                let v = self.peel(v);
                match &v.1 {
                    Ty::String | Ty::Str => self.words(v).0,
                    Ty::Ref(_, to) if **to == Ty::Str => self.words(v).0,
                    _ => self.list(v).0,
                }
            }
            B::IsNull => {
                let p = self.scalar(&es[0], types::I64)?;
                self.b.ins().icmp_imm(IntCC::Equal, p, 0)
            }
            B::PtrAdd => {
                let Ty::Ptr(_, of) = ty else { unreachable!() };
                let size = self.size(of);
                let args = self.consumed(es)?;
                let by = self.b.ins().imul_imm(args[1], size as i64);
                self.b.ins().iadd(args[0], by)
            }
            B::HostEnd => {
                let p = self.scalar(&es[0], types::I64)?;
                let Ty::Ptr(_, of) = &es[0].ty else { unreachable!() };
                self.drop_value(At::Mem(p, 0), of);
                return Ok(self.unit(want));
            }
            B::HostNative => self.b.ins().iconst(types::I8, 1),
            B::HostSize => {
                let Ty::Ptr(_, of) = &es[0].ty else { unreachable!() };
                self.scalar(&es[0], types::I64)?;
                let size = self.size(of);
                self.int(size as i64)
            }
            B::PtrRead => {
                let p = self.scalar(&es[0], types::I64)?;
                let from = At::Mem(p, 0);
                if reg(ty).is_some() {
                    return Ok(self.read(from, ty, false, want));
                }
                self.copy(from, out, self.size(ty));
                return Ok(self.unit(want));
            }
            B::PtrWrite => {
                let args = self.consumed(es)?;
                let x = self.held(es, &args, 1);
                self.copy(x.0, At::Mem(args[0], 0), self.size(&x.1));
                return Ok(self.unit(want));
            }
            B::StringNew => {
                self.empty(out, 1);
                return Ok(self.unit(want));
            }
            B::VecNew => {
                let Ty::Vec(t) = ty else { unreachable!() };
                let align = self.cx.layouts.of(t).align;
                self.empty(out, align);
                return Ok(self.unit(want));
            }
            B::Push => {
                let args = self.consumed(es)?;
                self.rt("push", &args);
                return Ok(self.unit(want));
            }
            B::PushStr => {
                let args = self.consumed(es)?;
                let t = self.held(es, &args, 1);
                let (p, n) = self.words(t);
                self.rt("push_str", &[args[0], p, n]);
                return Ok(self.unit(want));
            }
            B::Chars | B::Bytes | B::Lines | B::Words => {
                let v = self.operand(&es[0])?;
                let (p, n) = self.words(v);
                let what = match b {
                    B::Chars => 0,
                    B::Bytes => 1,
                    B::Lines => 2,
                    _ => 3,
                };
                let args = [p, n, word(self, what), self.addr(out)];
                self.rt("pieces", &args);
                return Ok(self.unit(want));
            }
            B::Contains | B::StartsWith | B::EndsWith | B::Find => {
                let v = self.operand(&es[0])?;
                let t = self.operand(&es[1])?;
                let ((p, n), (q, m)) = (self.words(v), self.words(t));
                if b == B::Find {
                    let at = self.rt("find", &[p, n, q, m]);
                    let payload = self.payload(out, ty);
                    self.store(payload, at);
                    let ok = self.b.ins().icmp_imm(IntCC::SignedGreaterThanOrEqual, at, 0);
                    self.tag(out, ok);
                    return Ok(self.unit(want));
                }
                let what = match b {
                    B::Contains => 0,
                    B::StartsWith => 1,
                    _ => 2,
                };
                let what = word(self, what);
                self.rt("match", &[p, n, q, m, what])
            }
            B::Trim => {
                let v = self.operand(&es[0])?;
                let (p, n) = self.words(v);
                let out = self.addr(out);
                self.rt("trim", &[p, n, out]);
                return Ok(self.unit(want));
            }
            B::AsStr => {
                let v = self.operand(&es[0])?;
                let (p, n) = self.words(v);
                self.store(out, p);
                self.store(out.add(8), n);
                return Ok(self.unit(want));
            }
            B::VecPush => {
                let args = self.consumed(es)?;
                let x = self.held(es, &args, 1);
                let args = [self.desc(&x.1), args[0], self.addr(x.0)];
                self.rt("vec_push", &args);
                return Ok(self.unit(want));
            }
            B::Pop => {
                let v = self.scalar(&es[0], types::I64)?;
                let t = self.listed(&es[0].ty);
                let payload = self.payload(out, ty);
                let args = [self.desc(&t), v, self.addr(payload)];
                let ok = self.rt("vec_pop", &args);
                self.tag(out, ok);
                return Ok(self.unit(want));
            }
            B::Clear => {
                let v = self.scalar(&es[0], types::I64)?;
                let zero = self.int(0);
                if crate::peeled(&es[0].ty) == &Ty::String {
                    self.store(At::Mem(v, 16), zero);
                } else {
                    let t = self.listed(&es[0].ty);
                    let d = self.desc(&t);
                    self.rt("vec_truncate", &[d, v, zero]);
                }
                return Ok(self.unit(want));
            }
            B::Insert => {
                let args = self.consumed(es)?;
                let x = self.held(es, &args, 2);
                let args = [self.desc(&x.1), args[0], args[1], self.addr(x.0), self.loc(span)];
                self.rt("vec_insert", &args);
                return Ok(self.unit(want));
            }
            B::Remove => {
                let args = self.consumed(es)?;
                let to = if reg(ty).is_some() { self.slot_of(ty) } else { out };
                let args = [self.desc(ty), args[0], args[1], self.addr(to), self.loc(span)];
                self.rt("vec_remove", &args);
                match reg(ty) {
                    Some(r) => self.load(to, r),
                    None => return Ok(self.unit(want)),
                }
            }
            B::Truncate => {
                let args = self.consumed(es)?;
                let t = self.listed(&es[0].ty);
                let d = self.desc(&t);
                self.rt("vec_truncate", &[d, args[0], args[1]]);
                return Ok(self.unit(want));
            }
            B::Reserve => {
                let args = self.consumed(es)?;
                let t = self.listed(&es[0].ty);
                let d = self.desc(&t);
                self.rt("vec_reserve", &[d, args[0], args[1]]);
                return Ok(self.unit(want));
            }
            B::Items | B::ItemsMut => {
                let list = self.operand(&es[0])?;
                let (first, len, t) = self.list(list);
                let zero = self.int(0);
                let (stride, mode) = (self.int(self.size(&t) as i64), self.int(1));
                self.iter(out, [first, zero, zero, len, stride, mode]);
                return Ok(self.unit(want));
            }
            B::IntoItems => {
                let args = self.consumed(es)?;
                self.vec_iter(At::Mem(args[0], 0), out, &es[0].ty);
                return Ok(self.unit(want));
            }
            B::Rev => {
                self.expr(&es[0], Want::Mem(out))?;
                let mode = self.load(out.add(40), types::I64);
                let mode = self.b.ins().bxor_imm(mode, 2);
                self.store(out.add(40), mode);
                return Ok(self.unit(want));
            }
            B::First | B::Last | B::Get => {
                let args = self.consumed(es)?;
                let list = self.held(es, &args, 0);
                let (first, len, t) = self.list(list);
                let i = match b {
                    B::First => self.int(0),
                    B::Last => self.b.ins().iadd_imm(len, -1),
                    _ => args[1],
                };
                // The last one of none has the largest number there is.
                let ok = self.b.ins().icmp(IntCC::UnsignedLessThan, i, len);
                let at = self.item(first, i, &t);
                let a = self.addr(at);
                let payload = self.payload(out, ty);
                self.store(payload, a);
                self.tag(out, ok);
                return Ok(self.unit(want));
            }
            B::BoxNew => {
                let args = self.consumed(es)?;
                let l = self.cx.layouts.of(&es[0].ty);
                let (size, align) = (self.int(l.size as i64), self.int(l.align as i64));
                let p = self.rt("alloc", &[size, align]);
                let x = self.held(es, &args, 0);
                self.copy(x.0, At::Mem(p, 0), l.size);
                self.store(out, p);
                return Ok(self.unit(want));
            }
            B::Enter | B::Leave => {
                let args = self.consumed(es)?;
                if self.cx.has_tasks {
                    let name = if b == B::Enter { "layer_enter" } else { "layer_leave" };
                    self.rt(name, &args[..1]);
                }
                return Ok(self.unit(want));
            }
            B::Replace => {
                let args = self.consumed(es)?;
                let x = self.held(es, &args, 1);
                let at = At::Mem(args[0], 0);
                if let Some(r) = reg(ty) {
                    let old = self.load(at, r);
                    self.store(at, args[1]);
                    old
                } else {
                    let size = self.size(ty);
                    self.copy(at, out, size);
                    self.copy(x.0, at, size);
                    return Ok(self.unit(want));
                }
            }
            B::Next => {
                let v = self.operand(&es[0])?;
                let (at, inner) = self.peel(v);
                let payload = self.payload(out, ty);
                let ok = match &inner {
                    Ty::Iter(t) => {
                        let args = [self.desc(t), self.addr(at), self.addr(payload)];
                        self.rt("next", &args)
                    }
                    _ => {
                        let args =
                            [self.desc(&inner), self.addr(at), self.addr(payload), self.loc(span)];
                        self.rt("range_next", &args)
                    }
                };
                self.tag(out, ok);
                return Ok(self.unit(want));
            }
            B::IntMax(t) | B::IntMin(t) => {
                let v = if matches!(b, B::IntMax(_)) { t.max() as i128 } else { t.min() };
                match reg(&Ty::Int(t)) {
                    Some(r) => {
                        let v = self.b.ins().iconst(types::I64, v as i64);
                        if r == types::I64 { v } else { self.b.ins().ireduce(r, v) }
                    }
                    None => {
                        self.big(v, out);
                        return Ok(self.unit(want));
                    }
                }
            }
        };
        Ok(self.give(v, want))
    }

    /// Computes arguments that are used up.
    fn consumed(&mut self, es: &[Expr]) -> Res<Vec<Value>> {
        let tys: Vec<Ty> = es.iter().map(|e| e.ty.clone()).collect();
        self.args(es, &tys, false)
    }

    /// Where one of these arguments is, and its type.
    fn held(&mut self, es: &[Expr], args: &[Value], i: usize) -> (At, Ty) {
        let at = match reg(&es[i].ty) {
            Some(r) => self.var(r, args[i]),
            None => At::Mem(args[i], 0),
        };
        (at, es[i].ty.clone())
    }

    /// The items of a list behind references: the first one, how many, and their type.
    fn list(&mut self, v: (At, Ty)) -> (Value, Value, Ty) {
        let (at, ty) = self.peel(v);
        let (p, ty) = match &ty {
            Ty::Ref(_, to) if is_unsized(to) => (self.target(at, to), (**to).clone()),
            _ => (at.into(), ty),
        };
        let (first, len, t) = self.items(p, &ty);
        (first, len, t.clone())
    }

    fn listed(&self, ty: &Ty) -> Ty {
        match crate::peeled(ty) {
            Ty::Vec(t) | Ty::Array(t, _) | Ty::Slice(t) => (**t).clone(),
            other => unreachable!("not a list: {other:?}"),
        }
    }

    /// Where an `Option` keeps its value.
    fn payload(&self, at: At, ty: &Ty) -> At {
        at.add(self.cx.layouts.of(ty).fields[1][0])
    }

    /// Makes an `Option` a `Some` if `ok` is 1.
    fn tag(&mut self, at: At, ok: Value) {
        let tag = self.b.ins().uextend(types::I32, ok);
        self.store(at, tag);
    }

    fn iter(&mut self, out: At, parts: [Value; 6]) {
        for (i, v) in parts.into_iter().enumerate() {
            self.store(out.add(8 * i as u64), v);
        }
    }

    fn vec_iter(&mut self, from: At, out: At, ty: &Ty) {
        let (p, cap) = (self.load(from, types::I64), self.load(from.add(8), types::I64));
        let len = self.load(from.add(16), types::I64);
        let zero = self.int(0);
        let stride = self.int(self.size(&self.listed(ty)) as i64);
        self.iter(out, [p, cap, zero, len, stride, zero]);
    }

    /// Turns a `Vec` that is not needed any more into the iterator over its items.
    pub fn into_items(&mut self, at: At, ty: &Ty) -> At {
        let to = Ty::Iter(Box::new(self.listed(ty)));
        let out = self.slot_of(&to);
        self.vec_iter(at, out, ty);
        self.zero(at, 24);
        self.register(out, &to, crate::frame::End::Drop);
        out
    }
}
