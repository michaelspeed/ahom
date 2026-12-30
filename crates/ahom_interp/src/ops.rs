//! Arithmetic, comparisons and conversions.

use crate::value::Value;
use ahom_check::tir::Lit;
use ahom_check::ty::{IntTy, Ty};
use ahom_syntax::ast::BinOp;
use std::cmp::Ordering;

pub fn float(v: f64, ty: &Ty) -> Value {
    // An `f32` is kept as the `f64` with the same value. Rounding twice is exact for `+ - * /`.
    Value::Float(if *ty == Ty::Float(32) { v as f32 as f64 } else { v })
}

pub fn lit(l: &Lit, ty: &Ty) -> Value {
    match l {
        Lit::Int(v) => match ty {
            Ty::Int(t) => Value::Int(*v, *t),
            _ => unreachable!(),
        },
        Lit::Float(v) => float(*v, ty),
        Lit::Bool(b) => Value::Bool(*b),
        Lit::Char(c) => Value::Char(*c),
        Lit::Str(s) => Value::Str(s.as_str().into()),
    }
}

/// Keeps the low bits that `t` has room for.
pub fn wrap(v: i128, t: IntTy) -> i128 {
    let unused = 128 - t.bits();
    if t.signed() { v << unused >> unused } else { ((v as u128) << unused >> unused) as i128 }
}

fn fits(v: i128, t: IntTy) -> bool {
    wrap(v, t) == v
}

/// The exact result, or `None` if it does not exist or does not fit.
pub fn int(op: BinOp, a: i128, b: i128, t: IntTy) -> Option<i128> {
    if matches!(op, BinOp::Shl | BinOp::Shr) {
        let n = u32::try_from(b).ok().filter(|n| *n < t.bits())?;
        return match (op, t) {
            (BinOp::Shr, IntTy::U128) => Some(((a as u128) >> n) as i128),
            (BinOp::Shr, _) => Some(a >> n),
            // Bits that leave at the top count as overflow.
            (_, IntTy::U128) => {
                let r = (a as u128) << n;
                (r >> n == a as u128).then_some(r as i128)
            }
            _ => {
                let r = a << n;
                (r >> n == a && fits(r, t)).then_some(r)
            }
        };
    }
    if t == IntTy::U128 {
        let (a, b) = (a as u128, b as u128);
        return match op {
            BinOp::Add => a.checked_add(b),
            BinOp::Sub => a.checked_sub(b),
            BinOp::Mul => a.checked_mul(b),
            BinOp::Div => a.checked_div(b),
            BinOp::Rem => a.checked_rem(b),
            BinOp::BitAnd => Some(a & b),
            BinOp::BitOr => Some(a | b),
            _ => Some(a ^ b),
        }
        .map(|v| v as i128);
    }
    let v = match op {
        BinOp::Add => a.checked_add(b),
        BinOp::Sub => a.checked_sub(b),
        BinOp::Mul => a.checked_mul(b),
        BinOp::Div => a.checked_div(b),
        // `MIN % -1` overflows along with the division that it belongs to.
        BinOp::Rem if b == -1 && a == t.min() => None,
        BinOp::Rem => a.checked_rem(b),
        BinOp::BitAnd => Some(a & b),
        BinOp::BitOr => Some(a | b),
        _ => Some(a ^ b),
    }?;
    fits(v, t).then_some(v)
}

pub fn wrapping(op: BinOp, a: i128, b: i128, t: IntTy) -> i128 {
    // The low bits do not depend on the sign.
    let v = match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        _ => a.wrapping_mul(b),
    };
    wrap(v, t)
}

pub fn order(a: i128, b: i128, t: IntTy) -> Ordering {
    if t == IntTy::U128 { (a as u128).cmp(&(b as u128)) } else { a.cmp(&b) }
}

/// `None` means that part of a value was moved away. Floats that have no order give `Some(None)`.
fn cmp(a: &Value, b: &Value) -> Option<Option<Ordering>> {
    let list = |xs: &[Value], ys: &[Value]| {
        for (x, y) in xs.iter().zip(ys) {
            match cmp(x, y)? {
                Some(Ordering::Equal) => {}
                other => return Some(other),
            }
        }
        Some(Some(xs.len().cmp(&ys.len())))
    };
    Some(Some(match (a, b) {
        (Value::Ref(p), b) => {
            let a = if p.view.is_some() {
                Value::Array(p.list(|vs| vs.to_vec())?)
            } else {
                p.with(|v| v.clone())?
            };
            return cmp(&a, b);
        }
        (a, b @ Value::Ref(_)) => return cmp(b, a).map(|o| o.map(Ordering::reverse)),
        (Value::Int(a, t), Value::Int(b, _)) => order(*a, *b, *t),
        (Value::Float(a), Value::Float(b)) => return Some(a.partial_cmp(b)),
        (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
        (Value::Char(a), Value::Char(b)) => a.cmp(b),
        (Value::Str(_) | Value::String(_), Value::Str(_) | Value::String(_)) => {
            a.str().cmp(b.str())
        }
        (Value::Box(a), Value::Box(b)) => return cmp(a, b),
        (Value::Adt(_, v, xs), Value::Adt(_, w, ys)) => {
            if v != w {
                return Some(Some(v.cmp(w)));
            }
            return list(xs, ys);
        }
        (Value::Range(a), Value::Range(b)) => {
            if a == b {
                Ordering::Equal
            } else {
                Ordering::Less
            }
        }
        (
            Value::Tuple(xs) | Value::Array(xs) | Value::Vec(xs),
            Value::Tuple(ys) | Value::Array(ys) | Value::Vec(ys),
        ) => return list(xs, ys),
        _ => return None,
    }))
}

pub fn compare(op: BinOp, a: &Value, b: &Value) -> Option<bool> {
    let o = cmp(a, b)?;
    Some(match op {
        BinOp::Eq => o == Some(Ordering::Equal),
        BinOp::Ne => o != Some(Ordering::Equal),
        BinOp::Lt => o == Some(Ordering::Less),
        BinOp::Gt => o == Some(Ordering::Greater),
        BinOp::Le => matches!(o, Some(Ordering::Less | Ordering::Equal)),
        _ => matches!(o, Some(Ordering::Greater | Ordering::Equal)),
    })
}

/// The order that sorting uses. Values without an order count as equal.
pub fn sort_order(a: &Value, b: &Value) -> Ordering {
    cmp(a, b).flatten().unwrap_or(Ordering::Equal)
}

/// `None` if the number does not fit.
pub fn cast(v: &Value, to: &Ty) -> Option<Value> {
    let int = |v: i128, from: IntTy, to: IntTy| {
        // Beyond `i128`, only `u128` itself has room.
        let huge = from == IntTy::U128 && v < 0;
        let ok = match to {
            IntTy::U128 => huge || v >= 0,
            _ => !huge && fits(v, to),
        };
        ok.then_some(Value::Int(v, to))
    };
    match (v, to) {
        (Value::Int(v, from), Ty::Int(to)) => int(*v, *from, *to),
        (Value::Int(v, IntTy::U128), Ty::Float(b)) => {
            let v = *v as u128;
            Some(Value::Float(if *b == 32 { v as f32 as f64 } else { v as f64 }))
        }
        (Value::Int(v, _), Ty::Float(b)) => {
            Some(Value::Float(if *b == 32 { *v as f32 as f64 } else { *v as f64 }))
        }
        (Value::Float(v), Ty::Float(_)) => Some(float(*v, to)),
        (Value::Float(v), Ty::Int(t)) => {
            let v = v.trunc();
            // One past the largest value is a power of two, so it is exact.
            let end = (t.max() / 2 + 1) as f64 * 2.0;
            if !(v >= t.min() as f64 && v < end) {
                return None;
            }
            Some(Value::Int(if *t == IntTy::U128 { v as u128 as i128 } else { v as i128 }, *t))
        }
        (Value::Bool(b), Ty::Int(t)) => Some(Value::Int(*b as i128, *t)),
        (Value::Char(c), Ty::Int(t)) => int(*c as i128, IntTy::U32, *t),
        (Value::Int(v, _), Ty::Char) => Some(Value::Char(*v as u8 as char)),
        _ => unreachable!("checked"),
    }
}
