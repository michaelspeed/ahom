//! Text, comparisons and copies of whole values. Types with their own `impl` are asked for it, no
//! matter how deep inside a value they are.

use crate::value::{Place, Value, View};
use crate::{Res, Vm, ops, panic};
use ahom_check::tir::{BinOp, FnId, Shape};
use ahom_check::ty::{Cap, IntTy};
use ahom_syntax::Span;
use std::cmp::Ordering;
use std::fmt::Write;

const MOVED: &str = "this value was already moved";

impl Vm<'_, '_> {
    fn glue(&self, adt: u32, cap: Cap) -> Option<FnId> {
        self.program.adts[adt as usize].glue[cap as usize]
    }

    /// The value behind a reference, or the value itself.
    pub fn look(&self, v: &Value, span: Span) -> Res {
        let Value::Ref(p) = v else { return Ok(v.clone()) };
        let found = match p.view {
            Some(View::Part(..)) => p.list(|vs| Value::Array(vs.to_vec())),
            _ => p.with(|v| v.clone()),
        };
        match found {
            Some(v) => Ok(v),
            None => panic("this reference points to a value that is gone", span),
        }
    }

    pub fn clone_value(&mut self, v: &Value, span: Span) -> Res {
        let list = |vm: &mut Self, vs: &[Value]| {
            vs.iter().map(|v| vm.clone_value(v, span)).collect::<Res<Vec<_>>>()
        };
        Ok(match v {
            Value::Moved => return panic(MOVED, span),
            Value::Adt(adt, variant, vs) => match self.glue(*adt, Cap::Clone) {
                Some(f) => self.call(f, vec![Value::Ref(Place::new(v.clone()))], span)?,
                None => Value::Adt(*adt, *variant, list(self, vs)?),
            },
            Value::Tuple(vs) => Value::Tuple(list(self, vs)?),
            Value::Array(vs) => Value::Array(list(self, vs)?),
            Value::Vec(vs) => Value::Vec(list(self, vs)?),
            Value::Box(v) => Value::Box(Box::new(self.clone_value(v, span)?)),
            Value::Iter(vs) => Value::Iter(list(self, &Vec::from(vs.clone()))?.into()),
            v => v.clone(),
        })
    }

    pub fn text(&mut self, v: &Value, debug: bool, out: &mut String, span: Span) -> Res<()> {
        match v {
            Value::Int(v, IntTy::U128) => {
                let _ = write!(out, "{}", *v as u128);
            }
            Value::Int(v, _) => {
                let _ = write!(out, "{v}");
            }
            Value::Float(v) => {
                let _ = write!(out, "{v:?}");
            }
            Value::Bool(b) => {
                let _ = write!(out, "{b}");
            }
            Value::Char(c) if debug => {
                let _ = write!(out, "{c:?}");
            }
            Value::Char(c) => out.push(*c),
            Value::Str(_) | Value::String(_) if debug => {
                let _ = write!(out, "{:?}", v.str());
            }
            Value::Str(_) | Value::String(_) => out.push_str(v.str()),
            Value::Tuple(vs) => {
                out.push('(');
                self.items(vs, out, span)?;
                out.push_str(if vs.len() == 1 { ",)" } else { ")" });
            }
            Value::Iter(vs) => self.text(&Value::Vec(vs.clone().into()), debug, out, span)?,
            Value::Array(vs) | Value::Vec(vs) => {
                out.push('[');
                self.items(vs, out, span)?;
                out.push(']');
            }
            Value::Adt(adt, variant, vs) => {
                if let Some(f) = self.glue(*adt, if debug { Cap::Debug } else { Cap::Display }) {
                    let s = self.call(f, vec![Value::Ref(Place::new(v.clone()))], span)?;
                    out.push_str(s.str());
                    return Ok(());
                }
                let program = self.program;
                let v = &program.adts[*adt as usize].variants[*variant as usize];
                out.push_str(&v.name);
                match v.shape {
                    Shape::Unit => {}
                    Shape::Tuple => {
                        out.push('(');
                        self.items(vs, out, span)?;
                        out.push(')');
                    }
                    Shape::Named if vs.is_empty() => out.push_str(" {}"),
                    Shape::Named => {
                        out.push_str(" { ");
                        for (i, ((name, _), v)) in v.fields.iter().zip(vs).enumerate() {
                            if i > 0 {
                                out.push_str(", ");
                            }
                            out.push_str(name);
                            out.push_str(": ");
                            self.text(v, true, out, span)?;
                        }
                        out.push_str(" }");
                    }
                }
            }
            Value::Box(v) => self.text(v, debug, out, span)?,
            Value::Ref(_) => {
                let v = self.look(v, span)?;
                self.text(&v, debug, out, span)?;
            }
            Value::Range(r) => {
                if let Some((v, t)) = r.0 {
                    self.text(&Value::Int(v, t), debug, out, span)?;
                }
                out.push_str(if r.2 { "..=" } else { ".." });
                if let Some((v, t)) = r.1 {
                    self.text(&Value::Int(v, t), debug, out, span)?;
                }
            }
            Value::Dyn(v, _) => self.text(v, debug, out, span)?,
            Value::Fn(_) | Value::Closure(..) => unreachable!("functions have no text"),
            Value::Moved => return panic(MOVED, span),
        }
        Ok(())
    }

    fn items(&mut self, vs: &[Value], out: &mut String, span: Span) -> Res<()> {
        for (i, v) in vs.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            self.text(v, true, out, span)?;
        }
        Ok(())
    }

    /// `None` if the values have no order. With `eq`, that is also the answer for different values
    /// of types that only say whether they are equal.
    pub fn order(&mut self, a: &Value, b: &Value, eq: bool, span: Span) -> Res<Option<Ordering>> {
        Ok(Some(match (a, b) {
            (Value::Ref(_), _) | (_, Value::Ref(_)) => {
                let (a, b) = (self.look(a, span)?, self.look(b, span)?);
                return self.order(&a, &b, eq, span);
            }
            (Value::Int(a, t), Value::Int(b, _)) => ops::order(*a, *b, *t),
            (Value::Float(a), Value::Float(b)) => return Ok(a.partial_cmp(b)),
            (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
            (Value::Char(a), Value::Char(b)) => a.cmp(b),
            (Value::Str(_) | Value::String(_), Value::Str(_) | Value::String(_)) => {
                a.str().cmp(b.str())
            }
            (Value::Box(a), Value::Box(b)) => return self.order(a, b, eq, span),
            (Value::Adt(adt, v, xs), Value::Adt(_, w, ys)) => {
                if let Some(f) = self.glue(*adt, if eq { Cap::Eq } else { Cap::Ord }) {
                    let args = [a, b].map(|v| Value::Ref(Place::new(v.clone())));
                    return Ok(match self.call(f, args.into(), span)? {
                        Value::Bool(b) => b.then_some(Ordering::Equal),
                        Value::Adt(_, 0, _) => Some(Ordering::Less),
                        Value::Adt(_, 1, _) => Some(Ordering::Equal),
                        _ => Some(Ordering::Greater),
                    });
                }
                if v != w {
                    return Ok(Some(v.cmp(w)));
                }
                return self.lists(xs, ys, eq, span);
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
            ) => return self.lists(xs, ys, eq, span),
            _ => return panic(MOVED, span),
        }))
    }

    fn lists(&mut self, xs: &[Value], ys: &[Value], eq: bool, span: Span) -> Res<Option<Ordering>> {
        if eq && xs.len() != ys.len() {
            return Ok(None);
        }
        for (x, y) in xs.iter().zip(ys) {
            match self.order(x, y, eq, span)? {
                Some(Ordering::Equal) => {}
                other => return Ok(other),
            }
        }
        Ok(Some(xs.len().cmp(&ys.len())))
    }

    pub fn compare(&mut self, op: BinOp, a: &Value, b: &Value, span: Span) -> Res<bool> {
        let o = self.order(a, b, matches!(op, BinOp::Eq | BinOp::Ne), span)?;
        Ok(match op {
            BinOp::Eq => o == Some(Ordering::Equal),
            BinOp::Ne => o != Some(Ordering::Equal),
            BinOp::Lt => o == Some(Ordering::Less),
            BinOp::Gt => o == Some(Ordering::Greater),
            BinOp::Le => matches!(o, Some(Ordering::Less | Ordering::Equal)),
            _ => matches!(o, Some(Ordering::Greater | Ordering::Equal)),
        })
    }

    /// Sorts without changing the order of equal items. Items without an order count as equal.
    pub fn sort(&mut self, vs: Vec<Value>, span: Span) -> Res<Vec<Value>> {
        if vs.len() < 2 {
            return Ok(vs);
        }
        let mut left = vs;
        let right = left.split_off(left.len() / 2);
        let left = self.sort(left, span)?;
        let right = self.sort(right, span)?;
        let mut out = Vec::with_capacity(left.len() + right.len());
        let (mut a, mut b) = (left.into_iter().peekable(), right.into_iter().peekable());
        while let (Some(x), Some(y)) = (a.peek(), b.peek()) {
            let swap = self.order(y, x, false, span)? == Some(Ordering::Less);
            out.extend(if swap { b.next() } else { a.next() });
        }
        out.extend(a);
        out.extend(b);
        Ok(out)
    }
}
