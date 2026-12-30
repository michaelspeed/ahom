use crate::ops;
use crate::value::{Place, Proj, Value, text};
use ahom_check::tir::{Builtin as B, Program};
use ahom_check::ty::IntTy;
use ahom_syntax::ast::BinOp;

/// An error is the message of a panic.
type Res = Result<Value, String>;

const GONE: &str = "this value was already moved";

fn string(v: &Value) -> Result<String, String> {
    match v {
        Value::Ref(p) => p.with(|v| v.str().to_string()).ok_or(GONE.into()),
        v => Ok(v.str().to_string()),
    }
}

/// Runs `f` on the `Vec` that a reference points to.
fn vec<T>(v: &Value, f: impl FnOnce(&mut Vec<Value>) -> T) -> Result<T, String> {
    let Value::Ref(p) = v else { unreachable!() };
    p.with(|v| match v {
        Value::Vec(vs) => Some(f(vs)),
        _ => None,
    })
    .flatten()
    .ok_or(GONE.into())
}

fn list<T>(v: &Value, f: impl FnOnce(&mut [Value]) -> T) -> Result<T, String> {
    let Value::Ref(p) = v else { unreachable!() };
    p.list(f).ok_or(GONE.into())
}

/// A reference to one item, or `None` if there is none.
fn item(v: &Value, pick: impl FnOnce(usize) -> Option<usize>) -> Result<Option<Value>, String> {
    let Value::Ref(p) = v else { unreachable!() };
    let (start, len) = p.items().ok_or(GONE)?;
    let whole = Place { view: None, ..p.clone() };
    Ok(pick(len).map(|i| Value::Ref(whole.then(Proj::Index(start + i)))))
}

fn index(v: &Value) -> usize {
    let Value::Int(i, _) = v else { unreachable!() };
    *i as u64 as usize
}

fn clone(v: &Value) -> Result<Value, String> {
    // Only the outer reference is looked through; the ones inside stay shared.
    match v {
        Value::Ref(p) => p.with(|v| v.clone()).ok_or(GONE.into()),
        v => Ok(v.clone()),
    }
}

pub fn call(b: B, mut args: Vec<Value>, program: &Program) -> Res {
    let option = |v: Option<Value>| {
        let adt = program.option as u32;
        match v {
            None => Value::Adt(adt, 0, Vec::new()),
            Some(v) => Value::Adt(adt, 1, vec![v]),
        }
    };
    let words = |vs: Vec<&str>| Value::Iter(vs.into_iter().map(|s| Value::Str(s.into())).collect());
    Ok(match b {
        B::Print | B::Println | B::Panic | B::Assert => unreachable!("handled by the caller"),
        B::Clone => clone(&args[0])?,
        B::ToString => {
            let mut s = String::new();
            text(&args[0], program, false, &mut s).ok_or(GONE)?;
            Value::String(s)
        }
        B::Wrapping(op) => {
            let (Value::Int(a, t), Value::Int(b, _)) = (&args[0], &args[1]) else { unreachable!() };
            Value::Int(ops::wrapping(op, *a, *b, *t), *t)
        }
        B::Checked(op) => {
            let (Value::Int(a, t), Value::Int(b, _)) = (&args[0], &args[1]) else { unreachable!() };
            option(ops::int(op, *a, *b, *t).map(|v| Value::Int(v, *t)))
        }
        B::Pow => {
            let (Value::Int(a, t), Value::Int(n, _)) = (&args[0], &args[1]) else { unreachable!() };
            let (mut base, mut n, mut out) = (Some(*a), *n, 1);
            let overflow = || format!("`pow` overflows `{}`", t.name());
            while n > 0 {
                if n % 2 == 1 {
                    let b = base.ok_or_else(overflow)?;
                    out = ops::int(BinOp::Mul, out, b, *t).ok_or_else(overflow)?;
                }
                n /= 2;
                // Only an error if the square is needed.
                base = base.and_then(|b| ops::int(BinOp::Mul, b, b, *t));
            }
            Value::Int(out, *t)
        }
        B::Abs => match &args[0] {
            Value::Int(v, t) if *v < 0 => match ops::int(BinOp::Sub, 0, *v, *t) {
                Some(v) => Value::Int(v, *t),
                None => return Err(format!("`abs` overflows `{}`", t.name())),
            },
            Value::Float(v) => Value::Float(v.abs()),
            v => v.clone(),
        },
        B::Min | B::Max => match (&args[0], &args[1]) {
            // A number wins over NaN.
            (Value::Float(x), Value::Float(y)) => {
                Value::Float(if b == B::Min { x.min(*y) } else { x.max(*y) })
            }
            (x, y) => {
                let less = ops::sort_order(x, y).is_le();
                if less == matches!(b, B::Min) { x.clone() } else { y.clone() }
            }
        },
        B::Sqrt | B::Floor | B::Ceil | B::Round => {
            let Value::Float(v) = args[0] else { unreachable!() };
            Value::Float(match b {
                B::Sqrt => v.sqrt(),
                B::Floor => v.floor(),
                B::Ceil => v.ceil(),
                _ => v.round(),
            })
        }
        B::IsNan => {
            let Value::Float(v) = args[0] else { unreachable!() };
            Value::Bool(v.is_nan())
        }
        B::IsAlphabetic | B::IsNumeric | B::IsWhitespace => {
            let Value::Char(c) = args[0] else { unreachable!() };
            Value::Bool(match b {
                B::IsAlphabetic => c.is_alphabetic(),
                B::IsNumeric => c.is_numeric(),
                _ => c.is_whitespace(),
            })
        }
        B::Len | B::IsEmpty => {
            let n = match &args[0] {
                Value::Str(s) => s.len(),
                Value::Ref(p) => match p.items() {
                    Some((_, n)) => n,
                    None => string(&args[0])?.len(),
                },
                _ => unreachable!(),
            };
            if b == B::Len { Value::usize(n) } else { Value::Bool(n == 0) }
        }
        B::StringNew => Value::String(String::new()),
        B::Push | B::PushStr => {
            let Value::Ref(p) = &args[0] else { unreachable!() };
            p.with(|v| match (v, &args[1]) {
                (Value::String(s), Value::Char(c)) => s.push(*c),
                (Value::String(s), t) => s.push_str(t.str()),
                _ => unreachable!(),
            })
            .ok_or(GONE)?;
            Value::unit()
        }
        B::Chars => Value::Iter(string(&args[0])?.chars().map(Value::Char).collect()),
        B::Bytes => {
            let s = string(&args[0])?;
            Value::Iter(s.bytes().map(|b| Value::Int(b as i128, IntTy::U8)).collect())
        }
        B::Lines => words(string(&args[0])?.lines().collect()),
        B::Words => words(string(&args[0])?.split_whitespace().collect()),
        B::Contains => Value::Bool(string(&args[0])?.contains(args[1].str())),
        B::StartsWith => Value::Bool(string(&args[0])?.starts_with(args[1].str())),
        B::EndsWith => Value::Bool(string(&args[0])?.ends_with(args[1].str())),
        B::Trim => Value::Str(string(&args[0])?.trim().into()),
        B::Find => option(string(&args[0])?.find(args[1].str()).map(Value::usize)),
        B::AsStr => Value::Str(string(&args[0])?.into()),
        B::VecNew => Value::Vec(Vec::new()),
        B::VecFrom => match args.remove(0) {
            Value::Array(vs) => Value::Vec(vs),
            _ => unreachable!(),
        },
        B::VecPush => {
            let v = args.pop().unwrap();
            vec(&args[0], |vs| vs.push(v))?;
            Value::unit()
        }
        B::Pop => option(vec(&args[0], |vs| vs.pop())?),
        B::Clear => {
            let Value::Ref(p) = &args[0] else { unreachable!() };
            p.with(|v| match v {
                Value::Vec(vs) => vs.clear(),
                Value::String(s) => s.clear(),
                _ => unreachable!(),
            })
            .ok_or(GONE)?;
            Value::unit()
        }
        B::Insert => {
            let v = args.pop().unwrap();
            let i = index(&args[1]);
            let len = vec(&args[0], |vs| vs.len())?;
            if i > len {
                return Err(format!("position {i} is out of bounds; the length is {len}"));
            }
            vec(&args[0], |vs| vs.insert(i, v))?;
            Value::unit()
        }
        B::Remove => {
            let i = index(&args[1]);
            let len = vec(&args[0], |vs| vs.len())?;
            if i >= len {
                return Err(format!("index {i} is out of bounds; the length is {len}"));
            }
            vec(&args[0], |vs| vs.remove(i))?
        }
        B::Truncate => {
            let n = index(&args[1]);
            vec(&args[0], |vs| vs.truncate(n))?;
            Value::unit()
        }
        B::Items => {
            let Value::Ref(p) = &args[0] else { unreachable!() };
            let (start, len) = p.items().ok_or(GONE)?;
            let whole = Place { view: None, ..p.clone() };
            let refs = (start..start + len).map(|i| Value::Ref(whole.then(Proj::Index(i))));
            Value::Iter(refs.collect())
        }
        B::Has => {
            let wanted = clone(&args[1])?;
            let found = list(&args[0], |vs| {
                vs.iter().any(|v| ops::compare(BinOp::Eq, v, &wanted) == Some(true))
            })?;
            Value::Bool(found)
        }
        B::First => option(item(&args[0], |n| (n > 0).then_some(0))?),
        B::Last => option(item(&args[0], |n| n.checked_sub(1))?),
        B::Get => {
            let i = index(&args[1]);
            option(item(&args[0], |n| (i < n).then_some(i))?)
        }
        B::Swap => {
            let (i, j) = (index(&args[1]), index(&args[2]));
            let bad = list(&args[0], |vs| {
                if i.max(j) >= vs.len() {
                    return Some(vs.len());
                }
                vs.swap(i, j);
                None
            })?;
            if let Some(len) = bad {
                return Err(format!("index {} is out of bounds; the length is {len}", i.max(j)));
            }
            Value::unit()
        }
        B::Sort => {
            // Items may refer to each other's list, so nothing stays borrowed while comparing.
            let mut vs = list(&args[0], |vs| vs.to_vec())?;
            vs.sort_by(ops::sort_order);
            list(&args[0], |old| old.clone_from_slice(&vs))?;
            Value::unit()
        }
        B::Reverse => {
            list(&args[0], |vs| vs.reverse())?;
            Value::unit()
        }
        B::ToVec => Value::Vec(list(&args[0], |vs| vs.to_vec())?),
        B::BoxNew => Value::Box(Box::new(args.remove(0))),
        B::Replace => {
            let v = args.pop().unwrap();
            let Value::Ref(p) = &args[0] else { unreachable!() };
            p.with(|old| std::mem::replace(old, v)).ok_or(GONE)?
        }
        B::Enumerate => {
            let Value::Iter(vs) = args.remove(0) else { unreachable!() };
            let pairs = vs.into_iter().enumerate();
            Value::Iter(pairs.map(|(i, v)| Value::Tuple(vec![Value::usize(i), v])).collect())
        }
        B::Rev => {
            let Value::Iter(mut vs) = args.remove(0) else { unreachable!() };
            vs.reverse();
            Value::Iter(vs)
        }
        B::IntMax(t) => Value::Int(t.max() as i128, t),
        B::IntMin(t) => Value::Int(t.min(), t),
    })
}
