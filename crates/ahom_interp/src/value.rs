use ahom_check::tir::{Program, Shape};
use ahom_check::ty::IntTy;
use std::cell::RefCell;
use std::fmt::Write;
use std::rc::Rc;

type End = Option<(i128, IntTy)>;

#[derive(Clone, Debug)]
pub enum Value {
    /// A `u128` keeps its bits.
    Int(i128, IntTy),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(Rc<str>),
    String(String),
    Tuple(Vec<Value>),
    Array(Vec<Value>),
    Vec(Vec<Value>),
    /// The type, the variant and the fields.
    Adt(u32, u32, Vec<Value>),
    Box(Box<Value>),
    Ref(Place),
    /// Start, end, and whether the end is included.
    Range(Rc<(End, End, bool)>),
    Iter(Vec<Value>),
    /// What is left where a value was moved away.
    Moved,
}

impl Value {
    pub fn unit() -> Value {
        Value::Tuple(Vec::new())
    }

    pub fn bool(&self) -> bool {
        matches!(self, Value::Bool(true))
    }

    pub fn str(&self) -> &str {
        match self {
            Value::Str(s) => s,
            Value::String(s) => s,
            _ => unreachable!("not text"),
        }
    }

    pub fn usize(n: usize) -> Value {
        Value::Int(n as i128, IntTy::Usize)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Proj {
    Field(usize),
    Index(usize),
    Unbox,
}

/// A variable, and the way from it to one of its parts.
#[derive(Clone, Debug)]
pub struct Place {
    pub root: Rc<RefCell<Value>>,
    pub path: Vec<Proj>,
    /// For a slice: its first item and its length.
    pub view: Option<(usize, usize)>,
}

impl Place {
    pub fn new(v: Value) -> Place {
        Place { root: Rc::new(RefCell::new(v)), path: Vec::new(), view: None }
    }

    pub fn then(&self, p: Proj) -> Place {
        let mut path = Vec::with_capacity(self.path.len() + 1);
        path.extend_from_slice(&self.path);
        path.push(p);
        Place { root: self.root.clone(), path, view: None }
    }

    /// `None` if the path no longer leads anywhere.
    pub fn with<T>(&self, f: impl FnOnce(&mut Value) -> T) -> Option<T> {
        let mut root = self.root.borrow_mut();
        let mut v = &mut *root;
        for p in &self.path {
            v = match (p, v) {
                (Proj::Field(i), Value::Tuple(vs) | Value::Adt(_, _, vs)) => vs.get_mut(*i)?,
                (Proj::Index(i), Value::Vec(vs) | Value::Array(vs)) => vs.get_mut(*i)?,
                (Proj::Unbox, Value::Box(v)) => v,
                _ => return None,
            };
        }
        Some(f(v))
    }

    pub fn set(&self, new: Value) -> Option<()> {
        // The old value is dropped after the borrow ends.
        let _old = self.with(|v| std::mem::replace(v, new))?;
        Some(())
    }

    /// The first position and the length of the list here.
    pub fn items(&self) -> Option<(usize, usize)> {
        if let Some(view) = self.view {
            return Some(view);
        }
        self.with(|v| match v {
            Value::Vec(vs) | Value::Array(vs) => Some((0, vs.len())),
            _ => None,
        })?
    }

    /// Runs `f` on the items of the list here.
    pub fn list<T>(&self, f: impl FnOnce(&mut [Value]) -> T) -> Option<T> {
        let (start, len) = self.items()?;
        self.with(|v| match v {
            Value::Vec(vs) | Value::Array(vs) => Some(f(vs.get_mut(start..start + len)?)),
            _ => None,
        })?
    }
}

/// Appends a value's text. `None` means that part of it was moved away.
pub fn text(v: &Value, program: &Program, debug: bool, out: &mut String) -> Option<()> {
    let list = |vs: &[Value], out: &mut String| {
        for (i, v) in vs.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            text(v, program, true, out)?;
        }
        Some(())
    };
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
            list(vs, out)?;
            out.push_str(if vs.len() == 1 { ",)" } else { ")" });
        }
        Value::Array(vs) | Value::Vec(vs) | Value::Iter(vs) => {
            out.push('[');
            list(vs, out)?;
            out.push(']');
        }
        Value::Adt(adt, variant, vs) => {
            let v = &program.adts[*adt as usize].variants[*variant as usize];
            out.push_str(&v.name);
            match v.shape {
                Shape::Unit => {}
                Shape::Tuple => {
                    out.push('(');
                    list(vs, out)?;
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
                        text(v, program, true, out)?;
                    }
                    out.push_str(" }");
                }
            }
        }
        Value::Box(v) => text(v, program, debug, out)?,
        Value::Ref(p) if p.view.is_some() => {
            let items = p.list(|vs| vs.to_vec())?;
            out.push('[');
            list(&items, out)?;
            out.push(']');
        }
        Value::Ref(p) => {
            let v = p.with(|v| v.clone())?;
            text(&v, program, debug, out)?;
        }
        Value::Range(r) => {
            if let Some((v, t)) = r.0 {
                text(&Value::Int(v, t), program, debug, out)?;
            }
            out.push_str(if r.2 { "..=" } else { ".." });
            if let Some((v, t)) = r.1 {
                text(&Value::Int(v, t), program, debug, out)?;
            }
        }
        Value::Moved => return None,
    }
    Some(())
}
