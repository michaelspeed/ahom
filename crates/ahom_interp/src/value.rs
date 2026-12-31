use ahom_check::ty::IntTy;
use std::cell::RefCell;
use std::collections::VecDeque;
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
    Iter(VecDeque<Value>),
    Fn(usize),
    /// Its code, and the variables it uses, by their number there. Those that it only borrows are
    /// shared with the place where it was made.
    Closure(usize, Rc<Vec<(usize, Slot)>>),
    /// A `Box<dyn Trait>`: the box and its table.
    Dyn(Box<Value>, usize),
    /// What is left where a value was moved away.
    Moved,
}

pub type Slot = Rc<RefCell<Value>>;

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

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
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
    pub view: Option<View>,
}

#[derive(Clone, Copy, Debug)]
pub enum View {
    /// Part of a list: its first item and its length.
    Part(usize, usize),
    /// The value as a `dyn Trait`, with its table.
    Dyn(usize),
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
                (Proj::Unbox, Value::Dyn(v, _)) => match &mut **v {
                    Value::Box(v) => v,
                    _ => return None,
                },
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
        if let Some(View::Part(start, len)) = self.view {
            return Some((start, len));
        }
        self.with(|v| match v {
            Value::Vec(vs) | Value::Array(vs) => Some((0, vs.len())),
            _ => None,
        })?
    }

    /// How many items are left if an iterator is here.
    pub fn iter_len(&self) -> Option<usize> {
        self.with(|v| match v {
            Value::Iter(vs) => Some(vs.len()),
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
