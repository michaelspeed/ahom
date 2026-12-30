#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum IntTy {
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
}

impl IntTy {
    pub const ALL: [(&'static str, IntTy); 12] = [
        ("i8", IntTy::I8),
        ("i16", IntTy::I16),
        ("i32", IntTy::I32),
        ("i64", IntTy::I64),
        ("i128", IntTy::I128),
        ("isize", IntTy::Isize),
        ("u8", IntTy::U8),
        ("u16", IntTy::U16),
        ("u32", IntTy::U32),
        ("u64", IntTy::U64),
        ("u128", IntTy::U128),
        ("usize", IntTy::Usize),
    ];

    pub fn name(self) -> &'static str {
        Self::ALL.iter().find(|(_, t)| *t == self).unwrap().0
    }

    pub fn from_name(name: &str) -> Option<IntTy> {
        Self::ALL.iter().find(|(n, _)| *n == name).map(|(_, t)| *t)
    }

    pub fn bits(self) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::I64 | IntTy::U64 | IntTy::Isize | IntTy::Usize => 64,
            IntTy::I128 | IntTy::U128 => 128,
        }
    }

    pub fn signed(self) -> bool {
        matches!(
            self,
            IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128 | IntTy::Isize
        )
    }

    /// The largest value.
    pub fn max(self) -> u128 {
        let bits = if self.signed() { self.bits() - 1 } else { self.bits() };
        u128::MAX >> (128 - bits)
    }

    /// The smallest value.
    pub fn min(self) -> i128 {
        if self.signed() { i128::MIN >> (128 - self.bits()) } else { 0 }
    }
}

pub type AdtId = usize;

#[derive(Clone, PartialEq, Debug)]
pub enum Ty {
    Int(IntTy),
    /// `f32` if set to 32, else `f64`.
    Float(u8),
    Bool,
    Char,
    Str,
    String,
    Never,
    Tuple(Vec<Ty>),
    Array(Box<Ty>, u64),
    Slice(Box<Ty>),
    Vec(Box<Ty>),
    Box(Box<Ty>),
    Range(Box<Ty>),
    /// What `chars()`, `iter()` and the like return. It gets a real name along with traits.
    Iter(Box<Ty>),
    Ref(bool, Box<Ty>),
    /// A struct or an enum.
    Adt(AdtId, Vec<Ty>),
    Param(usize, String),
    /// A type that inference has not found yet.
    Infer(usize),
    /// Follows a reported error, and fits everywhere so that it causes no more of them.
    Error,
}

impl Ty {
    pub fn unit() -> Ty {
        Ty::Tuple(Vec::new())
    }

    pub fn str_ref() -> Ty {
        Ty::Ref(false, Box::new(Ty::Str))
    }

    pub fn shared(self) -> Ty {
        Ty::Ref(false, Box::new(self))
    }

    pub fn is_unit(&self) -> bool {
        matches!(self, Ty::Tuple(ts) if ts.is_empty())
    }

    pub fn map(&self, f: &mut impl FnMut(&Ty) -> Option<Ty>) -> Ty {
        if let Some(t) = f(self) {
            return t;
        }
        let mut one = |t: &Ty| Box::new(t.map(f));
        match self {
            Ty::Array(t, n) => Ty::Array(one(t), *n),
            Ty::Slice(t) => Ty::Slice(one(t)),
            Ty::Vec(t) => Ty::Vec(one(t)),
            Ty::Box(t) => Ty::Box(one(t)),
            Ty::Range(t) => Ty::Range(one(t)),
            Ty::Iter(t) => Ty::Iter(one(t)),
            Ty::Ref(m, t) => Ty::Ref(*m, one(t)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.map(f)).collect()),
            Ty::Adt(id, ts) => Ty::Adt(*id, ts.iter().map(|t| t.map(f)).collect()),
            _ => self.clone(),
        }
    }

    /// Replaces type parameters by position.
    pub fn subst(&self, args: &[Ty]) -> Ty {
        self.map(&mut |t| match t {
            Ty::Param(i, _) => args.get(*i).cloned(),
            _ => None,
        })
    }
}

/// What a type can do.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cap {
    Copy,
    Clone,
    Eq,
    Ord,
    Debug,
    /// Has a text form for `"{x}"`.
    Display,
}

impl Cap {
    pub const DERIVES: [(&'static str, Cap); 5] = [
        ("Copy", Cap::Copy),
        ("Clone", Cap::Clone),
        ("Eq", Cap::Eq),
        ("Ord", Cap::Ord),
        ("Debug", Cap::Debug),
    ];

    pub fn name(self) -> &'static str {
        Self::DERIVES.iter().find(|(_, c)| *c == self).map_or("Display", |(n, _)| n)
    }
}
