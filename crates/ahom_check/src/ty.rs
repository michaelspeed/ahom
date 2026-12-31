use ahom_syntax::ast::BinOp;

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
pub type TraitId = usize;

/// A trait with its arguments, leaving out the type that implements it.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TraitRef {
    pub id: TraitId,
    pub args: Vec<Ty>,
}

/// `ty: Trait<args, Name = Type>`.
#[derive(Clone, PartialEq, Debug)]
pub struct Pred {
    pub ty: Ty,
    pub tr: TraitRef,
    pub assoc: Vec<(String, Ty)>,
}

impl Pred {
    pub fn subst(&self, args: &[Ty]) -> Pred {
        Pred {
            ty: self.ty.subst(args),
            tr: self.tr.subst(args),
            assoc: self.assoc.iter().map(|(n, t)| (n.clone(), t.subst(args))).collect(),
        }
    }
}

impl TraitRef {
    pub fn subst(&self, args: &[Ty]) -> TraitRef {
        TraitRef { id: self.id, args: self.args.iter().map(|t| t.subst(args)).collect() }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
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
    /// The length is `Num`, or a constant parameter.
    Array(Box<Ty>, Box<Ty>),
    /// What stands for a constant parameter.
    Num(i128),
    Slice(Box<Ty>),
    Vec(Box<Ty>),
    Box(Box<Ty>),
    Range(Box<Ty>),
    /// `Items<T>`: what `chars()`, `iter()` and the like return.
    Iter(Box<Ty>),
    Ref(bool, Box<Ty>),
    /// `*mut T` or `*const T`.
    Ptr(bool, Box<Ty>),
    /// A struct or an enum.
    Adt(AdtId, Vec<Ty>),
    Param(usize, String),
    /// A pointer to a function.
    Fn(Vec<Ty>, Box<Ty>),
    /// Each closure has a type of its own. The arguments are the type parameters around it.
    Closure(usize, Vec<Ty>),
    /// What a function returns as `impl Trait`. Only the function itself knows more.
    Opaque(usize, Vec<Ty>),
    /// `dyn Trait<args, Name = Type>`.
    Dyn(TraitRef, Vec<(String, Ty)>),
    /// `<T as Trait>::Name`, where `T` is not known well enough to say more.
    Assoc(Box<Ty>, TraitRef, String),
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

    pub fn array(of: Ty, len: u64) -> Ty {
        Ty::Array(Box::new(of), Box::new(Ty::Num(len as i128)))
    }

    /// The length of an array that is known.
    pub fn len(&self) -> Option<u64> {
        match self {
            Ty::Num(n) => u64::try_from(*n).ok(),
            Ty::Array(_, n) => n.len(),
            _ => None,
        }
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
            Ty::Array(t, n) => {
                let t = one(t);
                Ty::Array(t, Box::new(n.map(f)))
            }
            Ty::Slice(t) => Ty::Slice(one(t)),
            Ty::Vec(t) => Ty::Vec(one(t)),
            Ty::Box(t) => Ty::Box(one(t)),
            Ty::Range(t) => Ty::Range(one(t)),
            Ty::Iter(t) => Ty::Iter(one(t)),
            Ty::Ref(m, t) => Ty::Ref(*m, one(t)),
            Ty::Ptr(m, t) => Ty::Ptr(*m, one(t)),
            Ty::Tuple(ts) => Ty::Tuple(ts.iter().map(|t| t.map(f)).collect()),
            Ty::Adt(id, ts) => Ty::Adt(*id, ts.iter().map(|t| t.map(f)).collect()),
            Ty::Closure(id, ts) => Ty::Closure(*id, ts.iter().map(|t| t.map(f)).collect()),
            Ty::Opaque(id, ts) => Ty::Opaque(*id, ts.iter().map(|t| t.map(f)).collect()),
            Ty::Fn(ps, r) => {
                let ps = ps.iter().map(|t| t.map(f)).collect();
                Ty::Fn(ps, Box::new(r.map(f)))
            }
            Ty::Dyn(tr, assoc) => {
                let args = tr.args.iter().map(|t| t.map(f)).collect();
                let assoc = assoc.iter().map(|(n, t)| (n.clone(), t.map(f))).collect();
                Ty::Dyn(TraitRef { id: tr.id, args }, assoc)
            }
            Ty::Assoc(t, tr, name) => {
                let t = Box::new(t.map(f));
                let args = tr.args.iter().map(|t| t.map(f)).collect();
                Ty::Assoc(t, TraitRef { id: tr.id, args }, name.clone())
            }
            _ => self.clone(),
        }
    }

    /// Whether a type parameter is part of it.
    pub fn is_generic(&self) -> bool {
        self.any(|t| matches!(t, Ty::Param(..)))
    }

    /// Whether `f` holds for some part.
    pub fn any(&self, f: impl Fn(&Ty) -> bool) -> bool {
        let mut found = false;
        self.map(&mut |t| {
            found |= f(t);
            None
        });
        found
    }

    pub fn is_open(&self) -> bool {
        self.any(|t| matches!(t, Ty::Infer(_)))
    }

    /// Replaces type parameters by position.
    pub fn subst(&self, args: &[Ty]) -> Ty {
        self.map(&mut |t| match t {
            Ty::Param(i, _) => args.get(*i).cloned(),
            _ => None,
        })
    }
}

/// The traits that the compiler knows, at the positions where the prelude declares them. Types get
/// these by `derive`, by an `impl`, or because they are built in.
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
    pub const ALL: [(&'static str, Cap); 6] = [
        ("Copy", Cap::Copy),
        ("Clone", Cap::Clone),
        ("Eq", Cap::Eq),
        ("Ord", Cap::Ord),
        ("Debug", Cap::Debug),
        ("Display", Cap::Display),
    ];

    /// The ones that `derive` accepts.
    pub const DERIVES: &'static [(&'static str, Cap)] = &Self::ALL.split_at(5).0;

    pub fn name(self) -> &'static str {
        Self::ALL[self as usize].0
    }

    pub fn of(id: TraitId) -> Option<Cap> {
        Self::ALL.get(id).map(|c| c.1)
    }

    pub fn tr(self) -> TraitRef {
        TraitRef { id: self as usize, args: Vec::new() }
    }
}

/// The operator traits, which the prelude declares right after the ones in `Cap`.
pub const OPS: [(BinOp, &str); 10] = [
    (BinOp::Add, "Add"),
    (BinOp::Sub, "Sub"),
    (BinOp::Mul, "Mul"),
    (BinOp::Div, "Div"),
    (BinOp::Rem, "Rem"),
    (BinOp::BitAnd, "BitAnd"),
    (BinOp::BitOr, "BitOr"),
    (BinOp::BitXor, "BitXor"),
    (BinOp::Shl, "Shl"),
    (BinOp::Shr, "Shr"),
];
pub const NEG: TraitId = Cap::ALL.len() + OPS.len();
pub const NOT: TraitId = NEG + 1;

/// `Fn`, `FnMut` and `FnOnce`. Their argument is a tuple of the parameters.
pub const FN: TraitId = NOT + 1;
pub const FN_MUT: TraitId = FN + 1;
pub const FN_ONCE: TraitId = FN + 2;
pub const ITERATOR: TraitId = FN + 3;
pub const DROP: TraitId = FN + 4;
pub const INTO_ITERATOR: TraitId = FN + 5;

/// The trait behind an arithmetic operator.
pub fn op_trait(op: BinOp) -> TraitId {
    Cap::ALL.len() + OPS.iter().position(|(o, _)| *o == op).expect("an arithmetic operator")
}

pub fn trait_op(id: TraitId) -> Option<BinOp> {
    OPS.get(id.checked_sub(Cap::ALL.len())?).map(|o| o.0)
}

/// Where the methods of a type are kept: its own number, or one for each kind of type that the
/// compiler knows. `std` adds methods to those.
pub fn home(ty: &Ty) -> Option<usize> {
    let kind = match ty {
        Ty::Adt(id, _) => return Some(*id),
        Ty::Str => 1,
        Ty::String => 2,
        Ty::Vec(_) => 3,
        Ty::Slice(_) => 4,
        Ty::Int(_) => 5,
        Ty::Float(_) => 6,
        Ty::Char => 7,
        Ty::Bool => 8,
        Ty::Array(..) => 9,
        Ty::Range(_) => 10,
        _ => return None,
    };
    Some(usize::MAX - kind)
}
