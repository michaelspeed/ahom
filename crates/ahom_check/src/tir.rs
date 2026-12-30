//! The typed tree that checking produces. Names are resolved, and every borrow, dereference and
//! conversion that the source leaves out is explicit.

use crate::ty::{AdtId, Cap, IntTy, Ty};
use ahom_syntax::Span;
pub use ahom_syntax::ast::{BinOp, UnOp};

pub type FnId = usize;
pub type ConstId = usize;
pub type LocalId = usize;
pub type LoopId = usize;

pub struct Program {
    pub adts: Vec<Adt>,
    pub fns: Vec<Fn>,
    pub consts: Vec<Body>,
    pub main: FnId,
    /// Built-in operations return these.
    pub option: AdtId,
}

pub struct Adt {
    pub name: String,
    pub is_enum: bool,
    pub generics: usize,
    pub caps: Vec<Cap>,
    pub variants: Vec<Variant>,
}

pub struct Variant {
    pub name: String,
    pub shape: Shape,
    pub fields: Vec<(String, Ty)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Unit,
    Tuple,
    Named,
}

pub struct Fn {
    pub name: String,
    pub params: Vec<Pat>,
    pub body: Body,
}

pub struct Body {
    pub locals: usize,
    pub expr: Expr,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
    pub span: Span,
    /// For a place that is read: the value leaves the place instead of being copied.
    pub moves: bool,
}

#[derive(Clone, Debug)]
pub enum TextPart {
    Text(String),
    Value { expr: Expr, debug: bool },
}

#[derive(Clone, Debug)]
pub struct Base {
    pub expr: Box<Expr>,
    /// The fields taken from it, and whether each one is moved.
    pub fields: Vec<(usize, Ty, bool)>,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    /// The bits of a `u128` are kept as they are.
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
    Text(Vec<TextPart>),
    Const(ConstId),
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    Repeat(Box<Expr>, u64),
    /// Fields are in the order they were written, each with its position.
    Adt {
        adt: AdtId,
        variant: usize,
        fields: Vec<(usize, Expr)>,
        base: Option<Base>,
    },
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    /// The value is computed before the place.
    Assign(Option<BinOp>, Box<Expr>, Box<Expr>),
    Range {
        lo: Option<Box<Expr>>,
        hi: Option<Box<Expr>>,
        inclusive: bool,
    },
    Cast(Box<Expr>),
    Call(FnId, Vec<Expr>),
    Builtin(Builtin, Vec<Expr>),
    // Places
    Local(LocalId),
    Field(Box<Expr>, usize),
    Index(Box<Expr>, Box<Expr>),
    /// Part of a sequence or string, picked by a range.
    Slice(Box<Expr>, Box<Expr>),
    Deref(Box<Expr>),
    // End of places
    Ref(bool, Box<Expr>),
    /// `&Vec<T>` or `&[T; N]` to `&[T]`, or `&String` to `&str`.
    Unsize(Box<Expr>),
    Block(Vec<Stmt>, Option<Box<Expr>>),
    /// Tests a pattern, and binds its names when it matches.
    Let(Pat, Box<Expr>),
    If(Box<Expr>, Box<Expr>, Option<Box<Expr>>),
    Match(Box<Expr>, Vec<Arm>),
    Loop(LoopId, Box<Expr>),
    While(LoopId, Box<Expr>, Box<Expr>),
    For {
        id: LoopId,
        pat: Pat,
        iter: Box<Expr>,
        body: Box<Expr>,
    },
    Break(LoopId, Option<Box<Expr>>),
    Continue(LoopId),
    Return(Option<Box<Expr>>),
    Error,
}

impl ExprKind {
    pub fn is_place(&self) -> bool {
        matches!(
            self,
            ExprKind::Local(_)
                | ExprKind::Field(..)
                | ExprKind::Index(..)
                | ExprKind::Slice(..)
                | ExprKind::Deref(_)
        )
    }
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let { pat: Pat, init: Expr, els: Option<Expr> },
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Expr,
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Bind {
    Copy,
    Move,
    Ref(bool),
}

#[derive(Clone, PartialEq, Debug)]
pub enum Lit {
    Int(i128),
    Float(f64),
    Bool(bool),
    Char(char),
    Str(String),
}

#[derive(Clone, Debug)]
pub enum PatKind {
    Wild,
    Bind(LocalId, Bind, Option<Box<Pat>>),
    Lit(Lit),
    Range(Lit, Lit, bool),
    /// Looks through a reference.
    Deref(Box<Pat>),
    Tuple(Vec<Pat>),
    Variant(AdtId, usize, Vec<Pat>),
    /// Patterns for the first items, and for the last ones if anything may stand between.
    Slice(Vec<Pat>, Option<(Option<Box<Pat>>, Vec<Pat>)>),
    Or(Vec<Pat>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Builtin {
    Print,
    Println,
    Panic,
    Assert,
    Clone,
    ToString,
    Wrapping(BinOp),
    Checked(BinOp),
    Pow,
    Abs,
    Min,
    Max,
    Sqrt,
    Floor,
    Ceil,
    Round,
    IsNan,
    IsAlphabetic,
    IsNumeric,
    IsWhitespace,
    Len,
    IsEmpty,
    StringNew,
    Push,
    PushStr,
    Chars,
    Bytes,
    Lines,
    Words,
    Contains,
    StartsWith,
    EndsWith,
    Trim,
    Find,
    AsStr,
    VecNew,
    VecFrom,
    VecPush,
    Pop,
    Clear,
    Insert,
    Remove,
    Truncate,
    Items,
    Has,
    First,
    Last,
    Get,
    Swap,
    Sort,
    Reverse,
    ToVec,
    BoxNew,
    /// Puts a value where a reference points and returns the old one.
    Replace,
    Enumerate,
    Rev,
    /// The largest or smallest value of an integer type.
    IntMax(IntTy),
    IntMin(IntTy),
}
