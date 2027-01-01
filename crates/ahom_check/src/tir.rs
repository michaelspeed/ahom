//! The typed tree that checking produces. Names are resolved, and every borrow, dereference and
//! conversion that the source leaves out is explicit.

use crate::ty::{AdtId, Cap, IntTy, Ty};
use ahom_syntax::Span;
pub use ahom_syntax::ast::{BinOp, UnOp};

pub type FnId = usize;
pub type ConstId = usize;
pub type LocalId = usize;
pub type LoopId = usize;

#[derive(Debug)]
pub struct Program {
    pub adts: Vec<Adt>,
    pub fns: Vec<Fn>,
    pub consts: Vec<Body>,
    pub closures: Vec<ClosureCode>,
    /// The functions behind each `dyn Trait`, for each type used as one.
    pub tables: Vec<Vec<FnId>>,
    pub examples: Vec<Example>,
    pub subjects: Vec<Subject>,
    /// What `ahom_verify` has to prove.
    pub proofs: Vec<Proof>,
    /// What a native program is linked with.
    pub libraries: Vec<Library>,
    /// Whether it uses raw pointers or functions of C, which the interpreter cannot do.
    pub native: bool,
    pub main: FnId,
}

#[derive(Clone, PartialEq, Debug)]
pub struct Library {
    pub name: String,
    /// One of the frameworks of macOS.
    pub framework: bool,
}

#[derive(Debug)]
pub struct Adt {
    pub name: String,
    pub is_enum: bool,
    pub generics: usize,
    pub caps: Vec<Cap>,
    /// Functions from an `impl` of the traits in `Cap`, by their position there.
    pub glue: [Option<FnId>; 6],
    /// Runs when a value ends.
    pub destructor: Option<FnId>,
    pub variants: Vec<Variant>,
    pub invariant: Option<Contract>,
    /// A type of `std` with private fields, which nobody can fill in from outside.
    pub closed: bool,
}

#[derive(Debug)]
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

#[derive(Clone, Debug)]
pub struct Fn {
    pub name: String,
    pub params: Vec<Pat>,
    pub body: Body,
    /// What `old(..)` in the contracts of loops stands for, computed at the start.
    pub olds: Vec<(LocalId, Expr)>,
    /// Its own contract, after the one of the trait that it implements.
    pub contracts: Vec<Contract>,
    /// The struct with invariants that its `impl` belongs to.
    pub own: Option<AdtId>,
    /// The parameters that are `&mut` references to that struct.
    pub keeps: Vec<usize>,
    /// The name that C knows it by. Then `body` holds nothing.
    pub foreign: Option<String>,
    /// The name by which C can call it.
    pub export: Option<String>,
    /// Whether it belongs to `std`.
    pub std: bool,
    /// Whether it comes with the names that every program has.
    pub prelude: bool,
    pub marks: Marks,
}

/// The attributes of a function that ask for a proof.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Marks {
    pub verified: bool,
    /// It also comes to an end, which includes `verified`.
    pub total: bool,
}

#[derive(Clone, Debug)]
pub struct Proof {
    /// `None` if no types are known that its type parameters allow.
    pub id: Option<FnId>,
    pub name: String,
    pub span: Span,
    pub marks: Marks,
    /// Its parameters, as they are written.
    pub names: Vec<String>,
    /// The type arguments that it is proved for, as text. Empty if it has no type parameters.
    pub args: String,
}

#[derive(Clone, Debug)]
pub struct Body {
    pub locals: usize,
    /// The type it was declared with. The one of `expr` may be `!`.
    pub ty: Ty,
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
    Const(ConstId, Vec<Ty>),
    /// A reference to the one value of a `static`.
    Static(ConstId),
    Tuple(Vec<Expr>),
    Array(Vec<Expr>),
    /// The type says how often.
    Repeat(Box<Expr>),
    /// The value of a constant parameter. It is a number once `mono` has run.
    Param(usize),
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
    /// The type arguments are gone once `mono` has run, and so are calls of trait functions.
    Call(FnId, Vec<Ty>, Vec<Expr>),
    Builtin(Builtin, Vec<Expr>),
    /// A function as a value.
    FnValue(FnId, Vec<Ty>),
    /// Calls a value: a function pointer, a closure, or a reference to either.
    CallValue(Box<Expr>, Vec<Expr>),
    /// Calls entry `slot` of the table that belongs to the first argument, a `&dyn Trait`.
    CallDyn(usize, Vec<Expr>),
    /// The code is there until `mono` moves it to `Program::closures`.
    Closure {
        id: usize,
        captures: Vec<Capture>,
        code: Option<Box<ClosureCode>>,
    },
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
    /// Makes a `&dyn Trait` or `Box<dyn Trait>`, with a table from `Program::tables`.
    ToDyn(Box<Expr>, usize),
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
    /// Starts counting the turns of a loop that has a `decreases`.
    LoopStart(LocalId),
    LoopCheck(Box<LoopCheck>),
    Assert(Box<Clause>),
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

/// A condition that is checked while running, with what its message needs.
#[derive(Clone, Debug)]
pub struct Clause {
    pub expr: Expr,
    /// As it was written.
    pub text: String,
    /// The variables that belong to it.
    pub locals: std::ops::Range<LocalId>,
    /// It only looks at values. Reading one copies it, whatever its type is.
    pub pure: bool,
    /// For a refined type: its name, and what the value is called.
    pub refined: Option<(String, String)>,
    /// Places whose values help to see why it is false.
    pub shown: Vec<(String, Expr)>,
}

/// An `example` clause or a `test` block.
#[derive(Clone, Debug)]
pub struct Example {
    pub name: String,
    pub span: Span,
    pub locals: usize,
    /// For an `example`: what has to be true.
    pub clause: Option<Clause>,
    pub body: Option<Expr>,
    /// Values that a test asks for.
    pub params: Vec<Pat>,
    /// It runs in every order that its tasks can have.
    pub orders: bool,
    /// Whether `ahom bench` measures it.
    pub bench: bool,
    pub names: Vec<String>,
}

/// A function with a contract, which `ahom test` can call with made-up arguments.
#[derive(Clone, Debug)]
pub struct Subject {
    pub id: FnId,
    pub names: Vec<String>,
}

/// Checked before each turn of a loop.
#[derive(Clone, Debug)]
pub struct LoopCheck {
    pub invariants: Vec<Clause>,
    pub decreases: Option<Clause>,
    /// Holds what `decreases` gave in the turn before.
    pub last: LocalId,
}

/// The contract of a function, or the invariants of a struct, whose only parameter is `&self`. It
/// has its own variables, and its parameters keep the values from the start of the call.
#[derive(Clone, Debug)]
pub struct Contract {
    pub name: String,
    pub params: Vec<Pat>,
    pub locals: usize,
    pub requires: Vec<Clause>,
    pub olds: Vec<(LocalId, Expr)>,
    pub result: Option<LocalId>,
    pub ensures: Vec<Clause>,
    pub modifies: Option<Modifies>,
    pub decreases: Option<Clause>,
}

#[derive(Clone, Debug)]
pub struct Modifies {
    pub span: Span,
    pub places: Vec<Expr>,
    /// Every `&mut` parameter: its position and its name.
    pub params: Vec<(usize, String)>,
}

impl Clause {
    pub fn exprs(&mut self) -> impl Iterator<Item = &mut Expr> {
        std::iter::once(&mut self.expr).chain(self.shown.iter_mut().map(|s| &mut s.1))
    }
}

impl Contract {
    pub fn exprs(&mut self) -> Vec<&mut Expr> {
        let mut out: Vec<&mut Expr> = Vec::new();
        for c in self.requires.iter_mut().chain(&mut self.ensures).chain(&mut self.decreases) {
            out.extend(c.exprs());
        }
        out.extend(self.olds.iter_mut().map(|o| &mut o.1));
        out.extend(self.modifies.iter_mut().flat_map(|m| &mut m.places));
        out
    }
}

/// How a call uses the closure or function that it calls.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum FnKind {
    Fn,
    Mut,
    Once,
}

#[derive(Clone, Debug)]
pub struct Capture {
    /// The variable, by its number outside. The closure's code uses the same number.
    pub local: LocalId,
    pub how: Bind,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ClosureCode {
    pub params: Vec<Pat>,
    /// Known once `mono` has run, like the types of its variables.
    pub ret: Ty,
    pub body: Expr,
    /// The variables that belong to the closure are the ones in this range.
    pub locals: std::ops::Range<LocalId>,
    /// Given by `move`: takes every captured variable by value.
    pub takes: bool,
    pub kind: FnKind,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    Let {
        pat: Pat,
        init: Expr,
        els: Option<Expr>,
    },
    /// A `let` without a value.
    Declare {
        local: LocalId,
        mutable: bool,
        span: Span,
    },
    Expr(Expr),
    /// Code that runs when the block is left. It and `RunDefers` are gone after `fail::expand`.
    Defer(usize, Expr),
    /// Such code, in the order it runs.
    RunDefers(Vec<usize>),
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
    Eprint,
    /// What `std` needs: reads a number, checks that bytes are text, and mixes a text into a hash.
    HostFloat,
    HostText,
    /// Takes the last number out of a range.
    HostBack,
    HostHash,
    /// A number that is another one each time that a native program runs.
    HostSeed,
    /// The bits of a number as another kind of number: the low ones if there is less room.
    HostBits,
    /// Ends the value that a raw pointer leads to.
    HostEnd,
    /// How large the value is that a raw pointer leads to.
    HostSize,
    /// Whether this runs as machine code, where the library can work on the memory itself.
    HostNative,
    /// Whether a type is a number. The answer takes its place before a program is run.
    HostNumber,
    /// What a range has: start, end, whether there is a start and an end, and whether the end is
    /// included.
    HostEnds,
    Panic,
    /// Turned into its own expression as soon as it is called.
    Assert,
    /// Whether a function holds for every item, or for one.
    ForAll,
    Exists,
    Clone,
    ToString,
    Wrapping(BinOp),
    Checked(BinOp),
    Pow,
    Abs,
    /// Compares two references, and gives an `Ordering`.
    Cmp,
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
    Reserve,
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
    /// Before and after a call of a layer: other tasks wait. They do nothing where none exist.
    Enter,
    Leave,
    /// Puts a value where a reference points and returns the old one.
    Replace,
    /// The next item of an iterator or range that the compiler knows.
    Next,
    /// The items of a `Vec` by value, or as `&mut`.
    IntoItems,
    ItemsMut,
    Rev,
    /// The largest or smallest value of an integer type.
    IntMax(IntTy),
    IntMin(IntTy),
    /// The rest exists only in native programs. This one is about the type of its operand.
    SizeOf,
    /// The address of the first item, or of the first byte of a text.
    AsPtr,
    IsNull,
    /// Moves a pointer by a number of values.
    PtrAdd,
    PtrRead,
    /// Does not look at the value that was there.
    PtrWrite,
}

impl Builtin {
    /// Whether only `std` may use it.
    pub fn is_host(self) -> bool {
        use Builtin::*;
        matches!(
            self,
            Print
                | Eprint
                | HostFloat
                | HostBack
                | HostText
                | HostHash
                | HostSeed
                | HostBits
                | HostEnd
                | HostSize
                | HostNative
                | HostNumber
                | HostEnds
        )
    }

    pub fn only_native(self) -> bool {
        use Builtin::*;
        matches!(self, SizeOf | AsPtr | IsNull | PtrAdd | PtrRead | PtrWrite | HostEnd | HostSize)
    }
}

impl Expr {
    /// The expressions directly inside this one, in the order they are evaluated.
    pub fn children(&mut self) -> Vec<&mut Expr> {
        use ExprKind::*;
        match &mut self.kind {
            Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Const(..) | Static(_) | Param(_)
            | FnValue(..) | Local(_) | LoopStart(_) | Continue(_) | Error => Vec::new(),
            Assert(c) => c.exprs().collect(),
            LoopCheck(c) => {
                c.invariants.iter_mut().chain(&mut c.decreases).flat_map(|c| c.exprs()).collect()
            }
            Closure { code, .. } => code.iter_mut().map(|c| &mut c.body).collect(),
            CallValue(f, es) => std::iter::once(&mut **f).chain(es).collect(),
            Text(parts) => parts
                .iter_mut()
                .filter_map(|p| match p {
                    TextPart::Value { expr, .. } => Some(expr),
                    TextPart::Text(_) => None,
                })
                .collect(),
            Tuple(es) | Array(es) | Call(_, _, es) | Builtin(_, es) | CallDyn(_, es) => {
                es.iter_mut().collect()
            }
            Adt { fields, base, .. } => {
                let base = base.iter_mut().map(|b| &mut *b.expr);
                fields.iter_mut().map(|f| &mut f.1).chain(base).collect()
            }
            Repeat(e)
            | Unary(_, e)
            | Cast(e)
            | Field(e, _)
            | Deref(e)
            | Ref(_, e)
            | Unsize(e)
            | ToDyn(e, _)
            | Let(_, e)
            | Loop(_, e) => vec![e],
            Assign(_, place, value) => vec![value, place],
            Binary(_, a, b) | Index(a, b) | Slice(a, b) | While(_, a, b) => vec![a, b],
            For { iter, body, .. } => vec![iter, body],
            Range { lo, hi, .. } => lo.iter_mut().chain(hi).map(|e| &mut **e).collect(),
            Break(_, e) | Return(e) => e.iter_mut().map(|e| &mut **e).collect(),
            If(c, a, b) => {
                let mut out = vec![&mut **c, &mut **a];
                out.extend(b.iter_mut().map(|e| &mut **e));
                out
            }
            Match(e, arms) => {
                let mut out = vec![&mut **e];
                for a in arms {
                    out.extend(a.guard.iter_mut());
                    out.push(&mut a.body);
                }
                out
            }
            Block(stmts, tail) => {
                let mut out = Vec::new();
                for s in stmts {
                    match s {
                        Stmt::Declare { .. } | Stmt::RunDefers(_) => {}
                        Stmt::Expr(e) | Stmt::Defer(_, e) => out.push(e),
                        Stmt::Let { init, els, .. } => {
                            out.push(init);
                            out.extend(els.iter_mut());
                        }
                    }
                }
                out.extend(tail.iter_mut().map(|e| &mut **e));
                out
            }
        }
    }

    /// The patterns directly inside this expression.
    pub fn pats(&mut self) -> Vec<&mut Pat> {
        match &mut self.kind {
            ExprKind::Let(p, _) | ExprKind::For { pat: p, .. } => vec![p],
            ExprKind::Match(_, arms) => arms.iter_mut().map(|a| &mut a.pat).collect(),
            ExprKind::Closure { code: Some(c), .. } => c.params.iter_mut().collect(),
            ExprKind::Block(stmts, _) => stmts
                .iter_mut()
                .filter_map(|s| match s {
                    Stmt::Let { pat, .. } => Some(pat),
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    }
}

impl Pat {
    pub fn children(&mut self) -> Vec<&mut Pat> {
        match &mut self.kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range(..) => Vec::new(),
            PatKind::Bind(_, _, sub) => sub.iter_mut().map(|p| &mut **p).collect(),
            PatKind::Deref(p) => vec![p],
            PatKind::Tuple(ps) | PatKind::Variant(_, _, ps) | PatKind::Or(ps) => {
                ps.iter_mut().collect()
            }
            PatKind::Slice(front, back) => {
                let mut out: Vec<&mut Pat> = front.iter_mut().collect();
                if let Some((middle, back)) = back {
                    out.extend(middle.iter_mut().map(|p| &mut **p));
                    out.extend(back.iter_mut());
                }
                out
            }
        }
    }
}
