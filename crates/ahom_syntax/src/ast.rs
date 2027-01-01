//! The syntax tree. It covers the whole grammar, including parts that the checker refuses for now.

use crate::source::Span;

#[derive(Clone, Debug)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Path {
    /// Written with a leading `::`.
    pub global: bool,
    pub segments: Vec<Segment>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Segment {
    pub ident: Ident,
    pub args: Vec<GenericArg>,
}

#[derive(Clone, Debug)]
pub enum GenericArg {
    Type(Type),
    /// A number, or anything else between braces.
    Value(Expr),
    Assoc(Ident, Type),
}

#[derive(Clone, Debug)]
pub struct File {
    pub items: Vec<Item>,
    pub span: Span,
    /// The other packages of the program.
    pub packages: Vec<Package>,
    /// The names of packages that this one uses, and where they are in `packages`.
    pub uses: Vec<(String, usize)>,
}

#[derive(Clone, Debug)]
pub struct Package {
    pub name: String,
    pub items: Vec<Item>,
    pub uses: Vec<(String, usize)>,
    /// Whether it may have `unsafe` code.
    pub may_unsafe: bool,
    /// Whether it may use what a layer `host` gives access to.
    pub may_system: bool,
}

#[derive(Clone, Debug)]
pub struct Attr {
    pub path: Path,
    pub args: AttrArgs,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum AttrArgs {
    None,
    List(Vec<AttrArg>),
    Value(Lit),
}

#[derive(Clone, Debug)]
pub struct AttrArg {
    pub path: Option<Path>,
    pub value: Option<Lit>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vis {
    Private,
    Public,
    Crate,
    Super,
}

#[derive(Clone, Debug)]
pub struct Item {
    pub attrs: Vec<Attr>,
    pub vis: Vis,
    pub kind: ItemKind,
    /// Starts at the first attribute.
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ItemKind {
    Fn(FnItem),
    Struct(StructItem),
    Enum(EnumItem),
    Trait(TraitItem),
    Impl(ImplItem),
    TypeAlias(TypeItem),
    Const(ConstItem),
    Static(ConstItem),
    Mod(ModItem),
    Use(UseTree),
    Extern(ExternItem),
    Service(ServiceItem),
    Layer(LayerItem),
    Test(TestItem),
}

#[derive(Clone, Debug, Default)]
pub struct Generics {
    pub params: Vec<GenericParam>,
    pub wheres: Vec<(Type, Vec<Type>)>,
}

#[derive(Clone, Debug)]
pub struct GenericParam {
    pub name: Ident,
    pub bounds: Vec<Type>,
    pub default: Option<GenericArg>,
    pub const_ty: Option<Type>,
    /// `?Sized`: it can also be a type such as `str`, which is only used behind references.
    pub r#unsized: bool,
}

#[derive(Clone, Debug)]
pub struct FnItem {
    pub is_const: bool,
    pub is_unsafe: bool,
    pub name: Ident,
    pub generics: Generics,
    pub params: Vec<Param>,
    pub ret: Option<Type>,
    pub origin: Vec<Ident>,
    pub clauses: Vec<Clause>,
    pub body: Option<Block>,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub kind: ParamKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ParamKind {
    SelfValue { mutable: bool },
    SelfRef { mutable: bool },
    Typed(Pat, Type),
}

#[derive(Clone, Debug)]
pub struct Clause {
    pub kind: ClauseKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum ClauseKind {
    Needs(Vec<Type>),
    Fails(Vec<Type>),
    Requires(Expr),
    Ensures(Expr),
    /// The places behind `&mut` parameters that may change.
    Modifies(Vec<Expr>),
    Decreases(Expr),
    /// Holds for a certain call. `ahom test` runs it.
    Example(Expr),
}

#[derive(Clone, Debug)]
pub struct StructItem {
    pub linear: bool,
    pub name: Ident,
    pub generics: Generics,
    pub fields: Fields,
    pub invariants: Vec<Expr>,
}

#[derive(Clone, Debug)]
pub enum Fields {
    Unit,
    Tuple(Vec<Field>),
    Named(Vec<Field>),
}

#[derive(Clone, Debug)]
pub struct Field {
    pub vis: Vis,
    /// Tuple fields are named by their position.
    pub name: Ident,
    pub ty: Type,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct EnumItem {
    pub name: Ident,
    pub generics: Generics,
    pub variants: Vec<Variant>,
}

#[derive(Clone, Debug)]
pub struct Variant {
    pub name: Ident,
    pub fields: Fields,
    pub value: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct TraitItem {
    pub name: Ident,
    pub generics: Generics,
    pub supers: Vec<Type>,
    pub members: Vec<Item>,
    /// How a type gets an `impl` by `#[derive(..)]`.
    pub derive: Option<Derive>,
}

#[derive(Clone, Debug)]
pub struct Derive {
    pub members: Vec<Item>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ImplItem {
    pub is_unsafe: bool,
    pub generics: Generics,
    pub of_trait: Option<Type>,
    pub ty: Type,
    pub members: Vec<Item>,
}

/// A type alias, or an associated type when inside a trait or impl.
#[derive(Clone, Debug)]
pub struct TypeItem {
    pub name: Ident,
    pub generics: Generics,
    pub bounds: Vec<Type>,
    pub ty: Option<Type>,
    pub refinement: Option<Expr>,
}

#[derive(Clone, Debug)]
pub struct ConstItem {
    pub name: Ident,
    pub ty: Type,
    pub value: Option<Expr>,
}

#[derive(Clone, Debug)]
pub struct ModItem {
    pub name: Ident,
    /// `None` for `mod name;`, whose items come from another file.
    pub items: Option<Vec<Item>>,
}

#[derive(Clone, Debug)]
pub struct UseTree {
    pub path: Path,
    pub kind: UseKind,
}

#[derive(Clone, Debug)]
pub enum UseKind {
    Name(Option<Ident>),
    Glob,
    List(Vec<UseTree>),
}

#[derive(Clone, Debug)]
pub struct ExternItem {
    pub is_unsafe: bool,
    pub abi: Lit,
    pub fns: Vec<Item>,
}

#[derive(Clone, Debug)]
pub struct ServiceItem {
    pub name: Ident,
    pub generics: Generics,
    pub fns: Vec<Item>,
}

#[derive(Clone, Debug)]
pub struct LayerItem {
    pub path: Path,
    pub service: Option<Type>,
    pub params: Option<Vec<Param>>,
    pub clauses: Vec<Clause>,
    pub fns: Vec<Item>,
}

#[derive(Clone, Debug)]
pub struct TestItem {
    pub name: Lit,
    pub params: Option<Vec<Param>>,
    pub body: Block,
}

#[derive(Clone, Debug)]
pub struct Type {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeKind {
    Path(Path),
    Ref(bool, Box<Type>),
    Ptr(bool, Box<Type>),
    Slice(Box<Type>),
    Array(Box<Type>, Box<Expr>),
    Tuple(Vec<Type>),
    Fn(Vec<Type>, Option<Box<Type>>),
    /// `Fn(A) -> B`, `FnMut(A)` or `FnOnce(A)`.
    FnTrait(Ident, Vec<Type>, Option<Box<Type>>),
    Dyn(Vec<Type>),
    Impl(Vec<Type>),
    Never,
    Infer,
    /// A struct or an enum by its number. No source has this; derives use it.
    Known(usize),
    /// The type of a field: the number of the struct or enum, the variant, and the field.
    FieldOf(usize, usize, usize),
}

#[derive(Clone, Debug)]
pub struct Lit {
    pub kind: LitKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum LitKind {
    Int(u128, Option<String>),
    Float(String, Option<String>),
    Bool(bool),
    Char(char),
    Str(String),
}

#[derive(Clone, Debug)]
pub struct Pat {
    pub kind: PatKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PatLit {
    pub negative: bool,
    pub lit: Lit,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    Wild,
    Rest,
    Bind { mutable: bool, name: Ident, sub: Option<Box<Pat>> },
    Lit(PatLit),
    Range { lo: PatLit, hi: PatLit, inclusive: bool },
    Ref(bool, Box<Pat>),
    Tuple(Vec<Pat>),
    Slice(Vec<Pat>),
    Path(Path),
    TupleStruct(Path, Vec<Pat>),
    Struct { path: Path, fields: Vec<(Ident, Option<Pat>)>, rest: bool },
    Or(Vec<Pat>),
    Paren(Box<Pat>),
}

#[derive(Clone, Debug)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Let { pat: Pat, ty: Option<Type>, init: Option<Expr>, els: Option<Block> },
    Item(Box<Item>),
    Expr { expr: Expr, semi: bool },
    Defer { on_failure: bool, expr: Expr },
    Invariant(Expr),
    Decreases(Expr),
    Ghost(Block),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnOp {
    Neg,
    Not,
    Deref,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitXor,
    BitOr,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    And,
    Or,
    /// `a ==> b`: if `a` holds, then `b` does too.
    Implies,
}

impl BinOp {
    pub fn text(self) -> &'static str {
        use BinOp::*;
        match self {
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            Rem => "%",
            Shl => "<<",
            Shr => ">>",
            BitAnd => "&",
            BitXor => "^",
            BitOr => "|",
            Eq => "==",
            Ne => "!=",
            Lt => "<",
            Gt => ">",
            Le => "<=",
            Ge => ">=",
            And => "&&",
            Or => "||",
            Implies => "==>",
        }
    }

    pub fn is_comparison(self) -> bool {
        matches!(self, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Gt | BinOp::Le | BinOp::Ge)
    }
}

#[derive(Clone, Debug)]
pub enum StrPart {
    Text(String),
    Expr { expr: Expr, debug: bool },
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pat: Pat,
    /// Which failure it is about. Only an arm of `catch` has one.
    pub ty: Option<Type>,
    pub guard: Option<Expr>,
    pub body: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum Cond {
    Let(Pat, Expr),
    Expr(Expr),
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Lit(Lit),
    /// A string with insertions. Its span covers the whole literal.
    Text(Vec<StrPart>),
    Path(Path),
    Struct {
        path: Path,
        fields: Vec<(Ident, Option<Expr>)>,
        base: Option<Box<Expr>>,
    },
    Tuple(Vec<Expr>),
    Paren(Box<Expr>),
    Array(Vec<Expr>),
    Repeat(Box<Expr>, Box<Expr>),
    Unary(UnOp, Box<Expr>),
    Ref(bool, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Assign(Option<BinOp>, Box<Expr>, Box<Expr>),
    Range {
        lo: Option<Box<Expr>>,
        hi: Option<Box<Expr>>,
        inclusive: bool,
    },
    Cast(Box<Expr>, Type),
    Call(Box<Expr>, Vec<Expr>),
    MethodCall {
        recv: Box<Expr>,
        name: Ident,
        targs: Vec<GenericArg>,
        args: Vec<Expr>,
    },
    Field(Box<Expr>, Ident),
    Index(Box<Expr>, Box<Expr>),
    Question(Box<Expr>),
    Catch(Box<Expr>, Vec<Arm>),
    Block(Block),
    Unsafe(Block),
    If {
        cond: Vec<Cond>,
        then: Block,
        els: Option<Box<Expr>>,
    },
    Match(Box<Expr>, Vec<Arm>),
    Loop {
        label: Option<Ident>,
        body: Block,
    },
    While {
        label: Option<Ident>,
        cond: Vec<Cond>,
        body: Block,
    },
    For {
        label: Option<Ident>,
        pat: Pat,
        iter: Box<Expr>,
        body: Block,
    },
    Break(Option<Ident>, Option<Box<Expr>>),
    Continue(Option<Ident>),
    Return(Option<Box<Expr>>),
    Fail(Box<Expr>),
    Closure {
        is_move: bool,
        params: Vec<(Pat, Option<Type>)>,
        ret: Option<Type>,
        body: Box<Expr>,
    },
    Try(Block),
    Provide(Vec<Expr>, Block),
    Scope(Block),
    Race(Vec<Expr>),
}

impl ExprKind {
    /// Ends a statement without needing a `;`.
    pub fn is_block_like(&self) -> bool {
        use ExprKind::*;
        match self {
            Block(_)
            | Unsafe(_)
            | If { .. }
            | Match(..)
            | Loop { .. }
            | While { .. }
            | For { .. }
            | Try(_)
            | Provide(..)
            | Scope(_)
            | Race(_)
            | Catch(..) => true,
            _ => false,
        }
    }
}
