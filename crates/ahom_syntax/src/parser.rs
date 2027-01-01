use crate::ast::*;
use crate::diag::Diagnostic;
use crate::lexer::{self, Comment, RESERVED, StrTok, Tok, Token};
use crate::source::{FileId, Span};

pub struct Parsed {
    pub file: File,
    pub comments: Vec<Comment>,
    pub diags: Vec<Diagnostic>,
}

pub fn parse(file: FileId, text: &str) -> Parsed {
    let lexed = lexer::lex(file, text);
    let mut p = Parser::new(lexed.tokens);
    p.diags = lexed.diags;
    let span = Span::new(file, 0, text.len());
    let items = p.items(true);
    Parsed {
        file: File { items, span, packages: Vec::new(), uses: Vec::new() },
        comments: lexed.comments,
        diags: p.diags,
    }
}

/// The error was already reported.
struct Failed;
type Res<T> = Result<T, Failed>;

/// Deeper nesting than this is refused, so that later passes can recurse safely.
const MAX_DEPTH: usize = 500;

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    diags: Vec<Diagnostic>,
    /// Set where `Name {` starts a block rather than a struct literal.
    no_struct: bool,
    depth: usize,
}

const ITEM_START: &[&str] = &[
    "pub", "fn", "struct", "enum", "trait", "impl", "type", "const", "static", "mod", "use",
    "extern",
];

/// How tightly each binary operator holds its operands. Higher is tighter.
fn binary(op: &str) -> Option<(BinOp, u8)> {
    use BinOp::*;
    Some(match op {
        "*" => (Mul, 10),
        "/" => (Div, 10),
        "%" => (Rem, 10),
        "+" => (Add, 9),
        "-" => (Sub, 9),
        "<<" => (Shl, 8),
        ">>" => (Shr, 8),
        "&" => (BitAnd, 7),
        "^" => (BitXor, 6),
        "|" => (BitOr, 5),
        "==" => (Eq, COMPARE),
        "!=" => (Ne, COMPARE),
        "<" => (Lt, COMPARE),
        ">" => (Gt, COMPARE),
        "<=" => (Le, COMPARE),
        ">=" => (Ge, COMPARE),
        "&&" => (And, AND),
        "||" => (Or, 2),
        "==>" => (Implies, 1),
        _ => return None,
    })
}
const COMPARE: u8 = 4;
const AND: u8 = 3;

fn assign_op(op: &str) -> Option<Option<BinOp>> {
    use BinOp::*;
    Some(match op {
        "=" => None,
        "+=" => Some(Add),
        "-=" => Some(Sub),
        "*=" => Some(Mul),
        "/=" => Some(Div),
        "%=" => Some(Rem),
        "&=" => Some(BitAnd),
        "|=" => Some(BitOr),
        "^=" => Some(BitXor),
        "<<=" => Some(Shl),
        ">>=" => Some(Shr),
        _ => return None,
    })
}

fn describe(tok: &Tok) -> String {
    match tok {
        Tok::Ident { name, .. } => format!("`{name}`"),
        Tok::Label(name) => format!("`'{name}`"),
        Tok::Int { .. } | Tok::Float { .. } => "a number".into(),
        Tok::Char(_) => "a character".into(),
        Tok::Str(_) | Tok::RawStr(_) => "a string".into(),
        Tok::P(p) => format!("`{p}`"),
        Tok::Eof => "the end".into(),
    }
}

impl Parser {
    fn new(toks: Vec<Token>) -> Parser {
        Parser { toks, pos: 0, diags: Vec::new(), no_struct: false, depth: 0 }
    }

    // Tokens

    fn tok(&self) -> &Tok {
        &self.toks[self.pos].tok
    }

    fn nth(&self, n: usize) -> &Tok {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)].tok
    }

    fn span(&self) -> Span {
        self.toks[self.pos].span
    }

    fn prev_span(&self) -> Span {
        self.toks[self.pos.saturating_sub(1)].span
    }

    fn from(&self, lo: Span) -> Span {
        lo.to(self.prev_span())
    }

    fn bump(&mut self) -> Token {
        let t = self.toks[self.pos].clone();
        if self.pos + 1 < self.toks.len() {
            self.pos += 1;
        }
        t
    }

    fn at(&self, p: &str) -> bool {
        matches!(self.tok(), Tok::P(q) if *q == p)
    }

    fn nth_at(&self, n: usize, p: &str) -> bool {
        matches!(self.nth(n), Tok::P(q) if *q == p)
    }

    fn eat(&mut self, p: &str) -> bool {
        let hit = self.at(p);
        if hit {
            self.bump();
        }
        hit
    }

    /// Like `eat`, but also takes the first half of a longer operator: the `>` of `>>`.
    fn eat_split(&mut self, p: &'static str) -> bool {
        if self.eat(p) {
            return true;
        }
        let rest = match (p, self.tok()) {
            (">", Tok::P(">>")) => ">",
            (">", Tok::P(">=")) => "=",
            (">", Tok::P(">>=")) => ">=",
            ("&", Tok::P("&&")) => "&",
            ("|", Tok::P("||")) => "|",
            _ => return false,
        };
        let t = &mut self.toks[self.pos];
        t.tok = Tok::P(rest);
        t.span.lo += 1;
        true
    }

    fn expect(&mut self, p: &'static str) -> Res<Span> {
        let span = self.span();
        if self.eat_split(p) { Ok(span) } else { self.unexpected(&format!("`{p}`")) }
    }

    fn unexpected<T>(&mut self, wanted: &str) -> Res<T> {
        let found = describe(self.tok());
        // At the end of a line, the mistake is usually what is missing after the previous token.
        self.error(self.span(), format!("expected {wanted}, found {found}"))
    }

    fn error<T>(&mut self, span: Span, message: impl Into<String>) -> Res<T> {
        if self.diags.last().is_none_or(|d| d.span != span) {
            self.diags.push(Diagnostic::error("E0002", span, message));
        }
        Err(Failed)
    }

    fn word_at(&self, n: usize, word: &str) -> bool {
        matches!(self.nth(n), Tok::Ident { name, raw: false } if name == word)
    }

    fn at_word(&self, word: &str) -> bool {
        self.word_at(0, word)
    }

    fn eat_word(&mut self, word: &str) -> bool {
        let hit = self.at_word(word);
        if hit {
            self.bump();
        }
        hit
    }

    fn expect_word(&mut self, word: &str) -> Res<Span> {
        let span = self.span();
        if self.eat_word(word) { Ok(span) } else { self.unexpected(&format!("`{word}`")) }
    }

    fn name_at(&self, n: usize) -> bool {
        matches!(self.nth(n), Tok::Ident { name, raw } if *raw || !RESERVED.contains(&name.as_str()))
    }

    fn ident(&mut self) -> Res<Ident> {
        if self.name_at(0) {
            let t = self.bump();
            let Tok::Ident { name, .. } = t.tok else { unreachable!() };
            return Ok(Ident { name, span: t.span });
        }
        if let Tok::Ident { name, .. } = self.tok() {
            let message =
                format!("`{name}` is a reserved word; write `r#{name}` to use it as a name");
            return self.error(self.span(), message);
        }
        self.unexpected("a name")
    }

    /// Items up to `close`, separated by commas.
    fn list<T>(
        &mut self,
        close: &'static str,
        mut f: impl FnMut(&mut Self) -> Res<T>,
    ) -> Res<Vec<T>> {
        let old = std::mem::replace(&mut self.no_struct, false);
        let mut out = Vec::new();
        let result = loop {
            if self.at(close) || (close == ">" && matches!(self.tok(), Tok::P(">>" | ">=" | ">>=")))
            {
                break Ok(());
            }
            match f(self) {
                Ok(x) => out.push(x),
                Err(e) => break Err(e),
            }
            if !self.eat(",") {
                break Ok(());
            }
        };
        self.no_struct = old;
        result?;
        if !self.eat_split(close) {
            return self.unexpected(&format!("`,` or `{close}`"));
        }
        Ok(out)
    }

    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        if self.depth >= MAX_DEPTH {
            return self.error(self.span(), "this is nested too deeply");
        }
        self.depth += 1;
        let r = f(self);
        self.depth -= 1;
        r
    }

    fn with_struct<T>(&mut self, allowed: bool, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let old = std::mem::replace(&mut self.no_struct, !allowed);
        let r = f(self);
        self.no_struct = old;
        r
    }

    // Recovery

    /// Skips one token, or a whole bracketed group.
    fn skip_tree(&mut self) {
        let mut depth = 0usize;
        loop {
            match self.tok() {
                Tok::Eof => return,
                Tok::P("(" | "[" | "{") => depth += 1,
                Tok::P(")" | "]" | "}") => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.bump();
            if depth == 0 {
                return;
            }
        }
    }

    fn skip_to_item(&mut self, top: bool) {
        loop {
            match self.tok() {
                Tok::Eof => return,
                Tok::P("}") if !top => return,
                Tok::P("#") => return,
                _ if self.at_item() => return,
                _ => self.skip_tree(),
            }
        }
    }

    // Items

    fn at_item(&self) -> bool {
        if let Tok::Ident { name, raw: false } = self.tok() {
            if name == "unsafe" {
                return !self.nth_at(1, "{");
            }
            if ITEM_START.contains(&name.as_str()) {
                return true;
            }
            return match name.as_str() {
                "service" | "layer" => self.name_at(1),
                "linear" => self.word_at(1, "struct"),
                "test" => matches!(self.nth(1), Tok::Str(_) | Tok::RawStr(_)),
                _ => false,
            };
        }
        self.at("#")
    }

    fn items(&mut self, top: bool) -> Vec<Item> {
        let mut out = Vec::new();
        loop {
            if matches!(self.tok(), Tok::Eof) || (!top && self.at("}")) {
                return out;
            }
            // The last part of a trait.
            if !top && self.at_word("derive") && self.nth_at(1, "{") {
                return out;
            }
            let start = self.pos;
            match self.item() {
                Ok(item) => out.push(item),
                Err(Failed) => {
                    self.no_struct = false;
                    if self.pos == start {
                        self.skip_tree();
                    }
                    self.skip_to_item(top);
                }
            }
        }
    }

    fn braced_items(&mut self) -> Res<Vec<Item>> {
        self.expect("{")?;
        let items = self.nested(|p| Ok(p.items(false)))?;
        self.expect("}")?;
        Ok(items)
    }

    fn attrs(&mut self) -> Res<Vec<Attr>> {
        let mut out = Vec::new();
        while self.at("#") {
            let lo = self.span();
            self.bump();
            self.expect("[")?;
            let path = self.path(false)?;
            let args = if self.eat("(") {
                AttrArgs::List(self.list(")", |p| {
                    if p.name_at(0) || ["crate", "self", "super"].iter().any(|w| p.at_word(w)) {
                        let path = Some(p.path(false)?);
                        let value = if p.eat("=") { Some(p.lit()?) } else { None };
                        Ok(AttrArg { path, value })
                    } else {
                        Ok(AttrArg { path: None, value: Some(p.lit()?) })
                    }
                })?)
            } else if self.eat("=") {
                AttrArgs::Value(self.lit()?)
            } else {
                AttrArgs::None
            };
            self.expect("]")?;
            out.push(Attr { path, args, span: self.from(lo) });
        }
        Ok(out)
    }

    fn vis(&mut self) -> Vis {
        if !self.eat_word("pub") {
            return Vis::Private;
        }
        for (word, vis) in [("crate", Vis::Crate), ("super", Vis::Super)] {
            if self.at("(") && self.word_at(1, word) && self.nth_at(2, ")") {
                (0..3).for_each(|_| {
                    self.bump();
                });
                return vis;
            }
        }
        Vis::Public
    }

    fn item(&mut self) -> Res<Item> {
        let lo = self.span();
        let attrs = self.attrs()?;
        let vis = self.vis();
        let kind = self.item_kind()?;
        Ok(Item { attrs, vis, kind, span: self.from(lo) })
    }

    fn item_kind(&mut self) -> Res<ItemKind> {
        let Tok::Ident { name, raw: false } = self.tok() else {
            return self.unexpected("an item, such as `fn` or `struct`");
        };
        match name.as_str() {
            "fn" => Ok(ItemKind::Fn(self.fn_item()?)),
            "const" if self.word_at(1, "fn") || self.word_at(1, "unsafe") => {
                Ok(ItemKind::Fn(self.fn_item()?))
            }
            "unsafe" if self.word_at(1, "impl") => Ok(ItemKind::Impl(self.impl_item()?)),
            "unsafe" if self.word_at(1, "extern") => Ok(ItemKind::Extern(self.extern_item()?)),
            "unsafe" => Ok(ItemKind::Fn(self.fn_item()?)),
            "struct" => Ok(ItemKind::Struct(self.struct_item()?)),
            "linear" if self.word_at(1, "struct") => Ok(ItemKind::Struct(self.struct_item()?)),
            "enum" => Ok(ItemKind::Enum(self.enum_item()?)),
            "trait" => {
                self.bump();
                let name = self.ident()?;
                let mut generics = self.generics()?;
                let supers = if self.eat(":") { self.bounds()? } else { Vec::new() };
                self.wheres(&mut generics)?;
                self.expect("{")?;
                let members = self.nested(|p| Ok(p.items(false)))?;
                let derive = if self.at_word("derive") && self.nth_at(1, "{") {
                    let lo = self.bump().span;
                    let members = self.braced_items()?;
                    Some(Derive { members, span: self.from(lo) })
                } else {
                    None
                };
                self.expect("}")?;
                Ok(ItemKind::Trait(TraitItem { name, generics, supers, members, derive }))
            }
            "impl" => Ok(ItemKind::Impl(self.impl_item()?)),
            "type" => {
                self.bump();
                let name = self.ident()?;
                let generics = self.generics()?;
                let bounds = if self.eat(":") { self.bounds()? } else { Vec::new() };
                let ty = if self.eat("=") { Some(self.ty()?) } else { None };
                let refinement = if self.eat_word("where") { Some(self.expr()?) } else { None };
                self.expect(";")?;
                Ok(ItemKind::TypeAlias(TypeItem { name, generics, bounds, ty, refinement }))
            }
            "const" => Ok(ItemKind::Const(self.const_item()?)),
            "static" => Ok(ItemKind::Static(self.const_item()?)),
            "mod" => {
                self.bump();
                let name = self.ident()?;
                let items = if self.eat(";") { None } else { Some(self.braced_items()?) };
                Ok(ItemKind::Mod(ModItem { name, items }))
            }
            "use" => {
                self.bump();
                let tree = self.use_tree()?;
                self.expect(";")?;
                Ok(ItemKind::Use(tree))
            }
            "extern" => Ok(ItemKind::Extern(self.extern_item()?)),
            "service" => {
                self.bump();
                let name = self.ident()?;
                let generics = self.generics()?;
                let fns = self.braced_items()?;
                Ok(ItemKind::Service(ServiceItem { name, generics, fns }))
            }
            "layer" => {
                self.bump();
                let path = self.path(false)?;
                let service = if self.eat(":") { Some(self.ty()?) } else { None };
                let params = if self.eat("(") { Some(self.list(")", Self::param)?) } else { None };
                let clauses = self.clauses()?;
                let fns = self.braced_items()?;
                Ok(ItemKind::Layer(LayerItem { path, service, params, clauses, fns }))
            }
            "test" if matches!(self.nth(1), Tok::Str(_) | Tok::RawStr(_)) => {
                self.bump();
                let name = self.lit()?;
                let params = if self.eat("(") { Some(self.list(")", Self::param)?) } else { None };
                let body = self.block()?;
                Ok(ItemKind::Test(TestItem { name, params, body }))
            }
            _ => self.unexpected("an item, such as `fn` or `struct`"),
        }
    }

    fn fn_item(&mut self) -> Res<FnItem> {
        let is_const = self.eat_word("const");
        let is_unsafe = self.eat_word("unsafe");
        self.expect_word("fn")?;
        let name = self.ident()?;
        let mut generics = self.generics()?;
        self.expect("(")?;
        let params = self.list(")", Self::param)?;
        let ret = if self.eat("->") { Some(self.ty()?) } else { None };
        let mut origin = Vec::new();
        if self.eat_word("from") {
            if self.eat("{") {
                origin = self.list("}", Self::origin)?;
            } else {
                origin.push(self.origin()?);
            }
        }
        let clauses = self.clauses()?;
        self.wheres(&mut generics)?;
        let body = if self.eat(";") { None } else { Some(self.block()?) };
        Ok(FnItem { is_const, is_unsafe, name, generics, params, ret, origin, clauses, body })
    }

    fn origin(&mut self) -> Res<Ident> {
        if self.at_word("self") {
            let span = self.bump().span;
            return Ok(Ident { name: "self".into(), span });
        }
        self.ident()
    }

    fn param(&mut self) -> Res<Param> {
        let lo = self.span();
        let is_self = |p: &Self, n| p.word_at(n, "self") && !p.nth_at(n + 1, ":");
        let kind = if is_self(self, 0) {
            self.bump();
            ParamKind::SelfValue { mutable: false }
        } else if self.at_word("mut") && is_self(self, 1) {
            self.bump();
            self.bump();
            ParamKind::SelfValue { mutable: true }
        } else if self.at("&") && is_self(self, 1) {
            self.bump();
            self.bump();
            ParamKind::SelfRef { mutable: false }
        } else if self.at("&") && self.word_at(1, "mut") && is_self(self, 2) {
            (0..3).for_each(|_| {
                self.bump();
            });
            ParamKind::SelfRef { mutable: true }
        } else {
            let pat = self.pat_single()?;
            self.expect(":")?;
            ParamKind::Typed(pat, self.ty()?)
        };
        Ok(Param { kind, span: self.from(lo) })
    }

    fn clauses(&mut self) -> Res<Vec<Clause>> {
        let mut out = Vec::new();
        loop {
            let lo = self.span();
            let kind = if self.eat_word("needs") {
                self.expect("{")?;
                ClauseKind::Needs(self.list("}", Self::ty)?)
            } else if self.eat_word("fails") {
                self.expect("{")?;
                ClauseKind::Fails(self.list("}", Self::ty)?)
            } else if self.eat_word("requires") {
                ClauseKind::Requires(self.head_expr()?)
            } else if self.eat_word("ensures") {
                ClauseKind::Ensures(self.head_expr()?)
            } else if self.eat_word("modifies") {
                self.expect("{")?;
                ClauseKind::Modifies(self.with_struct(true, |p| p.list("}", Self::expr))?)
            } else if self.eat_word("decreases") {
                ClauseKind::Decreases(self.head_expr()?)
            } else if self.eat_word("example") {
                ClauseKind::Example(self.head_expr()?)
            } else {
                return Ok(out);
            };
            out.push(Clause { kind, span: self.from(lo) });
        }
    }

    fn generics(&mut self) -> Res<Generics> {
        let mut generics = Generics::default();
        if self.eat("<") {
            generics.params = self.list(">", |p| {
                if p.eat_word("const") {
                    let name = p.ident()?;
                    p.expect(":")?;
                    let const_ty = Some(p.ty()?);
                    return Ok(GenericParam {
                        name,
                        bounds: Vec::new(),
                        default: None,
                        const_ty,
                        r#unsized: false,
                    });
                }
                let name = p.ident()?;
                let (mut bounds, mut unsized_) = (Vec::new(), false);
                if p.eat(":") {
                    loop {
                        if p.eat("?") {
                            p.expect_word("Sized")?;
                            unsized_ = true;
                        } else {
                            bounds.push(p.ty()?);
                        }
                        if !p.eat("+") {
                            break;
                        }
                    }
                }
                let default = if p.eat("=") { Some(GenericArg::Type(p.ty()?)) } else { None };
                Ok(GenericParam { name, bounds, default, const_ty: None, r#unsized: unsized_ })
            })?;
        }
        Ok(generics)
    }

    fn wheres(&mut self, generics: &mut Generics) -> Res<()> {
        if self.eat_word("where") {
            while !self.at("{") && !self.at(";") && !self.at("(") {
                let ty = self.ty()?;
                self.expect(":")?;
                generics.wheres.push((ty, self.bounds()?));
                if !self.eat(",") {
                    break;
                }
            }
        }
        Ok(())
    }

    fn bounds(&mut self) -> Res<Vec<Type>> {
        let mut out = vec![self.ty()?];
        while self.eat("+") {
            out.push(self.ty()?);
        }
        Ok(out)
    }

    fn struct_item(&mut self) -> Res<StructItem> {
        let linear = self.eat_word("linear");
        self.expect_word("struct")?;
        let name = self.ident()?;
        let mut generics = self.generics()?;
        self.wheres(&mut generics)?;
        let mut invariants = Vec::new();
        let fields = if self.eat(";") {
            Fields::Unit
        } else if self.eat("(") {
            let fields = self.tuple_fields()?;
            self.expect(";")?;
            fields
        } else {
            self.expect("{")?;
            let mut fields = Vec::new();
            while !self.at("}") {
                if self.at_word("invariant") && !self.nth_at(1, ":") {
                    self.bump();
                    invariants.push(self.with_struct(true, Self::expr)?);
                } else if invariants.is_empty() {
                    fields.push(self.named_field()?);
                } else {
                    return self.unexpected("`invariant` or `}`, since fields come first");
                }
                if !self.eat(",") {
                    break;
                }
            }
            if !self.eat("}") {
                return self.unexpected("`,` or `}`");
            }
            Fields::Named(fields)
        };
        Ok(StructItem { linear, name, generics, fields, invariants })
    }

    fn named_field(&mut self) -> Res<Field> {
        let lo = self.span();
        let vis = self.vis();
        let name = self.ident()?;
        self.expect(":")?;
        let ty = self.ty()?;
        Ok(Field { vis, name, ty, span: self.from(lo) })
    }

    fn tuple_fields(&mut self) -> Res<Fields> {
        let mut n = 0;
        let fields = self.list(")", |p| {
            let lo = p.span();
            let vis = p.vis();
            let ty = p.ty()?;
            let name = Ident { name: n.to_string(), span: ty.span };
            n += 1;
            Ok(Field { vis, name, ty, span: p.from(lo) })
        })?;
        Ok(Fields::Tuple(fields))
    }

    fn enum_item(&mut self) -> Res<EnumItem> {
        self.expect_word("enum")?;
        let name = self.ident()?;
        let mut generics = self.generics()?;
        self.wheres(&mut generics)?;
        self.expect("{")?;
        let variants = self.list("}", |p| {
            let lo = p.span();
            let name = p.ident()?;
            let fields = if p.eat("(") {
                p.tuple_fields()?
            } else if p.eat("{") {
                Fields::Named(p.list("}", Self::named_field)?)
            } else {
                Fields::Unit
            };
            let value = if p.eat("=") { Some(p.expr()?) } else { None };
            Ok(Variant { name, fields, value, span: p.from(lo) })
        })?;
        Ok(EnumItem { name, generics, variants })
    }

    fn impl_item(&mut self) -> Res<ImplItem> {
        let is_unsafe = self.eat_word("unsafe");
        self.expect_word("impl")?;
        let mut generics = self.generics()?;
        let mut ty = self.ty()?;
        let mut of_trait = None;
        if self.eat_word("for") {
            of_trait = Some(ty);
            ty = self.ty()?;
        }
        self.wheres(&mut generics)?;
        let members = self.braced_items()?;
        Ok(ImplItem { is_unsafe, generics, of_trait, ty, members })
    }

    fn const_item(&mut self) -> Res<ConstItem> {
        self.bump();
        let name = self.ident()?;
        self.expect(":")?;
        let ty = self.ty()?;
        let value = if self.eat("=") { Some(self.expr()?) } else { None };
        self.expect(";")?;
        Ok(ConstItem { name, ty, value })
    }

    fn extern_item(&mut self) -> Res<ExternItem> {
        let is_unsafe = self.eat_word("unsafe");
        self.expect_word("extern")?;
        let abi = self.lit()?;
        let fns = self.braced_items()?;
        Ok(ExternItem { is_unsafe, abi, fns })
    }

    fn use_tree(&mut self) -> Res<UseTree> {
        let lo = self.span();
        let global = self.eat("::");
        let mut path = Path { global, segments: Vec::new(), span: lo };
        loop {
            let ident = self.path_ident()?;
            path.segments.push(Segment { ident, args: Vec::new() });
            path.span = self.from(lo);
            if !self.eat("::") {
                let name = if self.eat_word("as") { Some(self.ident()?) } else { None };
                return Ok(UseTree { path, kind: UseKind::Name(name) });
            }
            if self.eat("*") {
                return Ok(UseTree { path, kind: UseKind::Glob });
            }
            if self.eat("{") {
                let trees = self.nested(|p| p.list("}", Self::use_tree))?;
                return Ok(UseTree { path, kind: UseKind::List(trees) });
            }
        }
    }

    // Paths and types

    fn path_ident(&mut self) -> Res<Ident> {
        for word in ["self", "Self", "super", "crate"] {
            if self.at_word(word) {
                let span = self.bump().span;
                return Ok(Ident { name: word.into(), span });
            }
        }
        self.ident()
    }

    /// In an expression, generic arguments need `::<`.
    fn path(&mut self, in_type: bool) -> Res<Path> {
        let lo = self.span();
        let global = self.eat("::");
        let mut segments = Vec::new();
        loop {
            let ident = self.path_ident()?;
            let mut args = Vec::new();
            if in_type && self.at("<") || self.at("::") && self.nth_at(1, "<") {
                self.eat("::");
                self.bump();
                args = self.generic_args()?;
            }
            segments.push(Segment { ident, args });
            if !self.eat("::") {
                return Ok(Path { global, segments, span: self.from(lo) });
            }
        }
    }

    fn generic_args(&mut self) -> Res<Vec<GenericArg>> {
        self.list(">", |p| {
            if p.name_at(0) && p.nth_at(1, "=") {
                let name = p.ident()?;
                p.bump();
                return Ok(GenericArg::Assoc(name, p.ty()?));
            }
            if p.eat("{") {
                let e = p.with_struct(true, Self::expr)?;
                p.expect("}")?;
                return Ok(GenericArg::Value(e));
            }
            if p.at("-") || matches!(p.tok(), Tok::Int { .. }) {
                let lo = p.span();
                let negative = p.eat("-");
                let lit = p.lit()?;
                let e = Expr { span: lit.span, kind: ExprKind::Lit(lit) };
                return Ok(GenericArg::Value(if negative {
                    let kind = ExprKind::Unary(UnOp::Neg, Box::new(e));
                    Expr { kind, span: p.from(lo) }
                } else {
                    e
                }));
            }
            Ok(GenericArg::Type(p.ty()?))
        })
    }

    fn ty(&mut self) -> Res<Type> {
        self.nested(Self::ty_inner)
    }

    fn fn_type_rest(&mut self) -> Res<(Vec<Type>, Option<Box<Type>>)> {
        self.expect("(")?;
        let params = self.list(")", Self::ty)?;
        let ret = if self.eat("->") { Some(Box::new(self.ty()?)) } else { None };
        Ok((params, ret))
    }

    fn ty_inner(&mut self) -> Res<Type> {
        let lo = self.span();
        let kind = if self.eat_split("&") {
            let mutable = self.eat_word("mut");
            TypeKind::Ref(mutable, Box::new(self.ty()?))
        } else if self.eat("*") {
            let mutable = self.eat_word("mut");
            if !mutable {
                self.expect_word("const")?;
            }
            TypeKind::Ptr(mutable, Box::new(self.ty()?))
        } else if self.eat("[") {
            let elem = Box::new(self.ty()?);
            if self.eat(";") {
                let len = Box::new(self.with_struct(true, Self::expr)?);
                self.expect("]")?;
                TypeKind::Array(elem, len)
            } else {
                self.expect("]")?;
                TypeKind::Slice(elem)
            }
        } else if self.eat("(") {
            let start = self.pos;
            let mut tys = self.list(")", Self::ty)?;
            let one = tys.len() == 1 && !matches!(self.toks[self.pos - 2].tok, Tok::P(","));
            if one && start < self.pos {
                return Ok(Type { kind: tys.remove(0).kind, span: self.from(lo) });
            }
            TypeKind::Tuple(tys)
        } else if self.eat("!") {
            TypeKind::Never
        } else if self.eat_word("_") {
            TypeKind::Infer
        } else if self.eat_word("fn") {
            let (params, ret) = self.fn_type_rest()?;
            TypeKind::Fn(params, ret)
        } else if self.eat_word("dyn") {
            TypeKind::Dyn(self.bounds()?)
        } else if self.eat_word("impl") {
            TypeKind::Impl(self.bounds()?)
        } else if (self.at_word("Fn") || self.at_word("FnMut") || self.at_word("FnOnce"))
            && self.nth_at(1, "(")
        {
            let name = self.ident()?;
            let (params, ret) = self.fn_type_rest()?;
            TypeKind::FnTrait(name, params, ret)
        } else if matches!(self.tok(), Tok::Ident { .. } | Tok::P("::")) {
            TypeKind::Path(self.path(true)?)
        } else {
            return self.unexpected("a type");
        };
        Ok(Type { kind, span: self.from(lo) })
    }

    // Patterns

    fn pat(&mut self) -> Res<Pat> {
        let lo = self.span();
        self.eat("|");
        let first = self.pat_single()?;
        if !self.at("|") {
            return Ok(first);
        }
        let mut pats = vec![first];
        while self.eat("|") {
            pats.push(self.pat_single()?);
        }
        Ok(Pat { kind: PatKind::Or(pats), span: self.from(lo) })
    }

    fn pat_single(&mut self) -> Res<Pat> {
        self.nested(Self::pat_inner)
    }

    fn at_lit(&self) -> bool {
        matches!(
            self.tok(),
            Tok::Int { .. } | Tok::Float { .. } | Tok::Char(_) | Tok::Str(_) | Tok::RawStr(_)
        ) || self.at_word("true")
            || self.at_word("false")
    }

    fn pat_lit(&mut self) -> Res<PatLit> {
        let negative = self.eat("-");
        Ok(PatLit { negative, lit: self.lit()? })
    }

    fn pat_inner(&mut self) -> Res<Pat> {
        let lo = self.span();
        let kind = if self.eat_word("_") {
            PatKind::Wild
        } else if self.eat("..") {
            PatKind::Rest
        } else if self.eat_split("&") {
            let mutable = self.eat_word("mut");
            PatKind::Ref(mutable, Box::new(self.pat_single()?))
        } else if self.eat("(") {
            let mut pats = self.list(")", Self::pat)?;
            let comma = matches!(self.toks[self.pos - 2].tok, Tok::P(","));
            if pats.len() == 1 && !comma && !matches!(pats[0].kind, PatKind::Rest) {
                PatKind::Paren(Box::new(pats.remove(0)))
            } else {
                PatKind::Tuple(pats)
            }
        } else if self.eat("[") {
            PatKind::Slice(self.list("]", Self::pat)?)
        } else if self.at_lit() || self.at("-") {
            let a = self.pat_lit()?;
            if self.at("..") || self.at("..=") {
                let inclusive = self.at("..=");
                self.bump();
                PatKind::Range { lo: a, hi: self.pat_lit()?, inclusive }
            } else {
                PatKind::Lit(a)
            }
        } else if self.at_word("mut")
            || self.name_at(0) && !["::", "(", "{"].iter().any(|p| self.nth_at(1, p))
        {
            let mutable = self.eat_word("mut");
            let name = self.ident()?;
            let sub = if self.eat("@") { Some(Box::new(self.pat_single()?)) } else { None };
            PatKind::Bind { mutable, name, sub }
        } else if matches!(self.tok(), Tok::Ident { .. } | Tok::P("::")) {
            let path = self.path(false)?;
            if self.eat("(") {
                PatKind::TupleStruct(path, self.list(")", Self::pat)?)
            } else if self.eat("{") {
                let mut fields = Vec::new();
                let mut rest = false;
                while !self.at("}") {
                    if self.eat("..") {
                        rest = true;
                        break;
                    }
                    let name = if let Tok::Int { value, suffix: None } = *self.tok() {
                        Ident { name: value.to_string(), span: self.bump().span }
                    } else {
                        self.ident()?
                    };
                    let pat = if self.eat(":") { Some(self.pat()?) } else { None };
                    fields.push((name, pat));
                    if !self.eat(",") {
                        break;
                    }
                }
                self.expect("}")?;
                PatKind::Struct { path, fields, rest }
            } else {
                PatKind::Path(path)
            }
        } else {
            return self.unexpected("a pattern");
        };
        Ok(Pat { kind, span: self.from(lo) })
    }

    // Statements

    fn block(&mut self) -> Res<Block> {
        let lo = self.span();
        self.expect("{")?;
        self.with_struct(true, |p| p.nested(|p| p.block_rest(lo)))
    }

    fn block_rest(&mut self, lo: Span) -> Res<Block> {
        let mut stmts: Vec<Stmt> = Vec::new();
        loop {
            if self.eat("}") {
                break;
            }
            if matches!(self.tok(), Tok::Eof) {
                let d = Diagnostic::error("E0002", self.span(), "expected `}`, found the end")
                    .see(lo, "the block starts here");
                self.diags.push(d);
                return Err(Failed);
            }
            if self.eat(";") {
                continue;
            }
            let start = self.pos;
            match self.stmt() {
                Ok(s) => stmts.push(s),
                Err(Failed) => {
                    if self.pos == start && !self.at("}") {
                        self.skip_tree();
                    }
                    while !matches!(self.tok(), Tok::Eof | Tok::P(";" | "}")) {
                        self.skip_tree();
                    }
                }
            }
        }
        // The last expression without a `;` is the block's value.
        let mut tail = None;
        if let Some(Stmt { kind: StmtKind::Expr { semi: false, .. }, .. }) = stmts.last()
            && let Some(Stmt { kind: StmtKind::Expr { expr, .. }, .. }) = stmts.pop()
        {
            tail = Some(Box::new(expr));
        }
        Ok(Block { stmts, tail, span: self.from(lo) })
    }

    fn stmt(&mut self) -> Res<Stmt> {
        let lo = self.span();
        let kind = if self.eat_word("let") {
            let pat = self.pat()?;
            let ty = if self.eat(":") { Some(self.ty()?) } else { None };
            let init = if self.eat("=") { Some(self.expr()?) } else { None };
            let els =
                if init.is_some() && self.eat_word("else") { Some(self.block()?) } else { None };
            self.semi()?;
            StmtKind::Let { pat, ty, init, els }
        } else if self.at_word("defer") || self.at_word("errdefer") {
            let on_failure = self.at_word("errdefer");
            self.bump();
            let expr = self.expr()?;
            if !expr.kind.is_block_like() || self.at(";") {
                self.semi()?;
            }
            StmtKind::Defer { on_failure, expr }
        } else if self.at_word("ghost") {
            self.bump();
            StmtKind::Ghost(self.block()?)
        } else if self.clause_stmt("invariant") {
            self.bump();
            let e = self.expr()?;
            self.semi()?;
            StmtKind::Invariant(e)
        } else if self.clause_stmt("decreases") {
            self.bump();
            let e = self.expr()?;
            self.semi()?;
            StmtKind::Decreases(e)
        } else if self.at_item() {
            StmtKind::Item(Box::new(self.item()?))
        } else {
            let expr = self.stmt_expr()?;
            let semi = self.eat(";");
            if !semi && !self.at("}") && !expr.kind.is_block_like() {
                self.semi()?;
            }
            StmtKind::Expr { expr, semi }
        };
        Ok(Stmt { kind, span: self.from(lo) })
    }

    /// `invariant` and `decreases` are ordinary names unless an expression follows.
    fn clause_stmt(&self, word: &str) -> bool {
        self.at_word(word)
            && match self.nth(1) {
                Tok::P(p) => {
                    matches!(*p, "(" | "!" | "[") && !(*p == "(" && self.toks[self.pos].joint)
                }
                Tok::Ident { name, .. } => name != "as" && name != "catch",
                Tok::Eof => false,
                _ => true,
            }
    }

    fn semi(&mut self) -> Res<()> {
        if self.eat(";") {
            return Ok(());
        }
        let prev = self.prev_span();
        let at = Span { lo: prev.hi, hi: prev.hi, ..prev };
        let found = describe(self.tok());
        self.error(at, format!("expected `;` here, before {found}"))
    }

    fn stmt_expr(&mut self) -> Res<Expr> {
        let starts_block = self.at("{")
            || matches!(self.tok(), Tok::Label(_))
            || ["if", "match", "loop", "while", "for", "unsafe", "try", "provide", "scope", "race"]
                .iter()
                .any(|w| self.at_word(w));
        if !starts_block {
            return self.expr();
        }
        let first = self.nested(Self::primary)?;
        if !(self.at(".") || self.at("?") || self.at_word("catch")) {
            return Ok(first);
        }
        let first = self.postfix(first)?;
        if first.kind.is_block_like() {
            return Ok(first);
        }
        let e = self.binary_rest(first, 0)?;
        self.assign_rest(e)
    }

    // Expressions

    fn expr(&mut self) -> Res<Expr> {
        self.nested(|p| {
            let e = p.range()?;
            p.assign_rest(e)
        })
    }

    /// An expression that is followed by a block.
    fn head_expr(&mut self) -> Res<Expr> {
        self.with_struct(false, Self::expr)
    }

    fn assign_rest(&mut self, target: Expr) -> Res<Expr> {
        let Tok::P(p) = *self.tok() else { return Ok(target) };
        let Some(op) = assign_op(p) else { return Ok(target) };
        self.bump();
        let lo = target.span;
        let value = self.expr()?;
        Ok(Expr {
            kind: ExprKind::Assign(op, Box::new(target), Box::new(value)),
            span: self.from(lo),
        })
    }

    fn at_expr(&self) -> bool {
        match self.tok() {
            Tok::P(p) => match *p {
                "{" => !self.no_struct,
                "(" | "[" | "-" | "!" | "*" | "&" | "&&" | "|" | "||" | "::" => true,
                _ => false,
            },
            Tok::Ident { name, raw } => {
                *raw || !["else", "as", "catch", "in", "where"].contains(&name.as_str())
            }
            Tok::Eof => false,
            _ => true,
        }
    }

    fn range(&mut self) -> Res<Expr> {
        let lo = self.span();
        let start = if self.at("..") || self.at("..=") { None } else { Some(self.binary(0)?) };
        if !(self.at("..") || self.at("..=")) {
            return Ok(start.unwrap());
        }
        let inclusive = self.at("..=");
        self.bump();
        let end = if self.at_expr() { Some(Box::new(self.binary(0)?)) } else { None };
        if inclusive && end.is_none() {
            return self.unexpected("the end of the range");
        }
        if self.at("..") || self.at("..=") {
            return self.error(self.span(), "ranges cannot be chained");
        }
        let kind = ExprKind::Range { lo: start.map(Box::new), hi: end, inclusive };
        Ok(Expr { kind, span: self.from(lo) })
    }

    fn binary(&mut self, min: u8) -> Res<Expr> {
        let lhs = self.unary()?;
        self.binary_rest(lhs, min)
    }

    /// Continues `lhs` with every operator that holds tighter than `min`.
    fn binary_rest(&mut self, mut lhs: Expr, min: u8) -> Res<Expr> {
        loop {
            let lo = lhs.span;
            if self.at_word("as") {
                self.bump();
                let ty = self.ty()?;
                lhs = Expr { kind: ExprKind::Cast(Box::new(lhs), ty), span: self.from(lo) };
                continue;
            }
            let Tok::P(p) = *self.tok() else { return Ok(lhs) };
            let Some((op, level)) = binary(p) else { return Ok(lhs) };
            if level <= min || op == BinOp::And && self.word_at(1, "let") {
                return Ok(lhs);
            }
            let op_span = self.bump().span;
            // `a ==> b ==> c` means `a ==> (b ==> c)`.
            let inner = if op == BinOp::Implies { level - 1 } else { level };
            let rhs = self.nested(|p| p.binary(inner))?;
            if op.is_comparison()
                && let Tok::P(p) = *self.tok()
                && binary(p).is_some_and(|(op, _)| op.is_comparison())
            {
                let both = op_span.to(self.span());
                return self.error(both, "comparisons cannot be chained; join two with `&&`");
            }
            lhs = Expr {
                kind: ExprKind::Binary(op, Box::new(lhs), Box::new(rhs)),
                span: self.from(lo),
            };
        }
    }

    fn unary(&mut self) -> Res<Expr> {
        self.nested(|p| {
            let lo = p.span();
            let kind = if p.eat("-") {
                ExprKind::Unary(UnOp::Neg, Box::new(p.unary()?))
            } else if p.eat("!") {
                ExprKind::Unary(UnOp::Not, Box::new(p.unary()?))
            } else if p.eat("*") {
                ExprKind::Unary(UnOp::Deref, Box::new(p.unary()?))
            } else if p.eat_split("&") {
                let mutable = p.eat_word("mut");
                ExprKind::Ref(mutable, Box::new(p.unary()?))
            } else {
                let e = p.primary()?;
                return p.postfix(e);
            };
            Ok(Expr { kind, span: p.from(lo) })
        })
    }

    fn postfix(&mut self, mut e: Expr) -> Res<Expr> {
        let lo = e.span;
        loop {
            let kind = if self.eat("?") {
                ExprKind::Question(Box::new(e))
            } else if self.eat("(") {
                ExprKind::Call(Box::new(e), self.list(")", Self::expr)?)
            } else if self.eat("[") {
                let index = self.with_struct(true, Self::expr)?;
                self.expect("]")?;
                ExprKind::Index(Box::new(e), Box::new(index))
            } else if self.at_word("catch") {
                self.bump();
                ExprKind::Catch(Box::new(e), self.arms(true)?)
            } else if self.eat(".") {
                let span = self.span();
                let number = matches!(self.tok(), Tok::Int { .. } | Tok::Float { .. });
                if let ExprKind::Lit(l) = &e.kind
                    && number
                    && matches!(l.kind, LitKind::Int(..) | LitKind::Float(..))
                {
                    return self.error(span, "a number has no numbered parts");
                }
                match self.tok().clone() {
                    Tok::Int { value, suffix: None } => {
                        self.bump();
                        ExprKind::Field(Box::new(e), Ident { name: value.to_string(), span })
                    }
                    // `t.0.1` reads as the number `0.1`.
                    Tok::Float { text, suffix: None }
                        if text.split('.').count() == 2 && !text.contains(['e', 'E']) =>
                    {
                        self.bump();
                        let (a, b) = text.split_once('.').unwrap();
                        let mid = span.lo + a.len() as u32;
                        let first = Ident { name: a.into(), span: Span { hi: mid, ..span } };
                        let second = Ident { name: b.into(), span: Span { lo: mid + 1, ..span } };
                        let span = lo.to(first.span);
                        e = Expr { kind: ExprKind::Field(Box::new(e), first), span };
                        ExprKind::Field(Box::new(e), second)
                    }
                    _ => {
                        let name = self.ident()?;
                        let mut targs = Vec::new();
                        if self.at("::") && self.nth_at(1, "<") {
                            self.bump();
                            self.bump();
                            targs = self.generic_args()?;
                            if !self.at("(") {
                                return self.unexpected("`(`");
                            }
                        }
                        if self.eat("(") {
                            let args = self.list(")", Self::expr)?;
                            ExprKind::MethodCall { recv: Box::new(e), name, targs, args }
                        } else {
                            ExprKind::Field(Box::new(e), name)
                        }
                    }
                }
            } else {
                return Ok(e);
            };
            e = Expr { kind, span: self.from(lo) };
        }
    }

    fn arms(&mut self, typed: bool) -> Res<Vec<Arm>> {
        self.expect("{")?;
        let mut arms = Vec::new();
        self.with_struct(true, |p| {
            while !p.at("}") {
                let lo = p.span();
                let pat = p.pat()?;
                let ty = if typed && p.eat(":") { Some(p.ty()?) } else { None };
                let guard = if p.eat_word("if") { Some(p.expr()?) } else { None };
                p.expect("=>")?;
                let body = p.stmt_expr()?;
                let block = body.kind.is_block_like();
                arms.push(Arm { pat, ty, guard, body, span: p.from(lo) });
                if !p.eat(",") && !block && !p.at("}") {
                    return p.unexpected("`,` or `}`");
                }
            }
            Ok(())
        })?;
        self.expect("}")?;
        Ok(arms)
    }

    fn cond(&mut self) -> Res<Vec<Cond>> {
        self.with_struct(false, |p| {
            let mut out = Vec::new();
            loop {
                if p.eat_word("let") {
                    let pat = p.pat()?;
                    p.expect("=")?;
                    out.push(Cond::Let(pat, p.binary(AND)?));
                } else {
                    out.push(Cond::Expr(p.expr()?));
                }
                if !p.eat("&&") {
                    return Ok(out);
                }
            }
        })
    }

    fn lit(&mut self) -> Res<Lit> {
        let span = self.span();
        let kind = match self.tok().clone() {
            Tok::Int { value, suffix } => LitKind::Int(value, suffix),
            Tok::Float { text, suffix } => LitKind::Float(text, suffix),
            Tok::Char(c) => LitKind::Char(c),
            Tok::RawStr(s) => LitKind::Str(s),
            Tok::Str(mut parts) => match (parts.len(), parts.pop()) {
                (0, _) => LitKind::Str(String::new()),
                (1, Some(StrTok::Text(s))) => LitKind::Str(s),
                _ => return self.error(span, "insertions are not allowed in this string"),
            },
            Tok::Ident { name, raw: false } if name == "true" => LitKind::Bool(true),
            Tok::Ident { name, raw: false } if name == "false" => LitKind::Bool(false),
            _ => return self.unexpected("a literal"),
        };
        self.bump();
        Ok(Lit { kind, span })
    }

    fn text(&mut self, parts: Vec<StrTok>) -> Res<ExprKind> {
        let mut out = Vec::new();
        for part in parts {
            out.push(match part {
                StrTok::Text(s) => StrPart::Text(s),
                StrTok::Expr { tokens, debug } => {
                    let mut inner = Parser::new(tokens);
                    inner.depth = self.depth;
                    let expr = inner.expr();
                    if expr.is_ok() && !matches!(inner.tok(), Tok::Eof) {
                        let _: Res<()> = inner.unexpected("`}`");
                    }
                    let failed = !inner.diags.is_empty();
                    self.diags.append(&mut inner.diags);
                    match expr {
                        Ok(expr) if !failed => StrPart::Expr { expr, debug },
                        _ => return Err(Failed),
                    }
                }
            });
        }
        Ok(ExprKind::Text(out))
    }

    fn opt_operand(&mut self) -> Res<Option<Box<Expr>>> {
        if self.at_expr() || self.at("..") { Ok(Some(Box::new(self.expr()?))) } else { Ok(None) }
    }

    fn opt_label(&mut self) -> Option<Ident> {
        if let Tok::Label(name) = self.tok().clone() {
            let span = self.bump().span;
            return Some(Ident { name, span });
        }
        None
    }

    fn primary(&mut self) -> Res<Expr> {
        let lo = self.span();
        let kind = self.primary_kind()?;
        Ok(Expr { kind, span: self.from(lo) })
    }

    fn primary_kind(&mut self) -> Res<ExprKind> {
        match self.tok().clone() {
            Tok::Str(parts) if parts.iter().any(|p| matches!(p, StrTok::Expr { .. })) => {
                self.bump();
                return self.text(parts);
            }
            Tok::Int { .. } | Tok::Float { .. } | Tok::Char(_) | Tok::Str(_) | Tok::RawStr(_) => {
                return Ok(ExprKind::Lit(self.lit()?));
            }
            Tok::Label(name) => {
                let span = self.bump().span;
                self.expect(":")?;
                return self.loops(Some(Ident { name, span }));
            }
            Tok::P("(") => {
                self.bump();
                let mut items = self.list(")", Self::expr)?;
                let comma = matches!(self.toks[self.pos - 2].tok, Tok::P(","));
                if items.len() == 1 && !comma {
                    return Ok(ExprKind::Paren(Box::new(items.remove(0))));
                }
                return Ok(ExprKind::Tuple(items));
            }
            Tok::P("[") => {
                self.bump();
                if self.eat("]") {
                    return Ok(ExprKind::Array(Vec::new()));
                }
                return self.with_struct(true, |p| {
                    let first = p.expr()?;
                    if p.eat(";") {
                        let len = p.expr()?;
                        p.expect("]")?;
                        return Ok(ExprKind::Repeat(Box::new(first), Box::new(len)));
                    }
                    let mut items = vec![first];
                    if p.eat(",") {
                        items.extend(p.list("]", Self::expr)?);
                    } else {
                        p.expect("]")?;
                    }
                    Ok(ExprKind::Array(items))
                });
            }
            Tok::P("{") => return Ok(ExprKind::Block(self.block()?)),
            Tok::P("|" | "||") => return self.closure(),
            Tok::P("::") => return self.path_expr(),
            Tok::Ident { name, raw: false } => match name.as_str() {
                "true" | "false" => return Ok(ExprKind::Lit(self.lit()?)),
                "loop" | "while" | "for" => return self.loops(None),
                "move" => return self.closure(),
                "if" => {
                    self.bump();
                    let cond = self.cond()?;
                    let then = self.block()?;
                    let mut els = None;
                    if self.eat_word("else") {
                        if !self.at("{") && !self.at_word("if") {
                            return self.unexpected("`{` or `if`");
                        }
                        els = Some(Box::new(self.nested(Self::primary)?));
                    }
                    return Ok(ExprKind::If { cond, then, els });
                }
                "match" => {
                    self.bump();
                    let subject = Box::new(self.head_expr()?);
                    return Ok(ExprKind::Match(subject, self.arms(false)?));
                }
                "unsafe" => {
                    self.bump();
                    return Ok(ExprKind::Unsafe(self.block()?));
                }
                "try" => {
                    self.bump();
                    return Ok(ExprKind::Try(self.block()?));
                }
                "scope" => {
                    self.bump();
                    return Ok(ExprKind::Scope(self.block()?));
                }
                "provide" => {
                    self.bump();
                    self.expect("{")?;
                    let layers = self.list("}", Self::expr)?;
                    return Ok(ExprKind::Provide(layers, self.block()?));
                }
                "race" => {
                    self.bump();
                    self.expect("{")?;
                    // Each way runs in a task of its own.
                    let ways = self.list("}", Self::expr)?.into_iter().map(|e| {
                        let span = e.span;
                        let body = Box::new(e);
                        let kind = ExprKind::Closure {
                            is_move: false,
                            params: Vec::new(),
                            ret: None,
                            body,
                        };
                        Expr { kind, span }
                    });
                    return Ok(ExprKind::Race(ways.collect()));
                }
                "return" => {
                    self.bump();
                    return Ok(ExprKind::Return(self.opt_operand()?));
                }
                "break" => {
                    self.bump();
                    let label = self.opt_label();
                    return Ok(ExprKind::Break(label, self.opt_operand()?));
                }
                "continue" => {
                    self.bump();
                    return Ok(ExprKind::Continue(self.opt_label()));
                }
                "fail" => {
                    self.bump();
                    return Ok(ExprKind::Fail(Box::new(self.expr()?)));
                }
                w if !RESERVED.contains(&w) || ["self", "Self", "super", "crate"].contains(&w) => {
                    return self.path_expr();
                }
                _ => {}
            },
            Tok::Ident { .. } => return self.path_expr(),
            _ => {}
        }
        self.unexpected("an expression")
    }

    fn path_expr(&mut self) -> Res<ExprKind> {
        let path = self.path(false)?;
        if self.no_struct || !self.at("{") {
            return Ok(ExprKind::Path(path));
        }
        self.bump();
        let mut fields = Vec::new();
        let mut base = None;
        self.with_struct(true, |p| {
            while !p.at("}") {
                if p.eat("..") {
                    base = Some(Box::new(p.expr()?));
                    break;
                }
                let name = p.ident()?;
                let value = if p.eat(":") { Some(p.expr()?) } else { None };
                fields.push((name, value));
                if !p.eat(",") {
                    break;
                }
            }
            if p.eat("}") { Ok(()) } else { p.unexpected("`,` or `}`") }
        })?;
        Ok(ExprKind::Struct { path, fields, base })
    }

    fn loops(&mut self, label: Option<Ident>) -> Res<ExprKind> {
        if self.eat_word("loop") {
            return Ok(ExprKind::Loop { label, body: self.block()? });
        }
        if self.eat_word("while") {
            let cond = self.cond()?;
            return Ok(ExprKind::While { label, cond, body: self.block()? });
        }
        if self.eat_word("for") {
            let pat = self.pat()?;
            self.expect_word("in")?;
            let iter = Box::new(self.head_expr()?);
            return Ok(ExprKind::For { label, pat, iter, body: self.block()? });
        }
        self.unexpected("`loop`, `while` or `for`")
    }

    fn closure(&mut self) -> Res<ExprKind> {
        let is_move = self.eat_word("move");
        let mut params = Vec::new();
        if !self.eat("||") {
            self.expect("|")?;
            params = self.list("|", |p| {
                let pat = p.pat_single()?;
                let ty = if p.eat(":") { Some(p.ty()?) } else { None };
                Ok((pat, ty))
            })?;
        }
        let ret = if self.eat("->") { Some(self.ty()?) } else { None };
        let body = if ret.is_some() {
            let lo = self.span();
            let block = self.block()?;
            Expr { kind: ExprKind::Block(block), span: self.from(lo) }
        } else {
            self.expr()?
        };
        Ok(ExprKind::Closure { is_move, params, ret, body: Box::new(body) })
    }
}
