//! The one source layout for Ahom.
//!
//! The result is parsed again and compared with the input, so a bug here can produce an error but
//! can never change what a program means or lose a comment.

mod doc;

use ahom_syntax::ast::*;
use ahom_syntax::lexer::Comment;
use ahom_syntax::parser::{Parsed, parse};
use ahom_syntax::{Diagnostic, FileId, Span};
use doc::{Doc, text};

pub enum Error {
    /// The source does not parse.
    Syntax(Vec<Diagnostic>),
    /// The formatter would have changed the program.
    Internal,
}

pub fn format(file: FileId, source: &str) -> Result<String, Error> {
    let before = parse(file, source);
    if before.diags.iter().any(Diagnostic::is_error) {
        return Err(Error::Syntax(before.diags));
    }
    let mut f = Formatter {
        src: source,
        comments: &before.comments,
        used: vec![false; before.comments.len()],
    };
    let doc = f.file(&before.file);
    let mut out = doc::print(&doc);
    let kept = out.trim_end().len();
    out.truncate(kept);
    if !out.is_empty() {
        out.push('\n');
    }
    if same(&before, &parse(file, &out)) { Ok(out) } else { Err(Error::Internal) }
}

fn same(a: &Parsed, b: &Parsed) -> bool {
    let comments = |p: &Parsed| {
        let mut v: Vec<String> = p.comments.iter().map(|c| c.text.clone()).collect();
        v.sort();
        v
    };
    b.diags.is_empty()
        && comments(a) == comments(b)
        && format!("{:?}", a.file) == format!("{:?}", b.file)
}

struct Formatter<'a> {
    src: &'a str,
    comments: &'a [Comment],
    used: Vec<bool>,
}

fn cat(docs: Vec<Doc>) -> Doc {
    Doc::Concat(docs)
}

fn sep(docs: Vec<Doc>, between: &str) -> Doc {
    let mut out = Vec::new();
    for (i, d) in docs.into_iter().enumerate() {
        if i > 0 {
            out.push(text(between));
        }
        out.push(d);
    }
    cat(out)
}

/// `open a, b close`, with one item on each line if it does not fit.
fn commas(open: &str, items: Vec<Doc>, close: &str, space: bool) -> Doc {
    if items.is_empty() {
        return text(format!("{open}{close}"));
    }
    let edge = if space { Doc::Line } else { Doc::Soft };
    let mut inner = vec![edge.clone()];
    for (i, d) in items.into_iter().enumerate() {
        if i > 0 {
            inner.push(text(","));
            inner.push(Doc::Line);
        }
        inner.push(d);
    }
    inner.push(Doc::IfBroken(","));
    Doc::Group(vec![text(open), Doc::Indent(inner), edge, text(close)])
}

/// Can stay attached to the brackets of a call, as in `f(|x| { .. })`.
fn hugs(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Closure { body, .. } => body.kind.is_block_like(),
        ExprKind::Struct { .. } | ExprKind::Array(_) | ExprKind::Block(_) | ExprKind::Match(..) => {
            true
        }
        _ => false,
    }
}

fn level(op: BinOp) -> u8 {
    use BinOp::*;
    match op {
        Mul | Div | Rem => 10,
        Add | Sub => 9,
        Shl | Shr => 8,
        BitAnd => 7,
        BitXor => 6,
        BitOr => 5,
        And => 3,
        Or => 2,
        _ => 4,
    }
}

impl<'a> Formatter<'a> {
    fn slice(&self, s: Span) -> &'a str {
        &self.src[s.lo as usize..s.hi as usize]
    }

    fn name(&self, i: &Ident) -> Doc {
        text(self.slice(i.span))
    }

    /// The source as it was written, for literals.
    fn verbatim(&mut self, s: Span) -> Doc {
        for (c, used) in self.comments.iter().zip(&mut self.used) {
            *used |= c.span.lo >= s.lo && c.span.hi <= s.hi;
        }
        text(self.slice(s))
    }

    fn blank_before(&self, pos: u32) -> bool {
        let before = &self.src[..pos as usize];
        before[before.trim_end().len()..].matches('\n').count() >= 2
    }

    /// Lays out things that each get their own line, along with the comments around them.
    fn lines<T>(
        &mut self,
        items: &[T],
        end: u32,
        span: impl Fn(&T) -> Span,
        blank_between: impl Fn(&T, &T) -> bool,
        mut f: impl FnMut(&mut Self, &T) -> Doc,
    ) -> Vec<Doc> {
        let mut out: Vec<Doc> = Vec::new();
        let gap = |out: &mut Vec<Doc>, blank: bool| {
            if !out.is_empty() {
                out.push(if blank { Doc::Blank } else { Doc::Hard });
            }
        };
        let mut previous: Option<&T> = None;
        for item in items {
            let s = span(item);
            let forced = previous.is_some_and(|p| blank_between(p, item));
            let mut first = true;
            for c in self.take(s.lo) {
                let blank = self.blank_before(c.span.lo) || first && forced;
                gap(&mut out, blank);
                out.push(text(&c.text));
                first = false;
            }
            let blank = self.blank_before(s.lo) || first && forced;
            let d = f(self, item);
            // Comments from the middle of an item move above it.
            let mut inside = Vec::new();
            for c in self.take(s.hi) {
                inside.push(text(&c.text));
                inside.push(Doc::Hard);
            }
            gap(&mut out, blank);
            out.extend(inside);
            out.push(d);
            if let Some(c) = self.take_same_line(s.hi, end) {
                out.push(text(format!(" {}", c.text)));
            }
            previous = Some(item);
        }
        for c in self.take(end) {
            let blank = self.blank_before(c.span.lo);
            gap(&mut out, blank);
            out.push(text(&c.text));
        }
        out
    }

    fn take(&mut self, before: u32) -> Vec<&'a Comment> {
        let mut out = Vec::new();
        for (i, c) in self.comments.iter().enumerate() {
            if c.span.lo < before && !self.used[i] {
                self.used[i] = true;
                out.push(c);
            }
        }
        out
    }

    fn take_same_line(&mut self, after: u32, end: u32) -> Option<&'a Comment> {
        let i = self.comments.iter().position(|c| c.span.lo >= after)?;
        let c = &self.comments[i];
        let between = &self.src[after as usize..c.span.lo as usize];
        let near = between.chars().all(|c| matches!(c, ' ' | '\t' | ',' | ';'));
        if self.used[i] || c.span.lo >= end || !near {
            return None;
        }
        self.used[i] = true;
        Some(c)
    }

    fn has_comments(&self, s: Span) -> bool {
        self.comments
            .iter()
            .zip(&self.used)
            .any(|(c, used)| !used && c.span.lo >= s.lo && c.span.hi <= s.hi)
    }

    /// `{ .. }` around things on their own lines.
    fn braces(&self, inner: Vec<Doc>) -> Doc {
        if inner.is_empty() {
            return text("{}");
        }
        let mut body = vec![Doc::Hard];
        body.extend(inner);
        cat(vec![text("{"), Doc::Indent(body), Doc::Hard, text("}")])
    }

    // Items

    fn file(&mut self, file: &File) -> Doc {
        cat(self.items(&file.items, self.src.len() as u32))
    }

    fn items(&mut self, items: &[Item], end: u32) -> Vec<Doc> {
        let short = |i: &Item| match &i.kind {
            ItemKind::Fn(f) => f.body.is_none(),
            ItemKind::Mod(m) => m.items.is_none(),
            ItemKind::Use(_) | ItemKind::Const(_) | ItemKind::Static(_) => true,
            ItemKind::TypeAlias(_) => true,
            _ => false,
        };
        self.lines(items, end, |i| i.span, |a, b| !(short(a) && short(b)), Self::item)
    }

    fn vis(&self, v: Vis) -> Doc {
        text(match v {
            Vis::Private => "",
            Vis::Public => "pub ",
            Vis::Crate => "pub(crate) ",
            Vis::Super => "pub(super) ",
        })
    }

    fn attr(&mut self, a: &Attr) -> Doc {
        let mut d = vec![text("#["), self.path(&a.path)];
        match &a.args {
            AttrArgs::None => {}
            AttrArgs::List(args) => {
                let args = args
                    .iter()
                    .map(|a| {
                        let mut d = Vec::new();
                        if let Some(p) = &a.path {
                            d.push(self.path(p));
                        }
                        if let Some(v) = &a.value {
                            if a.path.is_some() {
                                d.push(text(" = "));
                            }
                            d.push(self.verbatim(v.span));
                        }
                        cat(d)
                    })
                    .collect();
                d.push(commas("(", args, ")", false));
            }
            AttrArgs::Value(v) => {
                d.push(text(" = "));
                d.push(self.verbatim(v.span));
            }
        }
        d.push(text("]"));
        cat(d)
    }

    fn item(&mut self, item: &Item) -> Doc {
        let mut d = Vec::new();
        for a in &item.attrs {
            d.push(self.attr(a));
            d.push(Doc::Hard);
        }
        d.push(self.vis(item.vis));
        let end = item.span.hi;
        d.push(match &item.kind {
            ItemKind::Fn(f) => self.fn_item(f),
            ItemKind::Struct(s) => {
                let word = if s.linear { "linear struct " } else { "struct " };
                let mut d = vec![text(word), self.name(&s.name), self.generics(&s.generics)];
                let wide = self.wheres(&s.generics, &mut d);
                match &s.fields {
                    Fields::Unit => d.push(text(";")),
                    Fields::Tuple(fs) => {
                        let fs = fs.iter().map(|f| self.field(f, false)).collect();
                        d.push(commas("(", fs, ")", false));
                        d.push(text(";"));
                    }
                    Fields::Named(fs) => {
                        d.push(if wide { Doc::Hard } else { text(" ") });
                        enum Row<'b> {
                            Field(&'b Field),
                            Invariant(&'b Expr),
                        }
                        let rows: Vec<Row> = fs
                            .iter()
                            .map(Row::Field)
                            .chain(s.invariants.iter().map(Row::Invariant))
                            .collect();
                        let span = |r: &Row| match r {
                            Row::Field(f) => f.span,
                            Row::Invariant(e) => e.span,
                        };
                        let rows = self.lines(
                            &rows,
                            end,
                            span,
                            |_, _| false,
                            |s, r| match r {
                                Row::Field(f) => cat(vec![s.field(f, true), text(",")]),
                                Row::Invariant(e) => {
                                    cat(vec![text("invariant "), s.expr(e), text(",")])
                                }
                            },
                        );
                        d.push(self.braces(rows));
                    }
                }
                cat(d)
            }
            ItemKind::Enum(e) => {
                let mut d = vec![text("enum "), self.name(&e.name), self.generics(&e.generics)];
                let wide = self.wheres(&e.generics, &mut d);
                d.push(if wide { Doc::Hard } else { text(" ") });
                let rows = self.lines(&e.variants, end, |v| v.span, |_, _| false, Self::variant);
                d.push(self.braces(rows));
                cat(d)
            }
            ItemKind::Trait(t) => {
                let mut d = vec![text("trait "), self.name(&t.name), self.generics(&t.generics)];
                if !t.supers.is_empty() {
                    d.push(text(": "));
                    d.push(self.bounds(&t.supers));
                }
                let wide = self.wheres(&t.generics, &mut d);
                d.push(if wide { Doc::Hard } else { text(" ") });
                d.push(self.trait_members(t, end));
                cat(d)
            }
            ItemKind::Impl(i) => {
                let word = if i.is_unsafe { "unsafe impl" } else { "impl" };
                let mut d = vec![text(word), self.generics(&i.generics), text(" ")];
                if let Some(t) = &i.of_trait {
                    d.push(self.ty(t));
                    d.push(text(" for "));
                }
                d.push(self.ty(&i.ty));
                let wide = self.wheres(&i.generics, &mut d);
                d.push(if wide { Doc::Hard } else { text(" ") });
                d.push(self.members(&i.members, end));
                cat(d)
            }
            ItemKind::TypeAlias(t) => {
                let mut d = vec![text("type "), self.name(&t.name), self.generics(&t.generics)];
                if !t.bounds.is_empty() {
                    d.push(text(": "));
                    d.push(self.bounds(&t.bounds));
                }
                if let Some(ty) = &t.ty {
                    d.push(text(" = "));
                    d.push(self.ty(ty));
                }
                if let Some(e) = &t.refinement {
                    d.push(text(" where "));
                    d.push(self.expr(e));
                }
                d.push(text(";"));
                cat(d)
            }
            ItemKind::Const(c) => self.const_item("const ", c),
            ItemKind::Static(c) => self.const_item("static ", c),
            ItemKind::Mod(m) => {
                let mut d = vec![text("mod "), self.name(&m.name)];
                match &m.items {
                    None => d.push(text(";")),
                    Some(items) => {
                        d.push(text(" "));
                        d.push(self.members(items, end));
                    }
                }
                cat(d)
            }
            ItemKind::Use(t) => cat(vec![text("use "), self.use_tree(t), text(";")]),
            ItemKind::Extern(e) => {
                let word = if e.is_unsafe { "unsafe extern " } else { "extern " };
                let abi = self.verbatim(e.abi.span);
                cat(vec![text(word), abi, text(" "), self.members(&e.fns, end)])
            }
            ItemKind::Service(s) => cat(vec![
                text("service "),
                self.name(&s.name),
                self.generics(&s.generics),
                text(" "),
                self.members(&s.fns, end),
            ]),
            ItemKind::Layer(l) => {
                let mut d = vec![text("layer "), self.path(&l.path)];
                if let Some(s) = &l.service {
                    d.push(text(": "));
                    d.push(self.ty(s));
                }
                if let Some(ps) = &l.params {
                    d.push(self.params(ps));
                }
                let open = self.clauses(&l.clauses, &mut d);
                d.push(open);
                d.push(self.members(&l.fns, end));
                cat(d)
            }
            ItemKind::Test(t) => {
                let mut d = vec![text("test "), self.verbatim(t.name.span), text(" ")];
                if let Some(ps) = &t.params {
                    d.push(self.params(ps));
                    d.push(text(" "));
                }
                d.push(self.block(&t.body, true));
                cat(d)
            }
        });
        cat(d)
    }

    /// The `derive` block comes last.
    fn trait_members(&mut self, t: &TraitItem, end: u32) -> Doc {
        let Some(d) = &t.derive else { return self.members(&t.members, end) };
        let mut inner = self.items(&t.members, d.span.lo);
        let last = std::slice::from_ref(d);
        let rest = self.lines(
            last,
            end,
            |d| d.span,
            |_, _| false,
            |f, d| cat(vec![text("derive "), f.members(&d.members, d.span.hi)]),
        );
        if !inner.is_empty() {
            inner.push(Doc::Blank);
        }
        inner.extend(rest);
        self.braces(inner)
    }

    fn members(&mut self, items: &[Item], end: u32) -> Doc {
        let inner = self.items(items, end);
        self.braces(inner)
    }

    fn const_item(&mut self, word: &str, c: &ConstItem) -> Doc {
        let mut d = vec![text(word), self.name(&c.name), text(": "), self.ty(&c.ty)];
        if let Some(v) = &c.value {
            d.push(text(" = "));
            d.push(self.expr(v));
        }
        d.push(text(";"));
        cat(d)
    }

    fn fn_item(&mut self, f: &FnItem) -> Doc {
        let mut d = Vec::new();
        if f.is_const {
            d.push(text("const "));
        }
        if f.is_unsafe {
            d.push(text("unsafe "));
        }
        d.push(text("fn "));
        d.push(self.name(&f.name));
        d.push(self.generics(&f.generics));
        d.push(self.params(&f.params));
        if let Some(r) = &f.ret {
            d.push(text(" -> "));
            d.push(self.ty(r));
        }
        if let [one] = &f.origin[..] {
            d.push(text(" from "));
            d.push(self.name(one));
        } else if !f.origin.is_empty() {
            let names = f.origin.iter().map(|i| self.name(i)).collect();
            d.push(text(" from "));
            d.push(commas("{", names, "}", true));
        }
        let mut open = self.clauses(&f.clauses, &mut d);
        if self.wheres(&f.generics, &mut d) {
            open = Doc::Hard;
        }
        match &f.body {
            None => d.push(text(";")),
            Some(b) => {
                d.push(open);
                d.push(self.block(b, true));
            }
        }
        cat(d)
    }

    /// Returns what goes between the header and its `{`.
    fn clauses(&mut self, clauses: &[Clause], d: &mut Vec<Doc>) -> Doc {
        let contract =
            clauses.iter().any(|c| !matches!(c.kind, ClauseKind::Needs(_) | ClauseKind::Fails(_)));
        let mut rows = Vec::new();
        for c in clauses {
            let (word, body, own_line) = match &c.kind {
                ClauseKind::Needs(ts) => ("needs ", self.set(ts), false),
                ClauseKind::Fails(ts) => ("fails ", self.set(ts), false),
                ClauseKind::Requires(e) => ("requires ", self.expr(e), true),
                ClauseKind::Ensures(e) => ("ensures ", self.expr(e), true),
                ClauseKind::Modifies(es) => {
                    let es = es.iter().map(|e| self.expr(e)).collect();
                    ("modifies ", commas("{", es, "}", true), true)
                }
                ClauseKind::Decreases(e) => ("decreases ", self.expr(e), true),
                ClauseKind::Example(e) => ("example ", self.expr(e), true),
            };
            rows.push(if own_line { Doc::Hard } else { text(" ") });
            rows.push(text(word));
            rows.push(body);
        }
        d.push(Doc::Indent(rows));
        if contract { Doc::Hard } else { text(" ") }
    }

    fn set(&mut self, tys: &[Type]) -> Doc {
        let tys = tys.iter().map(|t| self.ty(t)).collect();
        commas("{", tys, "}", true)
    }

    fn params(&mut self, ps: &[Param]) -> Doc {
        let ps = ps
            .iter()
            .map(|p| match &p.kind {
                ParamKind::SelfValue { mutable: false } => text("self"),
                ParamKind::SelfValue { mutable: true } => text("mut self"),
                ParamKind::SelfRef { mutable: false } => text("&self"),
                ParamKind::SelfRef { mutable: true } => text("&mut self"),
                ParamKind::Typed(p, t) => cat(vec![self.pat(p), text(": "), self.ty(t)]),
            })
            .collect();
        commas("(", ps, ")", false)
    }

    fn generics(&mut self, g: &Generics) -> Doc {
        if g.params.is_empty() {
            return text("");
        }
        let ps = g
            .params
            .iter()
            .map(|p| {
                let mut d = Vec::new();
                if let Some(t) = &p.const_ty {
                    return cat(vec![text("const "), self.name(&p.name), text(": "), self.ty(t)]);
                }
                d.push(self.name(&p.name));
                if !p.bounds.is_empty() {
                    d.push(text(": "));
                    d.push(self.bounds(&p.bounds));
                }
                if p.r#unsized {
                    d.push(text(if p.bounds.is_empty() { ": ?Sized" } else { " + ?Sized" }));
                }
                if let Some(GenericArg::Type(t)) = &p.default {
                    d.push(text(" = "));
                    d.push(self.ty(t));
                }
                cat(d)
            })
            .collect();
        commas("<", ps, ">", false)
    }

    fn wheres(&mut self, g: &Generics, d: &mut Vec<Doc>) -> bool {
        if g.wheres.is_empty() {
            return false;
        }
        let mut rows = Vec::new();
        for (t, bounds) in &g.wheres {
            rows.push(Doc::Hard);
            rows.push(self.ty(t));
            rows.push(text(": "));
            rows.push(self.bounds(bounds));
            rows.push(text(","));
        }
        d.push(Doc::Hard);
        d.push(text("where"));
        d.push(Doc::Indent(rows));
        true
    }

    fn bounds(&mut self, ts: &[Type]) -> Doc {
        sep(ts.iter().map(|t| self.ty(t)).collect(), " + ")
    }

    fn field(&mut self, f: &Field, named: bool) -> Doc {
        let mut d = vec![self.vis(f.vis)];
        if named {
            d.push(self.name(&f.name));
            d.push(text(": "));
        }
        d.push(self.ty(&f.ty));
        cat(d)
    }

    fn variant(&mut self, v: &Variant) -> Doc {
        let mut d = vec![self.name(&v.name)];
        match &v.fields {
            Fields::Unit => {}
            Fields::Tuple(fs) => {
                let fs = fs.iter().map(|f| self.field(f, false)).collect();
                d.push(commas("(", fs, ")", false));
            }
            Fields::Named(fs) => {
                let fs = fs.iter().map(|f| self.field(f, true)).collect();
                d.push(text(" "));
                d.push(commas("{", fs, "}", true));
            }
        }
        if let Some(e) = &v.value {
            d.push(text(" = "));
            d.push(self.expr(e));
        }
        d.push(text(","));
        cat(d)
    }

    fn use_tree(&mut self, t: &UseTree) -> Doc {
        let mut d = vec![self.path(&t.path)];
        match &t.kind {
            UseKind::Name(None) => {}
            UseKind::Name(Some(n)) => {
                d.push(text(" as "));
                d.push(self.name(n));
            }
            UseKind::Glob => d.push(text("::*")),
            UseKind::List(ts) => {
                let ts = ts.iter().map(|t| self.use_tree(t)).collect();
                d.push(text("::"));
                d.push(commas("{", ts, "}", false));
            }
        }
        cat(d)
    }

    // Paths, types and patterns

    fn path(&mut self, p: &Path) -> Doc {
        self.path_with(p, "::<")
    }

    fn path_with(&mut self, p: &Path, open: &str) -> Doc {
        let mut d = Vec::new();
        for (i, s) in p.segments.iter().enumerate() {
            if i > 0 || p.global {
                d.push(text("::"));
            }
            d.push(self.name(&s.ident));
            if !s.args.is_empty() {
                d.push(self.generic_args(&s.args, open));
            }
        }
        cat(d)
    }

    fn generic_args(&mut self, args: &[GenericArg], open: &str) -> Doc {
        let args = args
            .iter()
            .map(|a| match a {
                GenericArg::Type(t) => self.ty(t),
                GenericArg::Value(e) => match &e.kind {
                    ExprKind::Lit(_) => self.expr(e),
                    ExprKind::Unary(_, inner) if matches!(inner.kind, ExprKind::Lit(_)) => {
                        self.expr(e)
                    }
                    _ => cat(vec![text("{"), self.expr(e), text("}")]),
                },
                GenericArg::Assoc(n, t) => cat(vec![self.name(n), text(" = "), self.ty(t)]),
            })
            .collect();
        commas(open, args, ">", false)
    }

    fn fn_type(&mut self, word: Doc, ps: &[Type], ret: &Option<Box<Type>>) -> Doc {
        let ps = ps.iter().map(|t| self.ty(t)).collect();
        let mut d = vec![word, commas("(", ps, ")", false)];
        if let Some(r) = ret {
            d.push(text(" -> "));
            d.push(self.ty(r));
        }
        cat(d)
    }

    fn ty(&mut self, t: &Type) -> Doc {
        match &t.kind {
            TypeKind::Path(p) => self.path_with(p, "<"),
            TypeKind::Ref(m, t) => cat(vec![text(if *m { "&mut " } else { "&" }), self.ty(t)]),
            TypeKind::Ptr(m, t) => {
                cat(vec![text(if *m { "*mut " } else { "*const " }), self.ty(t)])
            }
            TypeKind::Slice(t) => cat(vec![text("["), self.ty(t), text("]")]),
            TypeKind::Array(t, n) => {
                cat(vec![text("["), self.ty(t), text("; "), self.expr(n), text("]")])
            }
            TypeKind::Tuple(ts) => self.tuple(ts, Self::ty),
            TypeKind::Fn(ps, r) => self.fn_type(text("fn"), ps, r),
            TypeKind::FnTrait(n, ps, r) => {
                let word = self.name(n);
                self.fn_type(word, ps, r)
            }
            TypeKind::Dyn(ts) => cat(vec![text("dyn "), self.bounds(ts)]),
            TypeKind::Impl(ts) => cat(vec![text("impl "), self.bounds(ts)]),
            TypeKind::Never => text("!"),
            TypeKind::Infer => text("_"),
            TypeKind::Known(_) | TypeKind::FieldOf(..) => unreachable!("no source has this"),
        }
    }

    fn tuple<T>(&mut self, xs: &[T], mut f: impl FnMut(&mut Self, &T) -> Doc) -> Doc {
        if let [x] = xs {
            return cat(vec![text("("), f(self, x), text(",)")]);
        }
        let xs = xs.iter().map(|x| f(self, x)).collect();
        commas("(", xs, ")", false)
    }

    fn pat_lit(&mut self, l: &PatLit) -> Doc {
        cat(vec![text(if l.negative { "-" } else { "" }), self.verbatim(l.lit.span)])
    }

    fn pat(&mut self, p: &Pat) -> Doc {
        match &p.kind {
            PatKind::Wild => text("_"),
            PatKind::Rest => text(".."),
            PatKind::Bind { mutable, name, sub } => {
                let mut d = vec![text(if *mutable { "mut " } else { "" }), self.name(name)];
                if let Some(s) = sub {
                    d.push(text(" @ "));
                    d.push(self.pat(s));
                }
                cat(d)
            }
            PatKind::Lit(l) => self.pat_lit(l),
            PatKind::Range { lo, hi, inclusive } => cat(vec![
                self.pat_lit(lo),
                text(if *inclusive { "..=" } else { ".." }),
                self.pat_lit(hi),
            ]),
            PatKind::Ref(m, p) => cat(vec![text(if *m { "&mut " } else { "&" }), self.pat(p)]),
            PatKind::Tuple(ps) if matches!(&ps[..], [Pat { kind: PatKind::Rest, .. }]) => {
                text("(..)")
            }
            PatKind::Tuple(ps) => self.tuple(ps, Self::pat),
            PatKind::Slice(ps) => {
                let ps = ps.iter().map(|p| self.pat(p)).collect();
                commas("[", ps, "]", false)
            }
            PatKind::Path(p) => self.path(p),
            PatKind::TupleStruct(path, ps) => {
                let ps = ps.iter().map(|p| self.pat(p)).collect();
                cat(vec![self.path(path), commas("(", ps, ")", false)])
            }
            PatKind::Struct { path, fields, rest } => {
                let mut rows: Vec<Doc> = fields
                    .iter()
                    .map(|(n, p)| {
                        let mut d = vec![self.name(n)];
                        if let Some(p) = p {
                            d.push(text(": "));
                            d.push(self.pat(p));
                        }
                        cat(d)
                    })
                    .collect();
                if *rest {
                    rows.push(text(".."));
                    // No comma may follow `..`, so this list stays on one line.
                    let rows = sep(rows, ", ");
                    return cat(vec![self.path(path), text(" { "), rows, text(" }")]);
                }
                cat(vec![self.path(path), text(" "), commas("{", rows, "}", true)])
            }
            PatKind::Or(ps) => {
                let mut d = Vec::new();
                for (i, p) in ps.iter().enumerate() {
                    if i > 0 {
                        d.push(Doc::Line);
                        d.push(text("| "));
                    }
                    d.push(self.pat(p));
                }
                Doc::Group(d)
            }
            PatKind::Paren(p) => cat(vec![text("("), self.pat(p), text(")")]),
        }
    }

    // Statements and expressions

    /// `open` puts the block on several lines even if it would fit on one.
    fn block(&mut self, b: &Block, open: bool) -> Doc {
        if let (false, [], Some(tail)) = (open, &b.stmts[..], &b.tail)
            && !self.has_comments(b.span)
        {
            let tail = self.expr(tail);
            return cat(vec![text("{"), Doc::Indent(vec![Doc::Line, tail]), Doc::Line, text("}")]);
        }
        enum Row<'b> {
            Stmt(&'b Stmt),
            Tail(&'b Expr),
        }
        let mut rows: Vec<Row> = b.stmts.iter().map(Row::Stmt).collect();
        rows.extend(b.tail.as_deref().map(Row::Tail));
        let span = |r: &Row| match r {
            Row::Stmt(s) => s.span,
            Row::Tail(e) => e.span,
        };
        let rows = self.lines(
            &rows,
            b.span.hi,
            span,
            |_, _| false,
            |f, r| match r {
                Row::Stmt(s) => f.stmt(s),
                Row::Tail(e) => f.expr(e),
            },
        );
        self.braces(rows)
    }

    fn stmt(&mut self, s: &Stmt) -> Doc {
        match &s.kind {
            StmtKind::Let { pat, ty, init, els } => {
                let mut d = vec![text("let "), self.pat(pat)];
                if let Some(t) = ty {
                    d.push(text(": "));
                    d.push(self.ty(t));
                }
                if let Some(e) = init {
                    d.push(text(" = "));
                    d.push(self.expr(e));
                }
                if let Some(b) = els {
                    d.push(text(" else "));
                    let b = self.block(b, false);
                    d.push(Doc::Group(vec![b]));
                }
                d.push(text(";"));
                cat(d)
            }
            StmtKind::Item(i) => self.item(i),
            StmtKind::Expr { expr, semi } => {
                let d =
                    if expr.kind.is_block_like() { self.open_expr(expr) } else { self.expr(expr) };
                cat(vec![d, text(if *semi { ";" } else { "" })])
            }
            StmtKind::Defer { on_failure, expr } => {
                let end = if expr.kind.is_block_like() { "" } else { ";" };
                let word = if *on_failure { "errdefer " } else { "defer " };
                cat(vec![text(word), self.expr(expr), text(end)])
            }
            StmtKind::Invariant(e) => cat(vec![text("invariant "), self.expr(e), text(";")]),
            StmtKind::Decreases(e) => cat(vec![text("decreases "), self.expr(e), text(";")]),
            StmtKind::Ghost(b) => cat(vec![text("ghost "), self.block(b, true)]),
        }
    }

    /// A block-like expression used as a statement always gets several lines.
    fn open_expr(&mut self, e: &Expr) -> Doc {
        match &e.kind {
            ExprKind::Block(b) => self.block(b, true),
            ExprKind::If { cond, then, els } => self.if_expr(cond, then, els, true),
            _ => self.expr(e),
        }
    }

    fn if_expr(&mut self, cond: &[Cond], then: &Block, els: &Option<Box<Expr>>, open: bool) -> Doc {
        let mut d = vec![text("if "), self.cond(cond), text(" "), self.block(then, open)];
        if let Some(e) = els {
            d.push(text(" else "));
            d.push(match &e.kind {
                ExprKind::Block(b) => self.block(b, open),
                ExprKind::If { cond, then, els } => self.if_expr(cond, then, els, open),
                _ => self.expr(e),
            });
        }
        cat(d)
    }

    fn cond(&mut self, cond: &[Cond]) -> Doc {
        let mut d = Vec::new();
        for (i, c) in cond.iter().enumerate() {
            if i > 0 {
                d.push(Doc::Line);
                d.push(text("&& "));
            }
            match c {
                Cond::Let(p, e) => {
                    d.extend([text("let "), self.pat(p), text(" = "), self.expr(e)]);
                }
                Cond::Expr(e) => d.push(self.expr(e)),
            }
        }
        Doc::Group(vec![Doc::Indent(d)])
    }

    fn args(&mut self, args: &[Expr]) -> Doc {
        if let Some((last, first)) = args.split_last()
            && hugs(last)
            && !first.iter().any(hugs)
        {
            let args = args.iter().map(|a| self.expr(a)).collect();
            return cat(vec![text("("), sep(args, ", "), text(")")]);
        }
        let args = args.iter().map(|a| self.expr(a)).collect();
        commas("(", args, ")", false)
    }

    fn arms(&mut self, arms: &[Arm], end: u32) -> Doc {
        let rows = self.lines(
            arms,
            end,
            |a| a.span,
            |_, _| false,
            |f, a| {
                let mut d = vec![f.pat(&a.pat)];
                if let Some(t) = &a.ty {
                    d.extend([text(": "), f.ty(t)]);
                }
                if let Some(g) = &a.guard {
                    d.push(text(" if "));
                    d.push(f.expr(g));
                }
                d.push(text(" => "));
                match &a.body.kind {
                    ExprKind::Block(b) => {
                        let b = f.block(b, false);
                        d.push(Doc::Group(vec![b]));
                    }
                    _ => {
                        d.push(f.expr(&a.body));
                        d.push(text(","));
                    }
                }
                cat(d)
            },
        );
        self.braces(rows)
    }

    fn operands<'b>(&self, op: BinOp, e: &'b Expr, out: &mut Vec<(BinOp, &'b Expr)>) {
        match &e.kind {
            ExprKind::Binary(o, a, b) if level(*o) == level(op) => {
                self.operands(op, a, out);
                out.push((*o, b));
            }
            _ => out.push((op, e)),
        }
    }

    fn chain(&mut self, e: &Expr, links: &mut Vec<Doc>, calls: &mut usize) -> Option<Doc> {
        let (inner, link) = match &e.kind {
            ExprKind::MethodCall { recv, name, targs, args } => {
                let base = self.chain(recv, links, calls);
                *calls += 1;
                let mut d = vec![text("."), self.name(name)];
                if !targs.is_empty() {
                    d.push(self.generic_args(targs, "::<"));
                }
                d.push(self.args(args));
                links.push(Doc::Soft);
                links.extend(d);
                return base;
            }
            ExprKind::Field(inner, name) => (inner, cat(vec![text("."), self.name(name)])),
            ExprKind::Question(inner) => (inner, text("?")),
            ExprKind::Index(inner, i) => {
                let base = self.chain(inner, links, calls);
                links.extend([text("["), self.expr(i), text("]")]);
                return base;
            }
            ExprKind::Call(inner, args) => {
                let base = self.chain(inner, links, calls);
                let args = self.args(args);
                links.push(args);
                return base;
            }
            _ => {
                let d = self.expr(e);
                return Some(d);
            }
        };
        let base = self.chain(inner, links, calls);
        links.push(link);
        base
    }

    fn label(&self, label: &Option<Ident>) -> Doc {
        text(label.as_ref().map(|l| format!("'{}: ", l.name)).unwrap_or_default())
    }

    fn expr(&mut self, e: &Expr) -> Doc {
        let end = e.span.hi;
        match &e.kind {
            ExprKind::Lit(_) | ExprKind::Text(_) => self.verbatim(e.span),
            ExprKind::Path(p) => self.path(p),
            ExprKind::Struct { path, fields, base } => {
                let has_base = base.is_some();
                let mut rows: Vec<Doc> = fields
                    .iter()
                    .map(|(n, v)| {
                        let mut d = vec![self.name(n)];
                        if let Some(v) = v {
                            d.push(text(": "));
                            d.push(self.expr(v));
                        }
                        cat(d)
                    })
                    .collect();
                if let Some(b) = base {
                    rows.push(cat(vec![text(".."), self.expr(b)]));
                }
                let mut list = commas("{", rows, "}", true);
                if has_base
                    && let Doc::Group(ds) = &mut list
                    && let Doc::Indent(inner) = &mut ds[1]
                {
                    // No comma may follow the base.
                    inner.pop();
                }
                cat(vec![self.path(path), text(" "), list])
            }
            ExprKind::Tuple(es) => self.tuple(es, Self::expr),
            ExprKind::Paren(e) => cat(vec![text("("), self.expr(e), text(")")]),
            ExprKind::Array(es) => {
                let es = es.iter().map(|e| self.expr(e)).collect();
                commas("[", es, "]", false)
            }
            ExprKind::Repeat(e, n) => {
                cat(vec![text("["), self.expr(e), text("; "), self.expr(n), text("]")])
            }
            ExprKind::Unary(op, e) => {
                let op = match op {
                    UnOp::Neg => "-",
                    UnOp::Not => "!",
                    UnOp::Deref => "*",
                };
                cat(vec![text(op), self.expr(e)])
            }
            ExprKind::Ref(m, e) => cat(vec![text(if *m { "&mut " } else { "&" }), self.expr(e)]),
            ExprKind::Binary(op, ..) => {
                let mut parts = Vec::new();
                self.operands(*op, e, &mut parts);
                let mut rest = Vec::new();
                let first = self.expr(parts[0].1);
                for (op, e) in &parts[1..] {
                    rest.push(Doc::Line);
                    rest.push(text(format!("{} ", op.text())));
                    rest.push(self.expr(e));
                }
                Doc::Group(vec![first, Doc::Indent(rest)])
            }
            ExprKind::Assign(op, a, b) => {
                let op = op.map(BinOp::text).unwrap_or("");
                cat(vec![self.expr(a), text(format!(" {op}= ")), self.expr(b)])
            }
            ExprKind::Range { lo, hi, inclusive } => {
                let mut d = Vec::new();
                if let Some(e) = lo {
                    d.push(self.expr(e));
                }
                d.push(text(if *inclusive { "..=" } else { ".." }));
                if let Some(e) = hi {
                    d.push(self.expr(e));
                }
                cat(d)
            }
            ExprKind::Cast(e, t) => cat(vec![self.expr(e), text(" as "), self.ty(t)]),
            ExprKind::MethodCall { .. }
            | ExprKind::Call(..)
            | ExprKind::Field(..)
            | ExprKind::Index(..)
            | ExprKind::Question(_) => {
                let mut links = Vec::new();
                let mut calls = 0;
                let base = self.chain(e, &mut links, &mut calls).unwrap_or_else(|| text(""));
                if calls >= 3 {
                    return Doc::Group(vec![base, Doc::Indent(links)]);
                }
                links.retain(|d| !matches!(d, Doc::Soft));
                links.insert(0, base);
                cat(links)
            }
            ExprKind::Catch(e, arms) => {
                cat(vec![self.expr(e), text(" catch "), self.arms(arms, end)])
            }
            ExprKind::Block(b) => {
                let b = self.block(b, false);
                Doc::Group(vec![b])
            }
            ExprKind::Unsafe(b) => self.word_block("unsafe ", b),
            ExprKind::Try(b) => self.word_block("try ", b),
            ExprKind::Scope(b) => self.word_block("scope ", b),
            ExprKind::If { cond, then, els } => {
                let chained =
                    matches!(els.as_deref(), Some(Expr { kind: ExprKind::If { .. }, .. }));
                Doc::Group(vec![self.if_expr(cond, then, els, chained)])
            }
            ExprKind::Match(e, arms) => {
                cat(vec![text("match "), self.expr(e), text(" "), self.arms(arms, end)])
            }
            ExprKind::Loop { label, body } => {
                cat(vec![self.label(label), text("loop "), self.block(body, true)])
            }
            ExprKind::While { label, cond, body } => cat(vec![
                self.label(label),
                text("while "),
                self.cond(cond),
                text(" "),
                self.block(body, true),
            ]),
            ExprKind::For { label, pat, iter, body } => cat(vec![
                self.label(label),
                text("for "),
                self.pat(pat),
                text(" in "),
                self.expr(iter),
                text(" "),
                self.block(body, true),
            ]),
            ExprKind::Break(label, e) => {
                let mut d = vec![text("break")];
                if let Some(l) = label {
                    d.push(text(format!(" '{}", l.name)));
                }
                self.operand(&mut d, e);
                cat(d)
            }
            ExprKind::Continue(label) => {
                text(label.as_ref().map_or("continue".into(), |l| format!("continue '{}", l.name)))
            }
            ExprKind::Return(e) => {
                let mut d = vec![text("return")];
                self.operand(&mut d, e);
                cat(d)
            }
            ExprKind::Fail(e) => cat(vec![text("fail "), self.expr(e)]),
            ExprKind::Closure { is_move, params, ret, body } => {
                let params = params
                    .iter()
                    .map(|(p, t)| {
                        let mut d = vec![self.pat(p)];
                        if let Some(t) = t {
                            d.push(text(": "));
                            d.push(self.ty(t));
                        }
                        cat(d)
                    })
                    .collect();
                let mut d = vec![text(if *is_move { "move |" } else { "|" })];
                d.push(sep(params, ", "));
                d.push(text("| "));
                if let Some(t) = ret {
                    d.push(text("-> "));
                    d.push(self.ty(t));
                    d.push(text(" "));
                }
                d.push(self.expr(body));
                cat(d)
            }
            ExprKind::Provide(layers, b) => {
                let layers = layers.iter().map(|e| self.expr(e)).collect();
                let head = commas("{", layers, "}", true);
                cat(vec![text("provide "), head, text(" "), self.block(b, true)])
            }
            ExprKind::Race(es) => {
                let way = |e: &Expr| match &e.kind {
                    ExprKind::Closure { body, .. } => self.expr(body),
                    _ => unreachable!("each way is a closure"),
                };
                let es = es.iter().map(way).collect();
                cat(vec![text("race "), commas("{", es, "}", true)])
            }
        }
    }

    fn word_block(&mut self, word: &str, b: &Block) -> Doc {
        let b = self.block(b, false);
        cat(vec![text(word), Doc::Group(vec![b])])
    }

    fn operand(&mut self, d: &mut Vec<Doc>, e: &Option<Box<Expr>>) {
        if let Some(e) = e {
            d.push(text(" "));
            d.push(self.expr(e));
        }
    }
}
