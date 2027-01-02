//! The language server: errors, suggestions, layout, types, names and colours for an editor.
//!
//! Every change checks the whole program again, which takes milliseconds.

mod edit;
mod fix;
pub mod json;

use ahom_check::{Kind, Notes};
use ahom_syntax::ast::{File, Item, ItemKind, TypeKind};
use ahom_syntax::source::SourceFile;
use ahom_syntax::{Diagnostic, FileId, SourceMap, Span, loader};
use json::{Json, map};
use std::collections::{BTreeMap, HashMap};
use std::io::{BufRead, Write};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};

/// A longer message is refused.
const MAX_MESSAGE: usize = 1 << 28;

/// Answers an editor until it says goodbye. Gives the exit status.
pub fn serve(mut input: impl BufRead, output: impl Write) -> u8 {
    let mut server = Server { output, texts: HashMap::new(), shown: Vec::new(), last: None };
    let mut asked_to_stop = false;
    while let Some(text) = read(&mut input) {
        let Some(m) = Json::parse(&text) else { continue };
        match m.get("method").str() {
            Some("exit") => return if asked_to_stop { 0 } else { 1 },
            Some(method) => {
                asked_to_stop |= method == "shutdown";
                if server.message(method, &m).is_err() {
                    return 1;
                }
            }
            None => {}
        }
    }
    1
}

fn read(input: &mut impl BufRead) -> Option<String> {
    let mut size = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':')
            && name.eq_ignore_ascii_case("content-length")
        {
            size = value.trim().parse().ok().filter(|n| *n <= MAX_MESSAGE);
        }
    }
    let mut body = vec![0; size?];
    input.read_exact(&mut body).ok()?;
    String::from_utf8(body).ok()
}

/// A program as it was when it was last checked.
struct Program {
    map: SourceMap,
    diags: Vec<Diagnostic>,
    notes: Notes,
}

struct Server<W> {
    output: W,
    /// What the editor holds, which is newer than the disk.
    texts: HashMap<PathBuf, String>,
    /// Files for which the editor shows messages.
    shown: Vec<PathBuf>,
    last: Option<Program>,
}

/// How far a program is looked at.
#[derive(Clone, Copy, PartialEq)]
enum Depth {
    /// Even if it does not parse.
    Broken,
    Whole,
    /// Functions with `#[verified]` are proved as well.
    Proofs,
}

impl<W: Write> Server<W> {
    fn send(&mut self, mut m: Vec<(&str, Json)>) -> std::io::Result<()> {
        m.insert(0, ("jsonrpc", "2.0".into()));
        let m = Json::Map(m.into_iter().map(|(k, v)| (k.to_string(), v)).collect()).to_string();
        write!(self.output, "Content-Length: {}\r\n\r\n{m}", m.len())?;
        self.output.flush()
    }

    fn message(&mut self, method: &str, m: &Json) -> std::io::Result<()> {
        let params = m.get("params");
        let path = params.get("textDocument.uri").str().and_then(to_path);
        let id = m.get("id").clone();
        if id == Json::Null {
            let Some(path) = path else { return Ok(()) };
            match method {
                "textDocument/didOpen" => {
                    let text = params.get("textDocument.text").str().unwrap_or("");
                    self.texts.insert(path.clone(), text.to_string());
                }
                "textDocument/didChange" => {
                    // Each change holds the whole text.
                    let Some(change) = params.get("contentChanges").list().last() else {
                        return Ok(());
                    };
                    let text = change.get("text").str().unwrap_or("");
                    self.texts.insert(path.clone(), text.to_string());
                }
                "textDocument/didSave" => {}
                "textDocument/didClose" => {
                    self.texts.remove(&path);
                    return Ok(());
                }
                _ => return Ok(()),
            }
            // Proofs can take a moment, which is too long while someone types.
            return self.check(&path, method != "textDocument/didChange");
        }
        let result = match method {
            "initialize" => capabilities(),
            "shutdown" => Json::Null,
            "textDocument/formatting" => path.map_or(Json::Null, |p| self.format(&p)),
            "textDocument/documentSymbol" => path.map_or(Json::Null, |p| self.outline(&p)),
            "textDocument/hover" => self.at(path, params, Self::hover),
            "textDocument/definition" => self.at(path, params, Self::definition),
            "textDocument/references" => self.at(path, params, Self::references),
            "textDocument/documentHighlight" => self.at(path, params, Self::highlights),
            "textDocument/prepareRename" => self.at(path, params, |_, p, file, at| {
                // What belongs to the language keeps its name.
                let to = edit::target(p, file, at)?;
                let name = edit::name_at(p, file, at)?;
                is_real(p.map.file(to.file)).then(|| range(p.map.file(file), name))
            }),
            "textDocument/completion" => self.near(path, params, Self::completion),
            "textDocument/signatureHelp" => self.near(path, params, Self::signature),
            "textDocument/codeAction" => {
                path.and_then(|p| self.fixes(&p, params)).unwrap_or(Json::List(Vec::new()))
            }
            "textDocument/inlayHint" => {
                path.and_then(|p| self.hints(&p)).unwrap_or(Json::List(Vec::new()))
            }
            "textDocument/semanticTokens/full" => {
                path.and_then(|p| self.colours(&p)).unwrap_or(Json::Null)
            }
            "textDocument/rename" => {
                let place = path.as_deref().and_then(|p| Some((p, self.place(p, params)?)));
                let new = params.get("newName").str().unwrap_or("");
                let done = match place {
                    Some((path, at)) => {
                        catch_unwind(AssertUnwindSafe(|| self.rename(path, at as u32, new)))
                            .unwrap_or(Err("the checker failed".into()))
                    }
                    None => Err("there is no such place".into()),
                };
                match done {
                    Ok(edits) => edits,
                    Err(message) => {
                        let error =
                            map([("code", Json::Num(-32803.0)), ("message", message.into())]);
                        return self.send(vec![("id", id), ("error", error)]);
                    }
                }
            }
            _ => {
                let error = map([
                    ("code", Json::Num(-32601.0)),
                    ("message", format!("`{method}` is not supported").into()),
                ]);
                return self.send(vec![("id", id), ("error", error)]);
            }
        };
        self.send(vec![("id", id), ("result", result)])
    }

    fn text(&self, path: &Path) -> std::io::Result<String> {
        match self.texts.get(path) {
            Some(t) => Ok(t.clone()),
            None => std::fs::read_to_string(path),
        }
    }

    /// The program that a file belongs to. It is its own if no other one names it.
    /// `new` has texts that are not in the editor yet.
    fn load(&self, path: &Path, new: &HashMap<PathBuf, String>) -> Option<loader::Loaded> {
        let read = |p: &Path| match new.get(p) {
            Some(t) => Ok(t.clone()),
            None => self.text(p),
        };
        for dir in path.ancestors().skip(1) {
            for root in ["src/main.ah", "main.ah", "src/lib.ah"].map(|f| dir.join(f)) {
                if root.is_file()
                    && let Ok(l) = loader::load_with(&root, &read)
                    && l.map.files().any(|(_, f)| Path::new(&f.name) == path)
                {
                    return Some(l);
                }
            }
        }
        loader::load_with(path, &read).ok()
    }

    /// Checks a program.
    fn program(
        &self,
        path: &Path,
        new: &HashMap<PathBuf, String>,
        depth: Depth,
    ) -> Option<Program> {
        let check = || {
            let mut l = self.load(path, new)?;
            if depth != Depth::Broken && l.diags.iter().any(Diagnostic::is_error) {
                return Some(Program { map: l.map, diags: l.diags, notes: Notes::default() });
            }
            let mut checked = ahom_check::inspect(&mut l.map, &l.root);
            if depth == Depth::Proofs
                && let Some(p) = &checked.program
            {
                checked.diags.extend(ahom_verify::prove_marked(p).diags);
            }
            Some(Program { map: l.map, diags: checked.diags, notes: checked.notes })
        };
        // A bug in the checker says nothing about the program, and must not end the server.
        catch_unwind(AssertUnwindSafe(check)).ok()?
    }

    fn place(&self, path: &Path, params: &Json) -> Option<usize> {
        let line = params.get("position.line").num()?;
        let column = params.get("position.character").num()?;
        offset(&self.text(path).ok()?, line, column).map(|o| o as usize)
    }

    /// Answers a question about a place in a text that is still being written.
    fn near(
        &self,
        path: Option<PathBuf>,
        params: &Json,
        f: impl Fn(&Self, &Path, usize) -> Option<Json>,
    ) -> Json {
        let find = || {
            let path = path?;
            f(self, &path, self.place(&path, params)?)
        };
        find().unwrap_or(Json::Null)
    }

    fn check(&mut self, path: &Path, prove: bool) -> std::io::Result<()> {
        let program =
            self.program(path, &HashMap::new(), if prove { Depth::Proofs } else { Depth::Whole });
        let Some(program) = program else { return Ok(()) };
        let mut all: BTreeMap<PathBuf, Vec<Json>> = BTreeMap::new();
        for (_, f) in program.map.files().filter(|(_, f)| is_real(f)) {
            all.insert(PathBuf::from(&f.name), Vec::new());
        }
        for d in &program.diags {
            let f = program.map.file(d.span.file);
            if let Some(list) = all.get_mut(Path::new(&f.name)) {
                list.push(diagnostic(d, &program.map));
            }
        }
        let gone = self.shown.iter().filter(|p| !all.contains_key(*p) && **p == *path);
        let gone: Vec<PathBuf> = gone.cloned().collect();
        gone.into_iter().for_each(|p| drop(all.insert(p, Vec::new())));
        for (path, diags) in all {
            if diags.is_empty() && !self.shown.contains(&path) && !self.texts.contains_key(&path) {
                continue;
            }
            let params =
                map([("uri", to_uri(&path).into()), ("diagnostics", Json::List(diags.clone()))]);
            self.shown.retain(|p| *p != path);
            if !diags.is_empty() {
                self.shown.push(path);
            }
            self.send(vec![
                ("method", "textDocument/publishDiagnostics".into()),
                ("params", params),
            ])?;
        }
        // Without notes, those of the last program that parsed are of more use.
        if !program.notes.types.is_empty() || self.last.is_none() {
            self.last = Some(program);
        }
        Ok(())
    }

    fn format(&self, path: &Path) -> Json {
        let Ok(text) = self.text(path) else { return Json::Null };
        let done = catch_unwind(|| ahom_fmt::format(FileId(0), &text).ok());
        let Ok(Some(new)) = done else { return Json::Null };
        if new == text {
            return Json::List(Vec::new());
        }
        let file = one_file(&text);
        let edit = map([
            ("range", range(&file, Span::new(FileId(0), 0, text.len()))),
            ("newText", new.into()),
        ]);
        Json::List(vec![edit])
    }

    fn outline(&self, path: &Path) -> Json {
        let Ok(text) = self.text(path) else { return Json::Null };
        let parsed = ahom_syntax::parser::parse(FileId(0), &text);
        let File { items, .. } = &parsed.file;
        symbols(items, &one_file(&text))
    }

    /// Answers a question about a place in a file.
    fn at(
        &self,
        path: Option<PathBuf>,
        params: &Json,
        f: impl Fn(&Self, &Program, FileId, u32) -> Option<Json>,
    ) -> Json {
        let find = || {
            let (path, p) = (path?, self.last.as_ref()?);
            let (id, file) = p.map.files().find(|(_, f)| Path::new(&f.name) == path)?;
            let line = params.get("position.line").num()?;
            let column = params.get("position.character").num()?;
            f(self, p, id, offset(&file.text, line, column)?)
        };
        find().unwrap_or(Json::Null)
    }

    fn hover(&self, p: &Program, file: FileId, at: u32) -> Option<Json> {
        let mut parts = Vec::new();
        let mut span = None;
        if let Some((from, to)) = link(&p.notes, file, at) {
            span = Some(from);
            if is_variable(p, to) {
                let of = |at: Span| p.notes.types.iter().find(|t| t.0 == at);
                let name = &p.map.file(to.file).text[to.lo as usize..to.hi as usize];
                let ty = of(to).or_else(|| of(from));
                parts.push(code(&ty.map_or(name.to_string(), |(_, ty)| format!("{name}: {ty}"))));
            } else {
                let (header, docs) = declaration(p.map.file(to.file), to);
                parts.push(code(&header));
                parts.extend((!docs.is_empty()).then_some(docs));
            }
        } else {
            let (s, ty) = narrowest(p.notes.types.iter().map(|t| (t.0, &t.1)), file, at)?;
            span.replace(s);
            parts.push(code(ty));
        }
        let contents = map([("kind", "markdown".into()), ("value", parts.join("\n\n").into())]);
        Some(map([("contents", contents), ("range", range(p.map.file(file), span?))]))
    }

    fn definition(&self, p: &Program, file: FileId, at: u32) -> Option<Json> {
        location(p, link(&p.notes, file, at)?.1)
    }

    /// Everything that leads to the same declaration, and the declaration itself.
    fn references(&self, p: &Program, file: FileId, at: u32) -> Option<Json> {
        let to = edit::target(p, file, at)?;
        let mut all: Vec<Span> = p.notes.links.iter().filter(|l| l.1 == to).map(|l| l.0).collect();
        all.push(to);
        all.sort_by_key(|s| (s.file.0, s.lo));
        all.dedup();
        Some(Json::List(all.into_iter().filter_map(|s| location(p, s)).collect()))
    }
}

fn capabilities() -> Json {
    let yes = || Json::Bool(true);
    let texts = |all: &[&str]| Json::List(all.iter().map(|t| (*t).into()).collect());
    let legend =
        map([("tokenTypes", texts(&edit::COLOURS)), ("tokenModifiers", Json::List(Vec::new()))]);
    let colours = map([("legend", legend), ("full", yes())]);
    let capabilities = map([
        ("textDocumentSync", map([("openClose", yes()), ("change", 1.into()), ("save", yes())])),
        ("documentFormattingProvider", yes()),
        ("documentSymbolProvider", yes()),
        ("hoverProvider", yes()),
        ("definitionProvider", yes()),
        ("referencesProvider", yes()),
        ("documentHighlightProvider", yes()),
        ("renameProvider", map([("prepareProvider", yes())])),
        ("completionProvider", map([("triggerCharacters", texts(&[".", ":"]))])),
        ("signatureHelpProvider", map([("triggerCharacters", texts(&["(", ","]))])),
        ("semanticTokensProvider", colours),
        ("codeActionProvider", yes()),
        ("inlayHintProvider", yes()),
    ]);
    let version = env!("CARGO_PKG_VERSION").into();
    map([
        ("capabilities", capabilities),
        ("serverInfo", map([("name", "ahom".into()), ("version", version)])),
    ])
}

/// The prelude and `std` are part of the compiler, so no editor can open it.
fn is_real(f: &SourceFile) -> bool {
    !f.name.starts_with('<')
}

fn one_file(text: &str) -> SourceFile {
    SourceFile::new(String::new(), text.to_string())
}

fn code(text: &str) -> String {
    format!("```ahom\n{text}\n```")
}

fn covers(s: Span, file: FileId, at: u32) -> bool {
    s.file == file && s.lo <= at && at <= s.hi
}

fn narrowest<'n, T>(
    all: impl Iterator<Item = (Span, &'n T)>,
    file: FileId,
    at: u32,
) -> Option<(Span, &'n T)> {
    // The first of the narrowest: coercions add others with the same span later.
    all.filter(|(s, _)| covers(*s, file, at)).min_by_key(|(s, _)| s.hi - s.lo)
}

fn link(notes: &Notes, file: FileId, at: u32) -> Option<(Span, Span)> {
    narrowest(notes.links.iter().map(|l| (l.0, &l.1)), file, at).map(|(s, to)| (s, *to))
}

fn location(p: &Program, s: Span) -> Option<Json> {
    let f = p.map.file(s.file);
    let uri = to_uri(Path::new(&f.name));
    is_real(f).then(|| map([("uri", uri.into()), ("range", range(f, s))]))
}

/// Whether a variable is declared at a place. Those have no header and no comments.
fn is_variable(p: &Program, at: Span) -> bool {
    p.notes.kinds.iter().any(|(s, kind)| *s == at && *kind == Kind::Variable)
}

/// Words in front of the name of an item.
const ITEMS: [&str; 10] =
    ["fn", "struct", "enum", "trait", "type", "const", "static", "mod", "service", "layer"];

/// What the declaration of something says, without the body of an item, and the comments above it.
/// This is for all but variables.
fn declaration(f: &SourceFile, name: Span) -> (String, String) {
    let text = &f.text;
    let (lo, hi) = (name.lo as usize, name.hi as usize);
    let start = text[..lo].rfind(['\n', '{', '}', ';']).map_or(0, |i| i + 1);
    let header = if is_item(&text[start..lo]) {
        // What follows the item does not matter.
        let parsed = ahom_syntax::parser::parse(FileId(0), &text[start..]);
        parsed.file.items.first().map(|i| head(i, &text[start..], hi - start))
    } else {
        None
    };
    (header.unwrap_or_else(|| member(text, lo, hi)), comments(f, name))
}

/// The comments above a declaration.
fn comments(f: &SourceFile, name: Span) -> String {
    let lo = name.lo as usize;
    let start = f.line(lo).1;
    // Those above `struct P { x: i32 }` are not about `x`.
    if f.text[start..lo].contains('{') { String::new() } else { f.docs(lo) }
}

/// Whether the text in front of a name makes it the name of an item.
fn is_item(before: &str) -> bool {
    let mut left = before.trim_end();
    // As in `layer Store::memory`.
    while let Some(path) = left.strip_suffix("::") {
        left = path.trim_end_matches(|c: char| c.is_alphanumeric() || c == '_').trim_end();
    }
    left.split_whitespace().last().is_some_and(|w| ITEMS.contains(&w))
}

/// An item without its attributes and its body. Its name ends at `name`.
fn head(item: &Item, text: &str, name: usize) -> String {
    let start = item.attrs.last().map_or(item.span.lo, |a| a.span.hi) as usize;
    let end = item.span.hi as usize;
    let open = |from: usize| text[from..end].find('{').map_or(end, |i| from + i);
    let end = match &item.kind {
        ItemKind::Fn(x) => x.body.as_ref().map_or(end, |b| b.span.lo as usize),
        ItemKind::Layer(x) => {
            let params = x.params.iter().flatten().last().map(|p| p.span);
            open(x.clauses.last().map(|c| c.span).or(params).map_or(name, |s| s.hi as usize))
        }
        ItemKind::Const(x) | ItemKind::Static(x) if text[start..end].trim().contains('\n') => {
            x.ty.span.hi as usize
        }
        ItemKind::Const(_) | ItemKind::Static(_) | ItemKind::TypeAlias(_) => end,
        _ => open(name),
    };
    let header = text[start..end].trim();
    let header = header.strip_suffix(';').unwrap_or(header);
    // Lines after the first one keep their layout, but not the one of what is around them.
    let indent = text.len() - text.trim_start().len();
    let lines = header.lines().map(|l| {
        let own = l.len() - l.trim_start().len();
        l[own.min(indent)..].trim_end()
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// A field or a variant with its type. Its name is between `lo` and `hi`.
fn member(text: &str, lo: usize, hi: usize) -> String {
    let start = text[..lo].rfind(['\n', '{', ',']).map_or(0, |i| i + 1);
    let mut depth = 0;
    let mut last = ' ';
    let end = text[hi..].char_indices().find(|(i, c)| {
        let over = depth == 0 && (matches!(c, ',' | '\n') || text[hi + i..].starts_with("//"));
        match c {
            '(' | '[' | '{' | '<' => depth += 1,
            '>' if last == '-' => {}
            ')' | ']' | '}' | '>' => depth -= 1,
            _ => {}
        }
        last = *c;
        over || depth < 0
    });
    let end = end.map_or(text.len(), |(i, _)| hi + i);
    // A longer one goes over several lines.
    text[start..end].split_whitespace().collect::<Vec<_>>().join(" ")
}

fn diagnostic(d: &Diagnostic, m: &SourceMap) -> Json {
    let mut message = d.message.clone();
    if !d.label.is_empty() {
        message += &format!("\n{}", d.label);
    }
    let mut related = Vec::new();
    for (span, text) in &d.notes {
        match span {
            Some(s) if is_real(m.file(s.file)) => {
                let f = m.file(s.file);
                let uri = to_uri(Path::new(&f.name));
                let at = map([("uri", uri.into()), ("range", range(f, *s))]);
                related.push(map([("location", at), ("message", text.as_str().into())]));
            }
            _ => message += &format!("\nhelp: {text}"),
        }
    }
    map([
        ("range", range(m.file(d.span.file), d.span)),
        ("severity", if d.is_error() { 1 } else { 2 }.into()),
        ("code", d.code.into()),
        ("source", "ahom".into()),
        ("message", message.into()),
        ("relatedInformation", Json::List(related)),
    ])
}

fn symbols(items: &[Item], f: &SourceFile) -> Json {
    let mut out = Vec::new();
    for item in items {
        // The numbers are those of the protocol.
        let (name, kind, inner) = match &item.kind {
            ItemKind::Fn(x) => (&x.name, 12, None),
            ItemKind::Struct(x) => (&x.name, 23, None),
            ItemKind::Enum(x) => (&x.name, 10, None),
            ItemKind::Trait(x) => (&x.name, 11, Some(&x.members)),
            ItemKind::TypeAlias(x) => (&x.name, 5, None),
            ItemKind::Const(x) | ItemKind::Static(x) => (&x.name, 14, None),
            ItemKind::Mod(x) => (&x.name, 2, x.items.as_ref()),
            ItemKind::Service(x) => (&x.name, 11, Some(&x.fns)),
            ItemKind::Layer(x) => {
                let name = &f.text[x.path.span.lo as usize..x.path.span.hi as usize];
                let at = x.path.segments.last().map_or(x.path.span, |s| s.ident.span);
                out.push(symbol(name, 5, item.span, at, Some(&x.fns), f));
                continue;
            }
            ItemKind::Test(x) => {
                let name = &f.text[x.name.span.lo as usize..x.name.span.hi as usize];
                out.push(symbol(&format!("test {name}"), 12, item.span, x.name.span, None, f));
                continue;
            }
            ItemKind::Impl(x) => {
                let text = |s: Span| f.text[s.lo as usize..s.hi as usize].to_string();
                let name = match &x.of_trait {
                    Some(t) => format!("impl {} for {}", text(t.span), text(x.ty.span)),
                    None => format!("impl {}", text(x.ty.span)),
                };
                let at = match &x.ty.kind {
                    TypeKind::Path(p) => p.span,
                    _ => x.ty.span,
                };
                out.push(symbol(&name, 5, item.span, at, Some(&x.members), f));
                continue;
            }
            _ => continue,
        };
        out.push(symbol(&name.name, kind, item.span, name.span, inner, f));
    }
    Json::List(out)
}

fn symbol(
    name: &str,
    kind: usize,
    all: Span,
    at: Span,
    inner: Option<&Vec<Item>>,
    f: &SourceFile,
) -> Json {
    map([
        ("name", name.into()),
        ("kind", kind.into()),
        ("range", range(f, all)),
        ("selectionRange", range(f, at)),
        ("children", inner.map_or(Json::List(Vec::new()), |i| symbols(i, f))),
    ])
}

/// Lines count from 0, and columns in units of UTF-16.
fn range(f: &SourceFile, s: Span) -> Json {
    map([("start", position(f, s.lo as usize)), ("end", position(f, s.hi as usize))])
}

fn position(f: &SourceFile, offset: usize) -> Json {
    let mut offset = offset.min(f.text.len());
    while !f.text.is_char_boundary(offset) {
        offset -= 1;
    }
    let (line, start) = f.line(offset);
    let column = f.text[start..offset].encode_utf16().count();
    map([("line", line.into()), ("character", column.into())])
}

fn offset(text: &str, line: usize, column: usize) -> Option<u32> {
    let mut start = 0;
    for _ in 0..line {
        start += text[start..].find('\n')? + 1;
    }
    let mut left = column;
    for (i, c) in text[start..].char_indices() {
        if left == 0 || c == '\n' {
            return Some((start + i) as u32);
        }
        left = left.saturating_sub(c.len_utf16());
    }
    Some(text.len() as u32)
}

pub fn to_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let mut bytes = Vec::new();
    let mut left = rest.as_bytes();
    while let [b, tail @ ..] = left {
        left = tail;
        if *b == b'%' {
            let hex = std::str::from_utf8(left.get(..2)?).ok()?;
            bytes.push(u8::from_str_radix(hex, 16).ok()?);
            left = &left[2..];
        } else {
            bytes.push(*b);
        }
    }
    let path = String::from_utf8(bytes).ok()?;
    // `/C:/x` on Windows.
    let drive = path.as_bytes().get(2) == Some(&b':') && cfg!(windows);
    Some(PathBuf::from(if drive { &path[1..] } else { &path }))
}

pub fn to_uri(path: &Path) -> String {
    let text = path.display().to_string().replace('\\', if cfg!(windows) { "/" } else { "\\" });
    let mut out = String::from(if text.starts_with('/') { "file://" } else { "file:///" });
    for b in text.bytes() {
        match b {
            b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'-' | b'_' | b'.' | b'~' => {
                out.push(b as char)
            }
            _ => out += &format!("%{b:02X}"),
        }
    }
    out
}
