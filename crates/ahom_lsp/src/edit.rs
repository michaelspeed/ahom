//! Help with writing: what could stand at a place, the parameters of a call, new names for old
//! ones, and colours.

use crate::json::{Json, map};
use crate::{
    Depth, Program, Server, comments, declaration, is_real, is_variable, link, narrowest, range,
    to_uri,
};
use ahom_check::{Choice, Kind, MARK};
use ahom_syntax::lexer::{RESERVED, StrTok, Tok, Token, lex};
use ahom_syntax::source::SourceFile;
use ahom_syntax::{Diagnostic, FileId, Span};
use std::collections::{BTreeMap, HashMap};
use std::io::Write;
use std::path::{Path, PathBuf};

/// The kinds of names, in the order that the editor is told.
pub const COLOURS: [&str; 13] = [
    "keyword",
    "string",
    "number",
    "comment",
    "function",
    "type",
    "interface",
    "variable",
    "property",
    "enumMember",
    "namespace",
    "method",
    "operator",
];

impl<W: Write> Server<W> {
    /// Checks the program as if something stood at a place. What makes the text whole again is
    /// different each time, so this tries a few ends.
    fn with_mark(&self, path: &Path, at: usize) -> Option<(Program, FileId)> {
        let text = self.text(path).ok()?;
        let mut first = None;
        for end in ["", ";", ")", ");", ": 0", " {}", " => 0,", ")) {}"] {
            let text = format!("{}{MARK}{end}{}", text.get(..at)?, &text[at..]);
            let parsed = ahom_syntax::parser::parse(FileId(0), &text);
            if !parsed.diags.iter().any(Diagnostic::is_error) {
                first = Some(text);
                break;
            }
            first = first.or(Some(text));
        }
        let new = HashMap::from([(path.to_path_buf(), first?)]);
        let program = self.program(path, &new, Depth::Broken)?;
        let id = program.map.files().find(|(_, f)| Path::new(&f.name) == path)?.0;
        Some((program, id))
    }

    pub fn completion(&self, path: &Path, at: usize) -> Option<Json> {
        let text = self.text(path).ok()?;
        let before = text.get(..at)?.trim_end_matches(|c: char| c.is_alphanumeric() || c == '_');
        let (p, _) = self.with_mark(path, at)?;
        let mut all: Vec<Json> = p.notes.choices.iter().map(|c| item(&p, c)).collect();
        if !before.ends_with(['.', ':', '"', '\'']) && !in_comment(&text, at) {
            let word = |w: &&str| map([("label", (*w).into()), ("kind", 14.into())]);
            all.extend(RESERVED.iter().chain(WORDS).map(|w| word(&w)));
        }
        Some(Json::List(all))
    }

    /// The function whose arguments surround the place.
    pub fn signature(&self, path: &Path, at: usize) -> Option<Json> {
        let text = self.text(path).ok()?;
        let tokens = lex(FileId(0), text.get(..at)?).tokens;
        // Going back, the first bracket that is still open belongs to the call.
        let (mut depth, mut commas, mut open) = (0, 0, None);
        for (i, t) in tokens.iter().enumerate().rev() {
            match t.tok {
                Tok::P(")" | "]" | "}") => depth += 1,
                Tok::P("(") if depth == 0 => {
                    open = Some(i);
                    break;
                }
                Tok::P("[" | "{") if depth == 0 => return None,
                Tok::P("(" | "[" | "{") => depth -= 1,
                Tok::P(",") if depth == 0 => commas += 1,
                Tok::P(";") if depth == 0 => return None,
                _ => {}
            }
        }
        let name = tokens.get(open?.checked_sub(1)?)?;
        if !matches!(name.tok, Tok::Ident { .. }) {
            return None;
        }
        let (p, id) = self.with_mark(path, at)?;
        let to = link(&p.notes, id, name.span.lo)?.1;
        if is_variable(&p, to) {
            return None;
        }
        let (header, docs) = declaration(p.map.file(to.file), to);
        let (label, params) = parameters(&header)?;
        let params: Vec<Json> = params.into_iter().map(|p| map([("label", p.into())])).collect();
        let mut one = vec![("label", label.into()), ("parameters", Json::List(params))];
        if !docs.is_empty() {
            one.push(("documentation", docs.into()));
        }
        let one = Json::Map(one.into_iter().map(|(k, v)| (k.to_string(), v)).collect());
        let list = Json::List(vec![one]);
        Some(map([
            ("signatures", list),
            ("activeSignature", 0.into()),
            ("activeParameter", commas.into()),
        ]))
    }

    /// The edits that give a declaration and all its uses another name. They are tried out first.
    pub fn rename(&self, path: &Path, at: u32, new: &str) -> Result<Json, String> {
        let fresh = lex(FileId(0), new);
        let good = matches!(&fresh.tokens[..], [Token { tok: Tok::Ident { name, .. }, .. }, end]
            if end.tok == Tok::Eof && !RESERVED.contains(&name.as_str()));
        if !good || !fresh.diags.is_empty() || !fresh.comments.is_empty() {
            return Err(format!("`{new}` is not a name"));
        }
        let p = self
            .program(path, &HashMap::new(), Depth::Whole)
            .ok_or("the program cannot be read")?;
        if p.diags.iter().any(Diagnostic::is_error) {
            return Err("fix the errors first; a name could be missed otherwise".into());
        }
        let nothing = "there is no name here";
        let file = p.map.files().find(|(_, f)| Path::new(&f.name) == path).ok_or(nothing)?.0;
        let to = target(&p, file, at).ok_or(nothing)?;
        if !is_real(p.map.file(to.file)) {
            return Err("this name belongs to the language".into());
        }
        let text = |s: Span| &p.map.file(s.file).text[s.lo as usize..s.hi as usize];
        let old = text(to).to_string();
        let mut spans: Vec<Span> =
            p.notes.links.iter().filter(|l| l.1 == to).map(|l| l.0).collect();
        spans.push(to);
        spans.sort_by_key(|s| (s.file.0, s.lo));
        spans.dedup();
        // `Self` and names given with `as` stay.
        spans.retain(|s| text(*s) == old);
        // In `Point { x }`, one name stands for a field and for a variable.
        let double = |s: Span| {
            p.notes.links.iter().any(|l| l.0 == s && l.1 != to)
                || s != to && p.notes.declared.contains(&s)
        };
        for both in [format!("{old}: {new}"), format!("{new}: {old}")] {
            let mut texts = HashMap::new();
            let mut changes: BTreeMap<PathBuf, Vec<Json>> = BTreeMap::new();
            for (id, f) in p.map.files().filter(|(_, f)| is_real(f)) {
                let mut out = f.text.clone();
                for s in spans.iter().rev().filter(|s| s.file == id) {
                    let with = if double(*s) { &both } else { new };
                    out.replace_range(s.lo as usize..s.hi as usize, with);
                    let edit = map([("range", range(f, *s)), ("newText", with.into())]);
                    changes.entry(PathBuf::from(&f.name)).or_default().push(edit);
                }
                texts.insert(PathBuf::from(&f.name), out);
            }
            let tried = self.program(path, &texts, Depth::Whole);
            // The same names have to lead to the same places as before.
            if tried.is_some_and(|t| {
                !t.diags.iter().any(Diagnostic::is_error)
                    && t.notes.links.len() == p.notes.links.len()
            }) {
                let changes = changes.into_iter().map(|(p, e)| (to_uri(&p), Json::List(e)));
                return Ok(map([("changes", Json::Map(changes.collect()))]));
            }
        }
        Err(format!("calling this `{new}` would change what the program means"))
    }

    pub fn highlights(&self, p: &Program, file: FileId, at: u32) -> Option<Json> {
        let to = target(p, file, at)?;
        let f = p.map.file(file);
        let mut all: Vec<Span> = p.notes.links.iter().filter(|l| l.1 == to).map(|l| l.0).collect();
        all.push(to);
        all.retain(|s| s.file == file);
        all.sort_by_key(|s| s.lo);
        all.dedup();
        Some(Json::List(all.into_iter().map(|s| map([("range", range(f, s))])).collect()))
    }

    /// Colours for a whole file.
    pub fn colours(&self, path: &Path) -> Option<Json> {
        let text = self.text(path).ok()?;
        let mut kinds = HashMap::new();
        if let Some(p) = &self.last
            && let Some((id, f)) = p.map.files().find(|(_, f)| Path::new(&f.name) == path)
        {
            // Notes about an older text only help up to the first change.
            let same = f.text.bytes().zip(text.bytes()).take_while(|(a, b)| a == b).count();
            let mine = p.notes.kinds.iter().filter(|(s, _)| s.file == id && s.hi as usize <= same);
            kinds.extend(mine.map(|(s, k)| ((s.lo, s.hi), *k)));
        }
        let lexed = lex(FileId(0), &text);
        let mut all: Vec<(u32, u32, usize)> =
            lexed.comments.iter().map(|c| (c.span.lo, c.span.hi, 3)).collect();
        paint(&lexed.tokens, &kinds, &mut all);
        all.sort();
        let file = SourceFile::new(String::new(), text);
        let mut out = Vec::new();
        let mut last = (0, 0);
        for (lo, hi, kind) in all {
            let mut lo = lo as usize;
            // A token has to stay on one line.
            for part in file.text[lo..hi as usize].split_inclusive('\n') {
                let shown = part.trim_end_matches(['\n', '\r']);
                let (line, start) = file.line(lo);
                let column = file.text[start..lo].encode_utf16().count();
                let length = shown.encode_utf16().count();
                lo += part.len();
                if length == 0 {
                    continue;
                }
                let step = if line == last.0 { column - last.1 } else { column };
                out.extend([line - last.0, step, length, kind, 0].map(Json::from));
                last = (line, column);
            }
        }
        Some(map([("data", Json::List(out))]))
    }
}

/// Words that only mean something in certain places.
const WORDS: &[&str] = &[
    "requires",
    "ensures",
    "modifies",
    "invariant",
    "decreases",
    "example",
    "edge",
    "needs",
    "fails",
    "service",
    "layer",
    "test",
    "linear",
    "derive",
    "module",
    "attribute",
    "imports",
    "exports",
    "controllers",
];

fn in_comment(text: &str, at: usize) -> bool {
    let c = lex(FileId(0), text).comments;
    c.iter().any(|c| (c.span.lo as usize) < at && at <= c.span.hi as usize)
}

fn item(p: &Program, c: &Choice) -> Json {
    // The numbers are those of the protocol.
    let kind = match c.kind {
        Kind::Variable => 6,
        Kind::Field => 5,
        Kind::Method => 2,
        Kind::Function => 3,
        Kind::Type => 22,
        Kind::Trait | Kind::Service => 8,
        Kind::Variant => 20,
        Kind::Constant => 21,
        Kind::Module => 9,
    };
    // Variables first, and what the language brings along last.
    let own = c.at.is_some_and(|a| is_real(p.map.file(FileId(a.0))));
    let rank = match c.kind {
        Kind::Variable | Kind::Field => 'a',
        _ if own => 'b',
        Kind::Method => 'c',
        _ => 'd',
    };
    let mut out = vec![
        ("label".to_string(), c.name.as_str().into()),
        ("kind".to_string(), Json::from(kind)),
        ("sortText".to_string(), format!("{rank}{}", c.name).into()),
    ];
    if !c.detail.is_empty() {
        out.push(("detail".to_string(), c.detail.as_str().into()));
    }
    if let Some((file, lo, hi)) = c.at
        && c.kind != Kind::Variable
    {
        let span = Span::new(FileId(file), lo as usize, hi as usize);
        let docs = comments(p.map.file(span.file), span);
        if !docs.is_empty() {
            let docs = map([("kind", "markdown".into()), ("value", docs.into())]);
            out.push(("documentation".to_string(), docs));
        }
    }
    Json::Map(out.into_iter().collect())
}

/// The header of a function on one line, and its parameters without `self`.
fn parameters(header: &str) -> Option<(String, Vec<String>)> {
    let line = header.lines().map(str::trim).take_while(|l| {
        !["requires", "ensures", "modifies", "decreases", "example"]
            .iter()
            .any(|w| l.starts_with(w))
    });
    let line = line.collect::<Vec<_>>().join(" ");
    let name = line.find("fn ").map_or(0, |i| i + 3);
    let bytes = line.as_bytes();
    // The list of parameters comes after the type parameters, which can hold brackets as well.
    let mut angle = 0;
    let open = (name..line.len()).find(|&i| {
        match bytes[i] {
            b'<' => angle += 1,
            b'>' if bytes[i - 1] != b'-' => angle -= 1,
            _ => {}
        }
        bytes[i] == b'(' && angle == 0
    })?;
    let (mut depth, mut from) = (0, open + 1);
    let mut out = Vec::new();
    for i in open..line.len() {
        match bytes[i] {
            b'(' | b'[' | b'{' | b'<' => depth += 1,
            b'>' if bytes[i - 1] == b'-' => {}
            b')' | b']' | b'}' | b'>' => depth -= 1,
            _ => {}
        }
        if depth == 0 || depth == 1 && bytes[i] == b',' {
            out.push(line[from..i].trim().to_string());
            from = i + 1;
        }
        if depth == 0 {
            break;
        }
    }
    out.retain(|p| !p.is_empty() && !["self", "mut self", "&self", "&mut self"].contains(&&p[..]));
    Some((line, out))
}

/// Whether a name that stands for nothing else is a word of the language here.
fn is_word(tokens: &[Token], i: usize) -> bool {
    let Tok::Ident { name, .. } = &tokens[i].tok else { return false };
    let next = tokens.get(i + 1).map(|t| &t.tok);
    let before = i.checked_sub(1).map(|i| &tokens[i].tok);
    let followed = |marks: &[&str]| matches!(next, Some(Tok::P(p)) if marks.contains(p));
    let word = |t: Option<&Tok>, any: &[&str]| {
        matches!(t, Some(Tok::Ident { name, raw: false }) if any.contains(&name.as_str()))
    };
    let free = |name: &str, raw: bool| raw || !RESERVED.contains(&name);
    // Something that has a value or is a type ends before it.
    let behind = match before {
        Some(Tok::Ident { name, raw }) => {
            free(name, *raw) || ["self", "Self", "true", "false"].contains(&name.as_str())
        }
        Some(Tok::P(p)) => [")", "]", ">", ">>", "?"].contains(p),
        Some(Tok::Label(_)) | None => false,
        Some(_) => true,
    };
    let named = matches!(next, Some(Tok::Ident { name, raw }) if free(name, *raw));
    match name.as_str() {
        "from" => behind && (named || word(next, &["self"]) || followed(&["{"])),
        "service" | "layer" => named && !word(next, &["is"]),
        "test" => matches!(next, Some(Tok::Str(_) | Tok::RawStr(_))),
        "linear" => word(next, &["struct"]),
        // The language here has no `module` and no `attribute`.
        n if WORDS.contains(&n) => {
            !followed(&["(", ":", "::", ".", ",", ")", "=", ";"])
                && !word(before, &["mod", "fn", "let", "mut"])
        }
        _ => false,
    }
}

fn paint(tokens: &[Token], kinds: &HashMap<(u32, u32), Kind>, out: &mut Vec<(u32, u32, usize)>) {
    for (i, t) in tokens.iter().enumerate() {
        let s = t.span;
        let colour = match &t.tok {
            Tok::Str(parts) => {
                // What stands in braces has colours of its own.
                let mut from = s.lo;
                for p in parts {
                    let StrTok::Expr { tokens, .. } = p else { continue };
                    let mut inner = Vec::new();
                    paint(tokens, kinds, &mut inner);
                    for part in inner {
                        if part.0 > from {
                            out.push((from, part.0, 1));
                        }
                        from = part.1.max(from);
                        out.push(part);
                    }
                }
                if s.hi > from {
                    out.push((from, s.hi, 1));
                }
                continue;
            }
            Tok::RawStr(_) | Tok::Char(_) => 1,
            Tok::Int { .. } | Tok::Float { .. } => 2,
            Tok::Ident { name, raw } => {
                let next = tokens.get(i + 1).map(|t| &t.tok);
                let after = i.checked_sub(1).map(|i| &tokens[i].tok);
                let calls = matches!(next, Some(Tok::P("(")));
                let part = matches!(after, Some(Tok::P("." | "::")));
                match kinds.get(&(s.lo, s.hi)) {
                    _ if !raw && RESERVED.contains(&name.as_str()) => 0,
                    Some(Kind::Variable) => 7,
                    Some(Kind::Field) => 8,
                    Some(Kind::Method) => 11,
                    Some(Kind::Function) => 4,
                    Some(Kind::Type) => 5,
                    Some(Kind::Trait | Kind::Service) => 6,
                    Some(Kind::Variant | Kind::Constant) => 9,
                    Some(Kind::Module) => 10,
                    None if !raw && !part && is_word(tokens, i) => 0,
                    None if part && calls => 11,
                    None if calls => 4,
                    None if name.starts_with(char::is_uppercase) => 5,
                    None if ahom_check::is_builtin_type(name) => 5,
                    None if part => 8,
                    None => 7,
                }
            }
            _ => continue,
        };
        out.push((s.lo, s.hi, colour));
    }
}

/// Where the name at a place is declared. The place can be the declaration itself.
pub fn target(p: &Program, file: FileId, at: u32) -> Option<Span> {
    match link(&p.notes, file, at) {
        Some(l) => Some(l.1),
        None => Some(narrowest(p.notes.declared.iter().map(|d| (*d, &())), file, at)?.0),
    }
}

/// The name at a place.
pub fn name_at(p: &Program, file: FileId, at: u32) -> Option<Span> {
    link(&p.notes, file, at).map(|l| l.0).or_else(|| target(p, file, at))
}
