//! Changes that the server offers for errors, and types that it shows next to names.

use crate::json::{Json, map};
use crate::{Program, Server, one_file, position, range, to_uri};
use ahom_syntax::ast::ItemKind;
use ahom_syntax::lexer::{Tok, lex};
use ahom_syntax::source::SourceFile;
use ahom_syntax::{FileId, Span};
use std::io::Write;
use std::path::Path;

impl<W: Write> Server<W> {
    /// What could be done about the errors in a part of a file.
    pub fn fixes(&self, path: &Path, params: &Json) -> Option<Json> {
        let p = self.last.as_ref()?;
        let (id, file) = file_of(p, path)?;
        // An edit of an older text would end up in the wrong place.
        if self.text(path).ok()? != file.text {
            return None;
        }
        let line = |end: &str| params.get(&format!("range.{end}.line")).num();
        let (first, last) = (line("start")?, line("end")?);
        let mut out = Vec::new();
        for d in p.diags.iter().filter(|d| d.span.file == id) {
            let at = file.line(d.span.lo as usize).0;
            if at < first || at > last {
                continue;
            }
            for (_, help) in &d.notes {
                let quoted: Vec<&str> = help.split('`').skip(1).step_by(2).collect();
                let edits: Vec<(String, Json)> = if help.starts_with("write `use ") {
                    let one = |u: &&str| (format!("Add `{u}`"), import(file, u));
                    quoted.iter().map(one).collect()
                } else if help.starts_with("did you mean `") {
                    let new = quoted[0];
                    let edit = map([("range", range(file, d.span)), ("newText", new.into())]);
                    vec![(format!("Change it to `{new}`"), edit)]
                } else {
                    continue;
                };
                for (title, edit) in edits {
                    let changes = map([(&*to_uri(path), Json::List(vec![edit]))]);
                    out.push(map([
                        ("title", title.into()),
                        ("kind", "quickfix".into()),
                        ("diagnostics", Json::List(vec![crate::diagnostic(d, &p.map)])),
                        ("edit", map([("changes", changes)])),
                    ]));
                }
            }
        }
        Some(Json::List(out))
    }

    /// The types of variables that are declared without one.
    pub fn hints(&self, path: &Path) -> Option<Json> {
        let p = self.last.as_ref()?;
        let (id, file) = file_of(p, path)?;
        if self.text(path).ok()? != file.text {
            return None;
        }
        let tokens = lex(id, &file.text).tokens;
        let word = |i: usize, w: &str| matches!(tokens.get(i).map(|t| &t.tok), Some(Tok::Ident { name, raw: false }) if name == w);
        let mut out = Vec::new();
        for i in 0..tokens.len() {
            let ends = match () {
                _ if word(i, "let") => "=",
                _ if word(i, "for") => "in",
                _ => continue,
            };
            let start = i + 1;
            let at = start + usize::from(word(start, "mut"));
            let Some(name) = tokens.get(at).filter(|t| matches!(t.tok, Tok::Ident { .. })) else {
                continue;
            };
            let next = tokens.get(at + 1).map(|t| &t.tok);
            if !matches!(next, Some(Tok::P(s)) if *s == ends) && !word(at + 1, ends) {
                continue;
            }
            let same = |s: Span| {
                s.file == id
                    && s.hi == name.span.hi
                    && s.lo >= tokens[start].span.lo
                    && s.lo <= name.span.lo
            };
            let Some((_, ty)) = p.notes.types.iter().find(|t| same(t.0)) else { continue };
            let mut label = format!(": {ty}");
            if label.chars().count() > 40 {
                label = label.chars().take(39).collect::<String>() + "…";
            }
            out.push(map([
                ("position", position(file, name.span.hi as usize)),
                ("label", label.into()),
                ("kind", 1.into()),
            ]));
        }
        Some(Json::List(out))
    }
}

fn file_of<'p>(p: &'p Program, path: &Path) -> Option<(FileId, &'p SourceFile)> {
    p.map.files().find(|(_, f)| Path::new(&f.name) == path)
}

/// Puts a `use` in front of the others, or in front of the first item with its comments.
fn import(f: &SourceFile, line: &str) -> Json {
    let parsed = ahom_syntax::parser::parse(FileId(0), &f.text);
    let items = &parsed.file.items;
    let first = items.iter().find(|i| matches!(i.kind, ItemKind::Use(_)));
    let mut at = first.or(items.first()).map_or(f.text.len(), |i| i.span.lo as usize);
    at = f.line(at).1;
    let mut text = format!("{line}\n");
    if first.is_none() {
        for above in f.text[..at].lines().rev().take_while(|l| l.trim_start().starts_with("///")) {
            at -= above.len() + 1;
        }
        text.push('\n');
    }
    let f = one_file(&f.text);
    map([("range", range(&f, Span::new(FileId(0), at, at))), ("newText", text.into())])
}
