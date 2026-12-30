//! Reads a program's root file and every file that its `mod name;` items name.

use crate::ast::{File, Item, ItemKind};
use crate::diag::Diagnostic;
use crate::parser::parse;
use crate::source::{SourceMap, Span};
use std::path::{Path, PathBuf};

pub struct Loaded {
    pub map: SourceMap,
    pub root: File,
    pub diags: Vec<Diagnostic>,
}

pub fn load(path: &Path) -> std::io::Result<Loaded> {
    let text = std::fs::read_to_string(path)?;
    let mut map = SourceMap::default();
    let id = map.add(path.display().to_string(), text.clone());
    let parsed = parse(id, &text);
    let mut loaded = Loaded { map, root: parsed.file, diags: parsed.diags };
    let dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
    let mut items = std::mem::take(&mut loaded.root.items);
    loaded.modules(&mut items, &dir);
    loaded.root.items = items;
    Ok(loaded)
}

impl Loaded {
    /// `dir` is where the files of these items' modules live.
    fn modules(&mut self, items: &mut [Item], dir: &Path) {
        for item in items {
            let ItemKind::Mod(m) = &mut item.kind else { continue };
            let inner = dir.join(&m.name.name);
            if let Some(items) = &mut m.items {
                self.modules(items, &inner);
                continue;
            }
            let mut items = self.file(dir, &m.name.name, m.name.span);
            self.modules(&mut items, &inner);
            m.items = Some(items);
        }
    }

    fn file(&mut self, dir: &Path, name: &str, span: Span) -> Vec<Item> {
        let flat = dir.join(format!("{name}.ah"));
        let nested = dir.join(name).join("mod.ah");
        let found: Vec<&PathBuf> = [&flat, &nested].into_iter().filter(|p| p.is_file()).collect();
        let path = match found[..] {
            [one] => one,
            [] => {
                let help = format!("create {} or {}", flat.display(), nested.display());
                let message = format!("no file for module `{name}`");
                self.diags.push(Diagnostic::error("E0010", span, message).help(help));
                return Vec::new();
            }
            _ => {
                let message = format!("module `{name}` has two files");
                let help = format!("keep only one of {} and {}", flat.display(), nested.display());
                self.diags.push(Diagnostic::error("E0010", span, message).help(help));
                return Vec::new();
            }
        };
        match std::fs::read_to_string(path) {
            Ok(text) => {
                let id = self.map.add(path.display().to_string(), text.clone());
                let mut parsed = parse(id, &text);
                self.diags.append(&mut parsed.diags);
                parsed.file.items
            }
            Err(e) => {
                let message = format!("cannot read {}: {e}", path.display());
                self.diags.push(Diagnostic::error("E0010", span, message));
                Vec::new()
            }
        }
    }
}
