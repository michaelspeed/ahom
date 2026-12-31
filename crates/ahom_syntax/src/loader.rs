//! Reads a program's root file and every file that its `mod name;` items name.

use crate::ast::{File, Item, ItemKind, Package};
use crate::diag::Diagnostic;
use crate::package::{self, MANIFEST, Manifest, Store};
use crate::parser::parse;
use crate::source::{SourceMap, Span};
use std::path::{Path, PathBuf};

/// How to read a file. An editor holds newer text than the disk.
pub type Reader<'r> = &'r dyn Fn(&Path) -> std::io::Result<String>;

pub struct Loaded {
    pub map: SourceMap,
    pub root: File,
    pub diags: Vec<Diagnostic>,
}

/// Reads a program from the disk, and fetches the packages that it needs.
pub fn load(path: &Path) -> std::io::Result<Loaded> {
    load_all(path, &|p| std::fs::read_to_string(p), true)
}

pub fn load_with(path: &Path, read: Reader) -> std::io::Result<Loaded> {
    load_all(path, read, false)
}

fn load_all(path: &Path, read: Reader, fetch: bool) -> std::io::Result<Loaded> {
    let text = read(path)?;
    let mut map = SourceMap::default();
    let id = map.add(path.display().to_string(), text.clone());
    let parsed = parse(id, &text);
    let mut loaded = Loaded { map, root: parsed.file, diags: parsed.diags };
    let dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
    let mut items = std::mem::take(&mut loaded.root.items);
    loaded.modules(&mut items, &dir, read);
    if is_library(path) {
        // A library has nothing to run, and everything that is checked needs a `main`.
        loaded.main(&mut items);
    }
    loaded.root.items = items;
    if let Some(home) = package::home(path) {
        loaded.packages(&home, path, read, fetch);
    }
    Ok(loaded)
}

/// Whether a root file belongs to a library.
pub fn is_library(path: &Path) -> bool {
    path.file_name().is_some_and(|n| n == "lib.ah")
}

impl Loaded {
    fn main(&mut self, items: &mut Vec<Item>) {
        let has = |i: &Item| matches!(&i.kind, ItemKind::Fn(f) if f.name.name == "main");
        if !items.iter().any(has) {
            let text = "fn main() {}";
            let id = self.map.add("<library>".into(), text.into());
            items.extend(parse(id, text).file.items);
        }
    }

    /// Reads all packages that the one in the folder `home` uses, also through others.
    fn packages(&mut self, home: &Path, path: &Path, read: Reader, fetch: bool) {
        let Some(root) = self.manifest(home, None, read) else { return };
        let mut store = Store::new(home, fetch);
        // The folder of each package, and what it may do. The first one is the program itself.
        let mut folders = vec![home.join(".").canonicalize().unwrap_or(home.to_path_buf())];
        let mut manifests: Vec<Option<Manifest>> = vec![Some(root)];
        let mut rights = vec![[true; 2]];
        let mut uses: Vec<Vec<(String, usize)>> = vec![Vec::new()];
        let mut at = 0;
        while at < manifests.len() {
            let all = manifests[at].as_ref().map_or(Vec::new(), |m| m.dependencies.clone());
            for d in all {
                if uses[at].iter().any(|u| u.0 == d.name) {
                    let message = format!("`{}` is there twice", d.name);
                    self.diags.push(Diagnostic::error("E0011", d.span, message));
                    continue;
                }
                let folder = match store.folder(&d) {
                    Ok(f) => f,
                    Err(message) => {
                        self.diags.push(Diagnostic::error("E0012", d.span, message));
                        continue;
                    }
                };
                let to = folders.iter().position(|f| *f == folder).unwrap_or_else(|| {
                    manifests.push(self.manifest(&folder, Some(d.span), read));
                    folders.push(folder);
                    rights.push([false; 2]);
                    uses.push(Vec::new());
                    folders.len() - 1
                });
                uses[at].push((d.name.clone(), to));
            }
            at += 1;
        }
        if let Err(e) = store.finish() {
            eprintln!("warning: cannot write {}: {e}", home.join(package::LOCK).display());
        }
        // A package can only pass on what it may do itself.
        let mut changed = true;
        while changed {
            changed = false;
            for (from, m) in manifests.iter().enumerate() {
                for d in m.iter().flat_map(|m| &m.dependencies) {
                    let Some((_, to)) = uses[from].iter().find(|u| u.0 == d.name) else { continue };
                    for (i, right) in package::RIGHTS.iter().enumerate() {
                        if rights[from][i] && d.allow.iter().any(|a| a == right) && !rights[*to][i]
                        {
                            rights[*to][i] = true;
                            changed = true;
                        }
                    }
                }
            }
        }
        // A program next to a library of the same package uses it by its name.
        let own = home.join("src/lib.ah");
        let same = |p: &Path| p.canonicalize().ok();
        let is_own = same(path) == same(&own);
        let name = manifests[0].as_ref().map_or(String::new(), |m| m.name.clone());
        let beside = own.is_file() && !is_own;
        for (i, folder) in folders.iter().enumerate() {
            let itself = i == 0;
            let name = manifests[i].as_ref().map_or(String::new(), |m| m.name.clone());
            let lib = if itself { own.clone() } else { folder.join("src/lib.ah") };
            let mut items = Vec::new();
            if !itself || beside {
                items = self.library(&lib, read);
            }
            self.root.packages.push(Package {
                name,
                items,
                uses: uses[i].clone(),
                may_unsafe: rights[i][0],
                may_system: rights[i][1],
            });
        }
        self.root.uses = uses.swap_remove(0);
        if beside {
            self.root.uses.push((name, 0));
        }
    }

    fn manifest(&mut self, dir: &Path, from: Option<Span>, read: Reader) -> Option<Manifest> {
        let path = dir.join(MANIFEST);
        match read(&path) {
            Ok(text) => package::read(&path, text, &mut self.map, &mut self.diags),
            Err(e) => {
                let message = format!("cannot read {}: {e}", path.display());
                self.diags.push(Diagnostic::error("E0012", from.unwrap_or_default(), message));
                None
            }
        }
    }

    fn library(&mut self, path: &Path, read: Reader) -> Vec<Item> {
        let Ok(text) = read(path) else {
            let message =
                format!("this package is not a library, because it has no {}", path.display());
            self.diags.push(Diagnostic::error("E0012", self.root.span, message));
            return Vec::new();
        };
        let id = self.map.add(path.display().to_string(), text.clone());
        let mut parsed = parse(id, &text);
        self.diags.append(&mut parsed.diags);
        self.modules(&mut parsed.file.items, path.parent().unwrap_or(Path::new("")), read);
        parsed.file.items
    }

    /// `dir` is where the files of these items' modules live.
    fn modules(&mut self, items: &mut [Item], dir: &Path, read: Reader) {
        for item in items {
            let ItemKind::Mod(m) = &mut item.kind else { continue };
            let inner = dir.join(&m.name.name);
            if let Some(items) = &mut m.items {
                self.modules(items, &inner, read);
                continue;
            }
            let mut items = self.file(dir, &m.name.name, m.name.span, read);
            self.modules(&mut items, &inner, read);
            m.items = Some(items);
        }
    }

    fn file(&mut self, dir: &Path, name: &str, span: Span, read: Reader) -> Vec<Item> {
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
        match read(path) {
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
