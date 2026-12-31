//! Resolves names and checks types.

mod body;
mod borrow;
mod builtins;
mod capture;
mod choices;
mod consteval;
mod contract;
mod defs;
mod derive;
mod exhaust;
mod fail;
mod finish;
mod flow;
mod linear;
mod mono;
mod moves;
mod notes;
mod pattern;
mod region;
mod service;
mod tasks;
pub mod tir;
mod traits;
pub mod ty;

pub use choices::{Choice, Kind, MARK, is_builtin_type};
pub use notes::Notes;

use ahom_syntax::ast::{File, Item, ItemKind};
use ahom_syntax::{Diagnostic, SourceMap};

/// The program is present only if there are no errors.
pub struct Checked {
    pub program: Option<tir::Program>,
    pub diags: Vec<Diagnostic>,
    /// Empty unless `inspect` was called.
    pub notes: Notes,
}

/// Adds the prelude's source to `map`, so that messages can point into it.
pub fn check(map: &mut SourceMap, root: &File) -> Checked {
    start(map, root, false)
}

/// The same, along with what an editor wants to know.
pub fn inspect(map: &mut SourceMap, root: &File) -> Checked {
    start(map, root, true)
}

/// The modules of `std`. The prelude names them.
const STD: &[(&str, &str)] = &[
    ("io", include_str!("std/io.ah")),
    ("sync", include_str!("std/sync.ah")),
    ("time", include_str!("std/time.ah")),
];

fn standard(map: &mut SourceMap, items: &mut [Item]) {
    for item in items {
        let ItemKind::Mod(m) = &mut item.kind else { continue };
        if let Some(items) = &mut m.items {
            standard(map, items);
            continue;
        }
        let (name, text) = STD.iter().find(|s| s.0 == m.name.name).expect("`std` has the module");
        let parsed =
            ahom_syntax::parser::parse(map.add(format!("<std::{name}>"), (*text).into()), text);
        assert!(parsed.diags.is_empty(), "`std::{name}` parses");
        m.items = Some(parsed.file.items);
    }
}

fn start(map: &mut SourceMap, root: &File, notes: bool) -> Checked {
    let text = include_str!("prelude.ah");
    let id = map.add("<prelude>".into(), text.into());
    let mut prelude = ahom_syntax::parser::parse(id, text);
    assert!(prelude.diags.is_empty(), "the prelude parses");
    standard(map, &mut prelude.file.items);
    let arena = derive::Arena::default();
    let mut checker = defs::Checker::new(map, &arena);
    checker.notes = notes.then(Default::default);
    checker.run(&prelude.file, root)
}
