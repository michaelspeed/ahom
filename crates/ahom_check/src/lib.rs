//! Resolves names and checks types.

mod body;
mod borrow;
mod builtins;
mod capture;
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
pub mod tir;
mod traits;
pub mod ty;

pub use notes::Notes;

use ahom_syntax::ast::File;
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

fn start(map: &mut SourceMap, root: &File, notes: bool) -> Checked {
    let text = include_str!("prelude.ah");
    let id = map.add("<prelude>".into(), text.into());
    let prelude = ahom_syntax::parser::parse(id, text);
    assert!(prelude.diags.is_empty(), "the prelude parses");
    let arena = derive::Arena::default();
    let mut checker = defs::Checker::new(map, &arena);
    checker.notes = notes.then(Default::default);
    checker.run(&prelude.file, root)
}
