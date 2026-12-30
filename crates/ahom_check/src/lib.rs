//! Resolves names and checks types.

mod body;
mod borrow;
mod builtins;
mod capture;
mod consteval;
mod contract;
mod defs;
mod exhaust;
mod finish;
mod flow;
mod linear;
mod mono;
mod moves;
mod pattern;
mod region;
pub mod tir;
mod traits;
pub mod ty;

use ahom_syntax::ast::File;
use ahom_syntax::{Diagnostic, SourceMap};

/// The program is present only if there are no errors.
pub struct Checked {
    pub program: Option<tir::Program>,
    pub diags: Vec<Diagnostic>,
}

/// Adds the prelude's source to `map`, so that messages can point into it.
pub fn check(map: &mut SourceMap, root: &File) -> Checked {
    let text = include_str!("prelude.ah");
    let id = map.add("<prelude>".into(), text.into());
    let prelude = ahom_syntax::parser::parse(id, text);
    assert!(prelude.diags.is_empty(), "the prelude parses");
    defs::Checker::new(map).run(&prelude.file, root)
}
