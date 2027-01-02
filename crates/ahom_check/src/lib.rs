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
pub mod public;

use ahom_syntax::ast::{File, Item, ItemKind};
use ahom_syntax::{Diagnostic, SourceMap};

/// The program is present only if there are no errors.
pub struct Checked {
    pub program: Option<tir::Program>,
    pub diags: Vec<Diagnostic>,
    /// Empty unless `inspect` was called.
    pub notes: Notes,
    /// Empty unless `offers` was called.
    pub public: Vec<public::Entry>,
}

/// Adds the prelude's source to `map`, so that messages can point into it.
pub fn check(map: &mut SourceMap, root: &File) -> Checked {
    start(map, root, false)
}

/// The same, along with what `ahom_verify` has to prove: every function that has a contract.
pub fn check_to_prove(map: &mut SourceMap, root: &File) -> Checked {
    run(map, root, Run { prove: Prove::Contracts, ..Run::default() })
}

/// The same, but with every function, which then must not panic.
pub fn check_to_prove_all(map: &mut SourceMap, root: &File) -> Checked {
    run(map, root, Run { prove: Prove::All, ..Run::default() })
}

/// Which functions to prove, besides those with an attribute that asks for it.
#[derive(Clone, Copy, PartialEq, Default)]
enum Prove {
    #[default]
    Marked,
    Contracts,
    All,
}

/// The same, along with what an editor wants to know.
pub fn inspect(map: &mut SourceMap, root: &File) -> Checked {
    start(map, root, true)
}

/// The same, along with what the program's package offers to others, or with `std` what the
/// standard library does.
pub fn offers(map: &mut SourceMap, root: &File, std: bool) -> Checked {
    run(map, root, Run { public: Some(std), whole: std, ..Run::default() })
}

/// What this compiler knows of `std::any`. The rest uses what only the one in Ahom can read, but
/// `std::error` needs the name of the trait.
pub const ANY: &str = "pub trait Any: Owned {}\nimpl<T: Owned> Any for T {}\n";

/// The modules of `std`. The prelude names them.
pub(crate) const STD: &[(&str, &str)] = &[
    ("app", include_str!("../../../library/std/app.ah")),
    ("collections", include_str!("../../../library/std/collections.ah")),
    ("crypto", include_str!("../../../library/std/crypto.ah")),
    ("db", include_str!("../../../library/std/db.ah")),
    ("env", include_str!("../../../library/std/env.ah")),
    ("error", include_str!("../../../library/std/error.ah")),
    ("any", ANY),
    ("form", include_str!("../../../library/std/form.ah")),
    ("format", include_str!("../../../library/std/format.ah")),
    ("fs", include_str!("../../../library/std/fs.ah")),
    ("gzip", include_str!("../../../library/std/gzip.ah")),
    ("http", include_str!("../../../library/std/http.ah")),
    ("io", include_str!("../../../library/std/io.ah")),
    ("json", include_str!("../../../library/std/json.ah")),
    ("jwt", include_str!("../../../library/std/jwt.ah")),
    ("iter", include_str!("../../../library/std/iter.ah")),
    ("list", include_str!("../../../library/std/list.ah")),
    ("log", include_str!("../../../library/std/log.ah")),
    ("math", include_str!("../../../library/std/math.ah")),
    ("net", include_str!("../../../library/std/net.ah")),
    ("number", include_str!("../../../library/std/number.ah")),
    ("os", include_str!("../../../library/std/os.ah")),
    ("path", include_str!("../../../library/std/path.ah")),
    ("process", include_str!("../../../library/std/process.ah")),
    ("random", include_str!("../../../library/std/random.ah")),
    ("sync", include_str!("../../../library/std/sync.ah")),
    ("tar", include_str!("../../../library/std/tar.ah")),
    ("text", include_str!("../../../library/std/text.ah")),
    ("time", include_str!("../../../library/std/time.ah")),
    ("tls", include_str!("../../../library/std/tls.ah")),
    ("ui", include_str!("../../../library/std/ui.ah")),
    ("unicode", include_str!("../../../library/std/unicode.ah")),
    ("url", include_str!("../../../library/std/url.ah")),
    ("websocket", include_str!("../../../library/std/websocket.ah")),
];

/// The modules that every program needs.
const ALWAYS: [&str; 10] =
    ["collections", "format", "io", "iter", "list", "math", "number", "sync", "text", "unicode"];

/// The modules of `std` that a program can reach. To get at any other one, it would have to have
/// its name somewhere.
fn reached(map: &SourceMap) -> Vec<&'static str> {
    let names = |text: &str, m: &str| {
        // This word is part of many names.
        if m == "any" {
            return text.contains("any::");
        }
        let part = |c: char| c.is_alphanumeric() || c == '_';
        text.match_indices(m)
            .any(|(i, _)| !text[..i].ends_with(part) && !text[i + m.len()..].starts_with(part))
    };
    let texts: Vec<&str> = map.files().map(|f| f.1.text.as_str()).collect();
    let used = |m: &str| ALWAYS.contains(&m) || texts.iter().any(|t| names(t, m));
    let mut out: Vec<&str> = STD.iter().map(|s| s.0).filter(|m| used(m)).collect();
    let mut at = 0;
    while at < out.len() {
        let text = STD.iter().find(|s| s.0 == out[at]).expect("it is from there").1;
        for (m, _) in STD {
            if !out.contains(m) && text.contains(&format!("super::{m}")) {
                out.push(m);
            }
        }
        at += 1;
    }
    out
}

fn standard(map: &mut SourceMap, items: &mut Vec<Item>, wanted: Option<&[&str]>) {
    items.retain(|i| match &i.kind {
        ItemKind::Mod(m) if m.items.is_none() => {
            wanted.is_none_or(|w| w.contains(&m.name.name.as_str()))
        }
        _ => true,
    });
    for item in items {
        let ItemKind::Mod(m) = &mut item.kind else { continue };
        if let Some(items) = &mut m.items {
            standard(map, items, wanted);
            continue;
        }
        let (name, text) = STD.iter().find(|s| s.0 == m.name.name).expect("`std` has the module");
        let parsed =
            ahom_syntax::parser::parse(map.add(format!("<std::{name}>"), (*text).into()), text);
        let wrong: Vec<String> = parsed.diags.iter().map(|d| d.render(map)).collect();
        assert!(wrong.is_empty(), "`std::{name}` parses: {}", wrong.concat());
        m.items = Some(parsed.file.items);
    }
}

/// Looks at all of `std`, for the tests of the compiler.
pub fn check_std(map: &mut SourceMap) -> Vec<Diagnostic> {
    let root = ahom_syntax::parser::parse(map.add("main.ah".into(), "".into()), "fn main() {}");
    run(map, &root.file, Run { whole: true, ..Run::default() }).diags
}

fn start(map: &mut SourceMap, root: &File, notes: bool) -> Checked {
    run(map, root, Run { notes, ..Run::default() })
}

#[derive(Default)]
struct Run {
    notes: bool,
    whole: bool,
    prove: Prove,
    public: Option<bool>,
}

fn run(map: &mut SourceMap, root: &File, how: Run) -> Checked {
    let Run { notes, whole, prove, public } = how;
    let wanted = if notes || whole { None } else { Some(reached(map)) };
    let text = include_str!("../../../library/prelude.ah");
    let id = map.add("<prelude>".into(), text.into());
    let mut prelude = ahom_syntax::parser::parse(id, text);
    assert!(prelude.diags.is_empty(), "the prelude parses");
    standard(map, &mut prelude.file.items, wanted.as_deref());
    let arena = derive::Arena::default();
    let mut checker = defs::Checker::new(map, &arena);
    checker.notes = notes.then(Default::default);
    checker.whole = whole;
    checker.prove = prove;
    checker.offer = public;
    let mut out = checker.run(&prelude.file, root);
    // This one is only of use if there is nothing better to say.
    let better = |d: &Diagnostic| d.is_error() && d.message != flow::NO_VALUE;
    if out.diags.iter().any(better) {
        out.diags.retain(|d| d.message != flow::NO_VALUE);
    }
    out
}
