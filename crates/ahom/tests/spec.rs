//! Runs `tests/spec/`, where each file holds small programs for one rule of the specification.
//!
//! `//# name: kind` starts a program, and `//= text` lines give the output that it must print.
//! The kinds are `run`, `status N`, `panic TEXT`, `error CODE TEXT` and `warn CODE`, where the text
//! must appear in the message. `passes` and `fails TEXT` run the examples and tests instead.

use ahom_syntax::{Diagnostic, SourceMap, parser};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

const STACK: usize = 256 << 20;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

struct Case {
    name: String,
    kind: String,
    source: String,
    output: String,
}

fn cases(file: &str, text: &str) -> Vec<Case> {
    let mut out: Vec<Case> = Vec::new();
    for line in text.lines() {
        if let Some(head) = line.strip_prefix("//# ") {
            let (name, kind) = head.split_once(": ").expect("a case has a name and a kind");
            let (name, kind) = (format!("{file}/{name}"), kind.to_string());
            out.push(Case { name, kind, source: String::new(), output: String::new() });
            continue;
        }
        let case = out.last_mut().expect("the file starts with a case");
        if let Some(expected) = line.strip_prefix("//=") {
            case.output += expected.strip_prefix(' ').unwrap_or(expected);
            case.output.push('\n');
        } else {
            case.source += line;
            case.source.push('\n');
        }
    }
    out
}

fn expect(ok: bool, what: String) -> Result<(), String> {
    if ok { Ok(()) } else { Err(what) }
}

fn judge(case: &Case) -> Result<(), String> {
    let mut map = SourceMap::default();
    let id = map.add("case.ah".into(), case.source.clone());
    let parsed = parser::parse(id, &case.source);
    let mut diags = parsed.diags;
    let mut program = None;
    if !diags.iter().any(Diagnostic::is_error) {
        match ahom_fmt::format(id, &case.source) {
            Ok(once) => match ahom_fmt::format(id, &once) {
                Ok(twice) => expect(once == twice, format!("not stable:\n{once}\n{twice}"))?,
                Err(_) => return Err(format!("formatted text does not format:\n{once}")),
            },
            Err(_) => return Err("the formatter changed the program".into()),
        }
        let checked = ahom_check::check(&mut map, &parsed.file);
        diags = checked.diags;
        program = checked.program;
    }
    let shown: String = diags.iter().map(|d| d.render(&map)).collect();
    let (kind, rest) = case.kind.split_once(' ').unwrap_or((&case.kind, ""));
    if kind == "error" {
        let (code, text) = rest.split_once(' ').unwrap_or((rest, ""));
        let errors: Vec<_> = diags.iter().filter(|d| d.is_error()).collect();
        let hit = errors.iter().any(|d| d.code == code && d.message.contains(text));
        expect(hit, format!("expected {rest}, got:\n{shown}"))?;
        // One mistake gives one message.
        return expect(errors.len() == 1, format!("more than one error:\n{shown}"));
    }
    let Some(program) = program else { return Err(format!("does not check:\n{shown}")) };
    if kind == "warn" {
        let hit = diags.len() == 1 && diags[0].code == rest;
        return expect(hit, format!("expected one {rest}, got:\n{shown}"));
    }
    expect(diags.is_empty(), format!("unexpected messages:\n{shown}"))?;
    let mut out = Vec::new();
    if kind == "passes" || kind == "fails" {
        let mut failed = None;
        for x in &program.examples {
            let trial = if x.params.is_empty() {
                ahom_interp::run_example(&program, x, &mut out, STACK).err().map(|p| p.message)
            } else {
                failure(ahom_interp::try_test(&program, x, STACK))
            };
            failed = failed.or(trial);
        }
        for s in &program.subjects {
            failed = failed.or(failure(ahom_interp::try_function(&program, s, STACK)));
        }
        return match (kind, failed) {
            ("passes", None) => expect(
                !program.examples.is_empty() || !program.subjects.is_empty(),
                "nothing to test".into(),
            ),
            ("fails", Some(m)) if m.contains(rest) => Ok(()),
            (_, failed) => Err(format!("ended with {failed:?}")),
        };
    }
    let result = ahom_interp::run(&program, &mut out, STACK);
    let out = String::from_utf8(out).unwrap();
    // Trailing spaces are easy to lose in the expected text.
    let trim = |s: &str| s.lines().map(str::trim_end).collect::<Vec<_>>().join("\n");
    match (kind, result) {
        ("run", Ok(0)) => {}
        ("status", Ok(n)) if n.to_string() == rest => {}
        ("panic", Err(p)) if p.message.contains(rest) => {}
        (_, Ok(n)) => return Err(format!("ended with status {n}; printed:\n{out}")),
        (_, Err(p)) => {
            let at = map.position(p.span.file, p.span.lo);
            return Err(format!(
                "panic at {}:{}: {}; printed:\n{out}",
                at.file, at.line, p.message
            ));
        }
    }
    let same = trim(&out) == trim(&case.output);
    expect(same, format!("expected:\n{}\nprinted:\n{out}", case.output))
}

/// The input that failed and the message, or a note that nothing could run.
fn failure(trial: Option<ahom_interp::Trial>) -> Option<String> {
    let Some(t) = trial else { return Some("skipped".into()) };
    match t.failure {
        Some((args, p)) => Some(format!("{args}: {}", p.message)),
        None => (t.ran == 0).then(|| "nothing ran".into()),
    }
}

fn all_cases() -> Vec<Case> {
    let mut files: Vec<PathBuf> =
        std::fs::read_dir(root().join("tests/spec")).unwrap().map(|e| e.unwrap().path()).collect();
    files.sort();
    files
        .iter()
        .flat_map(|p| {
            let name = p.file_stem().unwrap().to_string_lossy().into_owned();
            cases(&name, &std::fs::read_to_string(p).unwrap())
        })
        .collect()
}

#[test]
fn programs_behave_as_specified() {
    let run = || {
        let all = all_cases();
        assert!(all.len() > 100, "the cases are found");
        let failed: Vec<String> = all
            .iter()
            .filter_map(|c| judge(c).err().map(|e| format!("--- {}\n{e}", c.name)))
            .collect();
        assert!(
            failed.is_empty(),
            "{} of {} failed\n{}",
            failed.len(),
            all.len(),
            failed.join("\n")
        );
    };
    let thread = std::thread::Builder::new().stack_size(STACK + (16 << 20)).spawn(run).unwrap();
    if let Err(e) = thread.join() {
        std::panic::resume_unwind(e);
    }
}

#[test]
fn every_rule_has_a_test() {
    let rules = std::fs::read_to_string(root().join("docs/spec/rules.md")).unwrap();
    let mut now = BTreeSet::new();
    let mut later = BTreeSet::new();
    for line in rules.lines().filter_map(|l| l.strip_prefix("- `")) {
        let (id, rest) = line.split_once('`').unwrap();
        let fresh = if rest.starts_with(" (now): ") {
            now.insert(id.to_string())
        } else {
            assert!(rest.starts_with(" (step "), "`{id}` has a status");
            later.insert(id.to_string())
        };
        assert!(fresh, "`{id}` is listed once");
    }
    let tested: BTreeSet<String> = all_cases()
        .iter()
        .map(|c| c.name.split('/').next().unwrap().to_string())
        .chain(["mod.file".to_string()])
        .filter(|n| n != "later")
        .collect();
    assert_eq!(now, tested);
}

fn ahom(args: &[&str]) -> (i32, String, String) {
    let out =
        Command::new(env!("CARGO_BIN_EXE_ahom")).args(args).current_dir(root()).output().unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
}

#[test]
fn modules_come_from_files() {
    let (status, out, err) = ahom(&["run", "tests/modules/ok"]);
    assert_eq!((status, out.as_str(), err.as_str()), (0, "9 12 8\n", ""));
    for (dir, text) in [("missing", "no file for module `gone`"), ("both", "`a` has two files")] {
        let (status, _, err) = ahom(&["check", &format!("tests/modules/{dir}")]);
        assert_eq!(status, 1);
        assert!(err.contains("E0010") && err.contains(text), "{err}");
    }
}

#[test]
fn a_panic_ends_with_101() {
    let dir = std::env::temp_dir().join(format!("ahom-panic-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("p.ah");
    std::fs::write(&file, "fn main() {\n    println(\"a\");\n    panic(\"b\");\n}\n").unwrap();
    let (status, out, err) = ahom(&["run", file.to_str().unwrap()]);
    std::fs::remove_dir_all(&dir).unwrap();
    assert_eq!((status, out.as_str()), (101, "a\n"));
    assert!(err.ends_with("p.ah:3:5: b\n"), "{err}");
}

#[test]
fn sources_in_the_repository_are_formatted() {
    let (status, out, err) = ahom(&["fmt", "--check", "examples", "tests/modules", "crates"]);
    assert_eq!((status, out.as_str(), err.as_str()), (0, "", ""));
}

/// Panics that checking has to rule out.
const NEVER: [&str; 2] = ["already moved", "is gone"];

/// Cuts a source into words and the single characters between them.
fn words(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let word = |c: char| c.is_alphanumeric() || c == '_';
    let mut before = false;
    for (i, c) in text.char_indices() {
        if i > start && !(before && word(c)) {
            out.push(&text[start..i]);
            start = i;
        }
        before = word(c);
    }
    out.push(&text[start..]);
    out
}

/// Damages every program in many ways. Whatever comes out, the tools must answer and not crash.
#[test]
fn broken_programs_are_survived() {
    const THREADS: usize = 6;
    let run = |part: usize| {
        // Fixed, so that a failure repeats.
        let mut seed = 0x9e37_79b9_7f4a_7c15u64 + part as u64;
        let mut random = move |n: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            (seed % n as u64) as usize
        };
        let pieces =
            ["{", "}", "(", ")", "\"", "let ", "::", "<", "..", "&", "match ", "0", "x", "'", "|"];
        let rounds = std::env::var("AHOM_ROUNDS").map_or(40, |n| n.parse().unwrap());
        for case in all_cases().into_iter().skip(part).step_by(THREADS) {
            let chars: Vec<char> = case.source.chars().collect();
            for _ in 0..rounds {
                let (a, b) = (random(chars.len() + 1), random(12));
                let cut = |i: usize| chars[..i.min(chars.len())].iter().collect::<String>();
                let rest = |i: usize| chars[i.min(chars.len())..].iter().collect::<String>();
                let lines: Vec<&str> = case.source.lines().collect();
                let text = match random(7) {
                    // These often still make sense, and run.
                    4 => {
                        let (from, to) = (random(lines.len()), random(lines.len()));
                        let mut lines = lines.clone();
                        lines.insert(to, lines[from]);
                        lines.join("\n")
                    }
                    5 => {
                        let mut lines = lines.clone();
                        lines.remove(random(lines.len()));
                        lines.join("\n")
                    }
                    6 => {
                        let mut words = words(&case.source);
                        let names: Vec<usize> = (0..words.len())
                            .filter(|&i| words[i].starts_with(|c: char| c.is_ascii_lowercase()))
                            .collect();
                        let (from, to) = (random(names.len()), random(names.len()));
                        words[names[to]] = words[names[from]];
                        words.concat()
                    }
                    0 => cut(a),
                    1 => cut(a) + &rest(a + b),
                    2 => cut(a) + pieces[random(pieces.len())] + &rest(a),
                    _ => cut(a + b) + &rest(a),
                };
                let tried = std::panic::catch_unwind(|| {
                    let mut map = SourceMap::default();
                    let id = map.add("case.ah".into(), text.clone());
                    let parsed = parser::parse(id, &text);
                    let mut diags = parsed.diags;
                    if !diags.iter().any(Diagnostic::is_error) {
                        assert!(ahom_fmt::format(id, &text).is_ok(), "the formatter gave up");
                        let checked = ahom_check::check(&mut map, &parsed.file);
                        diags = checked.diags;
                        if let Some(program) = checked.program {
                            let mut out = Vec::new();
                            let end =
                                ahom_interp::run_for(&program, &mut out, STACK / 2, Some(5000));
                            if let Err(e) = end {
                                for bad in NEVER {
                                    assert!(!e.message.contains(bad), "{}", e.message);
                                }
                            }
                        }
                    }
                    diags.iter().for_each(|d| drop(d.render(&map)));
                });
                assert!(tried.is_ok(), "crashed on a changed {}:\n{text}", case.name);
            }
        }
    };
    let threads: Vec<_> = (0..THREADS)
        .map(|part| {
            let thread = std::thread::Builder::new().stack_size(STACK);
            thread.spawn(move || run(part)).unwrap()
        })
        .collect();
    let failed = threads.into_iter().filter_map(|t| t.join().err()).next();
    if let Some(e) = failed {
        std::panic::resume_unwind(e);
    }
}
