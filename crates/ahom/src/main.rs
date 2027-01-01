use ahom_check::public::{self, Entry};
use ahom_syntax::{Diagnostic, FileId, SourceMap, loader, package};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

mod doc;

const HELP: &str = "\
Usage: ahom <command> [path]

Commands:
  new [--lib] PATH        make a folder with a new package, for a program or a library
  run [PATH] [-- ARGS]    check a program and run it, with arguments for `Env::args`
  build [PATH] [-o FILE] [--debug] [--target NAME]
                          check a program and make a native one; FILE defaults to its name;
                          --debug adds what a debugger needs, and leaves out optimizations;
                          --target picks another system, such as `x86_64-linux`
  check [PATH]            check a program
  test [PATH] [--only TEXT] [--seed N]
                          check a program and run its examples and tests; --only picks those
                          with a text in their name, --seed makes up other values
  bench [PATH] [--only TEXT]
                          check a program and measure its tests that are marked `#[bench]`
  verify [PATH] [--only TEXT] [--all]
                          prove that contracts hold for all arguments, with the solver Z3;
                          --all also proves that functions without one do not panic
  api [PATH]              write down in `api.txt` what a library offers to others
  api check [PATH]        compare it with `api.txt`, and fail if it can break the code of others
                          although the version does not allow that
  doc [PATH] [-o FILE]    make a page about a library; `ahom doc --std` is about `std`
  fmt [--check] PATH...   rewrite files in the standard layout; --check only lists them
  update [PATH]           take the newest versions and commits of the packages that are used
  lsp                     talk to an editor over standard input and output

PATH is a source file, or a folder that holds `src/main.ah`, `main.ah` or `src/lib.ah`.
It defaults to the current folder. `fmt` also takes folders, and formats every `.ah` file inside.
";

/// The interpreter and checker recurse, so they get a large stack. It only uses what it touches.
const STACK: usize = 1 << 30;

fn main() -> ExitCode {
    let run = || {
        let args: Vec<String> = std::env::args().skip(1).collect();
        ExitCode::from(command(&args))
    };
    let thread = std::thread::Builder::new().stack_size(STACK).spawn(run);
    thread.expect("a thread can start").join().unwrap_or(ExitCode::from(70))
}

fn command(args: &[String]) -> u8 {
    let rest = args.get(1..).unwrap_or(&[]);
    match args.first().map(String::as_str) {
        Some("run") => {
            let at = rest.iter().position(|a| a == "--").unwrap_or(rest.len());
            let (rest, args) = (&rest[..at], rest.get(at + 1..).unwrap_or(&[]));
            one_path(rest, |p| match check(p) {
                Some((mut program, map)) if program.native => {
                    ahom_native::run(&mut program, &map, args).map_or_else(
                        |message| {
                            eprintln!("error: {message}");
                            70
                        },
                        |status| status as u8,
                    )
                }
                Some((program, map)) => run(&program, &map),
                None => 1,
            })
        }
        Some("build") => build(rest),
        Some("check") => one_path(rest, |p| if check(p).is_some() { 0 } else { 1 }),
        Some("test") => {
            let (mut only, mut seed, mut paths) = (String::new(), 0, Vec::new());
            let mut rest = rest.iter();
            while let Some(a) = rest.next() {
                match a.as_str() {
                    "--only" => match rest.next() {
                        Some(text) => only = text.clone(),
                        None => return usage("`--only` needs a text"),
                    },
                    "--seed" => match rest.next().and_then(|n| n.parse().ok()) {
                        Some(n) => seed = n,
                        None => return usage("`--seed` needs a number"),
                    },
                    _ => paths.push(a.clone()),
                }
            }
            one_path(&paths, |p| match check(p) {
                Some((mut program, map)) => test(&mut program, &map, &only, seed),
                None => 1,
            })
        }
        Some("bench") => {
            let (only, rest) = match rest {
                [a, text, rest @ ..] if a == "--only" => (text.clone(), rest),
                [path, a, text] if a == "--only" => (text.clone(), std::slice::from_ref(path)),
                _ => (String::new(), rest),
            };
            one_path(rest, |p| match check(p) {
                Some((mut program, map)) => bench(&mut program, &map, &only),
                None => 1,
            })
        }
        Some("verify") => {
            let (mut only, mut paths) = (String::new(), Vec::new());
            let mut how: Check = ahom_check::check_to_prove;
            let mut rest = rest.iter();
            while let Some(a) = rest.next() {
                match a.as_str() {
                    "--all" => how = ahom_check::check_to_prove_all,
                    "--only" => match rest.next() {
                        Some(text) => only = text.clone(),
                        None => return usage("`--only` needs a text"),
                    },
                    _ => paths.push(a.clone()),
                }
            }
            one_path(&paths, |p| match checked(p, how) {
                Some((mut program, map)) => verify(&mut program, &map, &only),
                None => 1,
            })
        }
        Some("fmt") => fmt(rest),
        Some("new") => new(rest),
        Some("api") => match rest.first().map(String::as_str) {
            Some("check") => one_path(&rest[1..], |p| api(p, true)),
            _ => one_path(rest, |p| api(p, false)),
        },
        Some("doc") => document(rest),
        Some("update") => one_path(rest, update),
        Some("lsp") => {
            let (input, output) = (std::io::stdin().lock(), std::io::stdout().lock());
            ahom_lsp::serve(input, output)
        }
        Some("--version" | "-V") => {
            println!("ahom {}", env!("CARGO_PKG_VERSION"));
            0
        }
        Some("help" | "--help" | "-h") => {
            print!("{HELP}");
            0
        }
        Some(other) => usage(&format!("unknown command `{other}`")),
        None => usage("a command is missing"),
    }
}

fn usage(message: &str) -> u8 {
    eprint!("error: {message}\n\n{HELP}");
    2
}

fn one_path(args: &[String], f: impl FnOnce(&Path) -> u8) -> u8 {
    match args {
        [] => f(Path::new(".")),
        [flag] if flag.starts_with('-') => usage(&format!("unknown option `{flag}`")),
        [path] => f(Path::new(path)),
        _ => usage("expected one path"),
    }
}

fn root_file(path: &Path) -> Result<PathBuf, String> {
    if !path.is_dir() {
        return Ok(path.to_path_buf());
    }
    let choices = ["src/main.ah", "main.ah", "src/lib.ah"].map(|f| path.join(f));
    choices.into_iter().find(|p| p.is_file()).ok_or_else(|| {
        format!("{} holds none of src/main.ah, main.ah and src/lib.ah", path.display())
    })
}

/// `ahom new [--lib] PATH`
fn new(args: &[String]) -> u8 {
    let (flags, paths): (Vec<_>, Vec<_>) = args.iter().partition(|a| a.starts_with('-'));
    let library = match flags[..] {
        [] => false,
        [f] if f == "--lib" => true,
        _ => return usage("`new` only knows `--lib`"),
    };
    let [path] = paths[..] else { return usage("`new` needs one path") };
    let dir = Path::new(path);
    let name = dir.file_name().map(|n| n.to_string_lossy().replace('-', "_").to_lowercase());
    let Some(name) = name.filter(|n| package::is_name(n)) else {
        eprintln!(
            "error: a package is named with small letters, digits and `_`, but not like a word of the language"
        );
        return 1;
    };
    let manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"{}\"\n\n[dependencies]\n",
        package::EDITION
    );
    let (file, text) = match library {
        true => ("src/lib.ah", LIBRARY),
        false => ("src/main.ah", PROGRAM),
    };
    let make = || -> std::io::Result<()> {
        // It is an error if the folder is there, so nothing gets lost.
        std::fs::create_dir(dir)?;
        std::fs::create_dir(dir.join("src"))?;
        std::fs::write(dir.join(package::MANIFEST), manifest)?;
        std::fs::write(dir.join(file), text)
    };
    match make() {
        Ok(()) => {
            println!("made {}; try `ahom test {path}`", dir.join(file).display());
            0
        }
        Err(e) => {
            eprintln!("error: cannot make {path}: {e}");
            1
        }
    }
}

/// What the library in a package offers, with its name and version.
fn library(path: &Path) -> Option<(package::Manifest, Vec<Entry>)> {
    let wrong = |message: String| {
        eprintln!("error: {message}");
        None
    };
    let file = path.join("src/lib.ah");
    if !file.is_file() {
        return wrong(format!("{} is not a library, because it has no src/lib.ah", path.display()));
    }
    let manifest = path.join(package::MANIFEST);
    let text = match std::fs::read_to_string(&manifest) {
        Ok(t) => t,
        Err(e) => return wrong(format!("cannot read {}: {e}", manifest.display())),
    };
    let (mut map, mut diags) = (SourceMap::default(), Vec::new());
    let manifest = package::read(&manifest, text, &mut map, &mut diags);
    report(&diags, &map);
    let mut offers = Vec::new();
    let ok = checked_with(&file, |map, root| {
        let mut c = ahom_check::offers(map, root, false);
        offers = std::mem::take(&mut c.public);
        c
    });
    ok?;
    Some((manifest?, offers))
}

/// `ahom api [check] [PATH]`
fn api(path: &Path, compare: bool) -> u8 {
    let Some((m, offers)) = library(path) else { return 1 };
    let file = path.join(public::FILE);
    let new = public::write(&m.name, &m.version, &offers);
    if !compare {
        if let Err(e) = std::fs::write(&file, new) {
            eprintln!("error: cannot write {}: {e}", file.display());
            return 1;
        }
        println!("wrote {}", file.display());
        return 0;
    }
    let old = match std::fs::read_to_string(&file) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: cannot read {}: {e}; `ahom api` makes it", file.display());
            return 1;
        }
    };
    let ((old_version, old), (_, new)) = (public::parse(&old), public::parse(&new));
    let change = public::compare(&old, &new);
    for b in &change.breaks {
        println!("BREAKS {b}");
    }
    for a in &change.adds {
        println!("fine   {a}");
    }
    let (breaks, adds) = (change.breaks.len(), change.adds.len());
    if breaks == 0 {
        println!("nothing breaks, {adds} other changes");
        return 0;
    }
    if public::may_break(&old_version, &m.version) {
        println!("{breaks} changes break others, which version {} may do", m.version);
        return 0;
    }
    println!(
        "{breaks} changes can break the code of others, and going from version {old_version} to {} \
         does not say so",
        m.version
    );
    1
}

/// `ahom doc [PATH | --std] [-o FILE]`
fn document(args: &[String]) -> u8 {
    let (mut path, mut out, mut std) = (None, None, false);
    let mut args = args.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "-o" => match args.next() {
                Some(file) => out = Some(PathBuf::from(file)),
                None => return usage("`-o` needs a file"),
            },
            "--std" => std = true,
            flag if flag.starts_with('-') => return usage(&format!("unknown option `{flag}`")),
            p if path.is_none() => path = Some(p),
            _ => return usage("expected one path"),
        }
    }
    let (name, version, offers) = if std {
        let mut map = SourceMap::default();
        let text = "fn main() {}";
        let root = ahom_syntax::parser::parse(map.add("main.ah".into(), text.into()), text);
        let c = ahom_check::offers(&mut map, &root.file, true);
        ("std".to_string(), env!("CARGO_PKG_VERSION").to_string(), c.public)
    } else {
        match library(Path::new(path.unwrap_or("."))) {
            Some((m, offers)) => (m.name, m.version, offers),
            None => return 1,
        }
    };
    let out = out.unwrap_or_else(|| PathBuf::from(format!("{name}.html")));
    if let Err(e) = std::fs::write(&out, doc::page(&name, &version, &offers)) {
        eprintln!("error: cannot write {}: {e}", out.display());
        return 1;
    }
    println!("wrote {}", out.display());
    0
}

const PROGRAM: &str = r#"fn greeting(name: &str) -> String
    ensures result.contains(name)
{
    "Hello, {name}!"
}

fn main() {
    println(&greeting("world"));
}

test "greets by name" {
    assert(greeting("Ada") == "Hello, Ada!");
}
"#;

const LIBRARY: &str = r#"/// Keeps `x` between `low` and `high`.
pub fn clamp(x: i64, low: i64, high: i64) -> i64
    requires low <= high
    ensures low <= result && result <= high
    example clamp(12, 0, 10) == 10
{
    if x < low {
        low
    } else if x > high {
        high
    } else {
        x
    }
}
"#;

/// `ahom update`: forgets the commits that were kept, and looks them up again.
fn update(path: &Path) -> u8 {
    let Some(home) = root_file(path).ok().and_then(|p| package::home(&p)) else {
        eprintln!("error: {} has no {}", path.display(), package::MANIFEST);
        return 1;
    };
    let lock = home.join(package::LOCK);
    let old = std::fs::read_to_string(&lock).ok();
    if old.is_some()
        && let Err(e) = std::fs::remove_file(&lock)
    {
        eprintln!("error: cannot remove {}: {e}", lock.display());
        return 1;
    }
    let ok = checked(path, ahom_check::check).is_some();
    // What does not even arrive leaves everything as it was.
    if !lock.is_file()
        && !ok
        && let Some(old) = old
    {
        let _ = std::fs::write(&lock, old);
    }
    !ok as u8
}

fn report(diags: &[Diagnostic], map: &SourceMap) {
    for d in diags {
        eprintln!("{}", d.render(map));
    }
    let errors = diags.iter().filter(|d| d.is_error()).count();
    if errors > 0 {
        eprintln!("{errors} error{}", if errors == 1 { "" } else { "s" });
    }
}

type Check = fn(&mut SourceMap, &ahom_syntax::ast::File) -> ahom_check::Checked;

/// Checks a program, and proves what its attributes ask for.
fn check(path: &Path) -> Option<(ahom_check::tir::Program, SourceMap)> {
    let (program, map) = checked(path, ahom_check::check)?;
    let report = ahom_verify::prove_marked(&program);
    for d in &report.diags {
        eprintln!("{}", d.render(&map));
    }
    report.diags.is_empty().then_some((program, map))
}

fn verify(program: &mut ahom_check::tir::Program, map: &SourceMap, only: &str) -> u8 {
    program.proofs.retain(|p| p.name.contains(only));
    let r = ahom_verify::prove_marked(program);
    for d in &r.diags {
        eprintln!("{}", d.render(map));
    }
    let more = if r.skipped > 0 { format!(", {} not tried", r.skipped) } else { String::new() };
    println!("{} proved, {} not proved{more}", r.proved, r.failed);
    !r.diags.is_empty() as u8
}

fn checked(path: &Path, how: Check) -> Option<(ahom_check::tir::Program, SourceMap)> {
    checked_with(path, how)
}

fn checked_with(
    path: &Path,
    how: impl FnOnce(&mut SourceMap, &ahom_syntax::ast::File) -> ahom_check::Checked,
) -> Option<(ahom_check::tir::Program, SourceMap)> {
    let loaded = root_file(path)
        .and_then(|p| loader::load(&p).map_err(|e| format!("cannot read {}: {e}", p.display())));
    let mut loaded = match loaded {
        Ok(l) => l,
        Err(message) => {
            eprintln!("error: {message}");
            return None;
        }
    };
    // Types of a program that does not parse would only add noise.
    if loaded.diags.iter().any(Diagnostic::is_error) {
        report(&loaded.diags, &loaded.map);
        return None;
    }
    let checked = how(&mut loaded.map, &loaded.root);
    report(&checked.diags, &loaded.map);
    Some((checked.program?, loaded.map))
}

fn run(program: &ahom_check::tir::Program, map: &SourceMap) -> u8 {
    let mut out = BufWriter::new(std::io::stdout().lock());
    match ahom_interp::run(program, &mut out, STACK) {
        Ok(status) => status,
        Err(p) => {
            let _ = out.flush();
            eprint!("{}", describe(&p, map));
            101
        }
    }
}

fn build(args: &[String]) -> u8 {
    let (mut path, mut out, mut debug) = (None, None, false);
    let mut args = args.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "-o" => match args.next() {
                Some(file) => out = Some(PathBuf::from(file)),
                None => return usage("`-o` needs a file"),
            },
            "--debug" => debug = true,
            "--target" => {
                eprintln!(
                    "error: only the `ahom` made in Ahom has other targets than this machine"
                );
                return 1;
            }
            flag if flag.starts_with('-') => return usage(&format!("unknown option `{flag}`")),
            _ if path.is_some() => return usage("expected one path"),
            _ => path = Some(Path::new(a)),
        }
    }
    let path = path.unwrap_or(Path::new("."));
    let Some((mut program, map)) = check(path) else { return 1 };
    // A folder gives its own name to the program.
    let full = path.canonicalize().unwrap_or(path.to_path_buf());
    let mut out = out.unwrap_or_else(|| PathBuf::from(full.file_stem().unwrap_or("main".as_ref())));
    if cfg!(windows) && out.extension().is_none() {
        out.set_extension("exe");
    }
    if out.is_dir() {
        eprintln!("error: {} is a folder; choose another name with `-o`", out.display());
        return 1;
    }
    match ahom_native::build(&mut program, &map, &out, debug) {
        Ok(()) => 0,
        Err(message) => {
            eprintln!("error: {message}");
            1
        }
    }
}

fn describe(p: &ahom_interp::Panic, map: &SourceMap) -> String {
    let at = map.position(p.span.file, p.span.lo);
    let mut out = format!("panic at {}:{}:{}: {}\n", at.file, at.line, at.column, p.message);
    // `main` is called from nowhere.
    if let Some((note, span)) = p.note.as_ref().filter(|n| n.1 != Default::default()) {
        let at = map.position(span.file, span.lo);
        out += &format!("  {note}: {}:{}:{}\n", at.file, at.line, at.column);
    }
    out
}

fn bench(program: &mut ahom_check::tir::Program, map: &SourceMap, only: &str) -> u8 {
    program.examples.retain(|x| x.bench && x.name.contains(only));
    let names: Vec<String> = program.examples.iter().map(|x| x.name.clone()).collect();
    let ran = match ahom_native::test(program, map, true) {
        Ok(r) => r,
        Err(message) => {
            eprintln!("error: {message}");
            return 70;
        }
    };
    let time = |ns: f64| match ns {
        0.0..1e3 => format!("{ns:.1} ns"),
        1e3..1e6 => format!("{:.2} us", ns / 1e3),
        1e6..1e9 => format!("{:.2} ms", ns / 1e6),
        _ => format!("{:.2} s", ns / 1e9),
    };
    let mut failed = false;
    let width = names.iter().map(|n| n.chars().count()).max().unwrap_or(0);
    for (name, (_, status, message)) in names.iter().zip(ran) {
        let last = message.trim_end().rsplit('\n').next().unwrap_or("");
        let times: Vec<f64> = last.split(' ').skip(1).filter_map(|n| n.parse().ok()).collect();
        match times[..] {
            [usual, least, most] if status == Some(0) => {
                let (usual, least, most) = (time(usual), time(least), time(most));
                println!("{name:width$}  {usual:>10}  (from {least} to {most})");
            }
            _ => {
                failed = true;
                print!("FAILED {name}\n{message}");
            }
        }
    }
    if names.is_empty() {
        println!("no test is marked `#[bench]`");
    }
    failed as u8
}

fn test(program: &mut ahom_check::tir::Program, map: &SourceMap, only: &str, seed: u64) -> u8 {
    let name = |id: usize| program.fns[id].name.contains(only);
    let subjects = program.subjects.iter().filter(|s| name(s.id)).cloned().collect();
    program.subjects = subjects;
    program.examples.retain(|x| x.name.contains(only));
    let (mut passed, mut failed) = (0, 0);
    let mut tried = |what: String, trial: Option<ahom_interp::Trial>| {
        let Some(t) = trial else {
            println!("skipped {what}, because no values can be made for its parameters");
            return;
        };
        if t.failure.as_ref().is_some_and(|f| f.1.message == ahom_interp::NATIVE) {
            println!("skipped {what}, because made-up values only work without native code");
            return;
        }
        if let Some((args, p)) = t.failure {
            failed += 1;
            print!("FAILED {what} with {args}\n{}", describe(&p, map));
            return;
        }
        passed += (t.ran > 0) as usize;
        if t.ran < 20 {
            let why = if t.cut > 0 { "the others took too long" } else { "few fit its `requires`" };
            println!("note: {what} ran with only {} inputs, because {why}", t.ran);
        }
    };
    for s in &program.subjects {
        let what = format!("contract of `{}`", program.fns[s.id].name);
        tried(what, ahom_interp::try_function(program, s, seed, STACK));
    }
    for x in program.examples.iter().filter(|x| !x.params.is_empty()) {
        tried(format!("test `{}`", x.name), ahom_interp::try_test(program, x, seed, STACK));
    }
    if program.native {
        let names: Vec<String> = program
            .examples
            .iter()
            .filter(|x| x.params.is_empty())
            .map(|x| {
                let kind = if x.clause.is_some() { "example of" } else { "test" };
                format!("{kind} `{}`", x.name)
            })
            .collect();
        let ran = match ahom_native::test(program, map, false) {
            Ok(r) => r,
            Err(message) => {
                eprintln!("error: {message}");
                return 70;
            }
        };
        for (name, (out, status, message)) in names.iter().zip(ran) {
            let _ = std::io::stdout().write_all(&out);
            if status == Some(0) {
                passed += 1;
                let mut words = message.trim_end().rsplit('\n').next().unwrap_or("").split(' ');
                if let (Some("orders"), Some(n), Some(how)) =
                    (words.next(), words.next(), words.next())
                {
                    match how {
                        "all" => println!("{name} passes in all orders of its tasks: {n}"),
                        _ => println!("note: {name} has too many orders, and only {n} of them ran"),
                    }
                }
            } else {
                failed += 1;
                let how = if status.is_none() { "it was stopped by the system\n" } else { "" };
                print!("FAILED {name}\n{message}{how}");
            }
        }
        println!("{passed} passed, {failed} failed");
        return if failed == 0 { 0 } else { 1 };
    }
    for x in program.examples.iter().filter(|x| x.params.is_empty()) {
        let mut out = BufWriter::new(std::io::stdout().lock());
        if let Err(p) = ahom_interp::run_example(program, x, &mut out, STACK) {
            let _ = out.flush();
            drop(out);
            failed += 1;
            let kind = if x.clause.is_some() { "example of" } else { "test" };
            print!("FAILED {kind} `{}`\n{}", x.name, describe(&p, map));
        } else {
            passed += 1;
        }
    }
    println!("{passed} passed, {failed} failed");
    if failed == 0 { 0 } else { 1 }
}

fn collect(path: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    if !path.is_dir() {
        out.push(path.to_path_buf());
        return Ok(());
    }
    let mut entries: Vec<PathBuf> =
        std::fs::read_dir(path)?.map(|e| e.map(|e| e.path())).collect::<Result<_, _>>()?;
    entries.sort();
    for p in entries {
        let hidden = p.file_name().is_some_and(|n| n.to_string_lossy().starts_with('.'));
        if !hidden && (p.is_dir() && !p.is_symlink() || p.extension().is_some_and(|e| e == "ah")) {
            collect(&p, out)?;
        }
    }
    Ok(())
}

fn fmt(args: &[String]) -> u8 {
    let only_check = args.iter().any(|a| a == "--check");
    let paths: Vec<&String> = args.iter().filter(|a| *a != "--check").collect();
    if paths.is_empty() {
        return usage("`fmt` needs a file or a folder");
    }
    let mut files = Vec::new();
    for p in paths {
        if p.starts_with('-') {
            return usage(&format!("unknown option `{p}`"));
        }
        if let Err(e) = collect(Path::new(p), &mut files) {
            eprintln!("error: cannot read {p}: {e}");
            return 1;
        }
    }
    let mut status = 0;
    for file in files {
        let text = match std::fs::read_to_string(&file) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("error: cannot read {}: {e}", file.display());
                status = 1;
                continue;
            }
        };
        let mut map = SourceMap::default();
        let id: FileId = map.add(file.display().to_string(), text.clone());
        match ahom_fmt::format(id, &text) {
            Ok(new) if new == text => {}
            Ok(_) if only_check => {
                println!("{}", file.display());
                status = 1;
            }
            Ok(new) => {
                if let Err(e) = std::fs::write(&file, new) {
                    eprintln!("error: cannot write {}: {e}", file.display());
                    status = 1;
                }
            }
            Err(ahom_fmt::Error::Syntax(diags)) => {
                report(&diags, &map);
                status = 1;
            }
            Err(ahom_fmt::Error::Internal) => {
                eprintln!(
                    "error: {} was left alone, because formatting it would have changed it; \
                     this is a bug in `ahom fmt`",
                    file.display()
                );
                status = 1;
            }
        }
    }
    status
}
