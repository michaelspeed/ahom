//! Runs `tests/spec/`, where each file holds small programs for one rule of the specification.
//!
//! `//# name: kind` starts a program, and `//= text` lines give the output that it must print.
//! The kinds are `run`, `status N`, `panic TEXT`, `error CODE TEXT` and `warn CODE`, where the text
//! must appear in the message. Cases with `#[verified]` functions need the solver Z3, and are left
//! out without it. `passes` and `fails TEXT` run the examples and tests instead.

use ahom_syntax::{Diagnostic, SourceMap, parser};
use std::collections::BTreeSet;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::{Duration, Instant};

/// Each session that these tests play goes to the server in Ahom as well, through `also`.
#[path = "../../ahom_lsp/tests/session.rs"]
mod both_servers_agree;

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
    // Every other system has this library, and can talk to programs.
    let missing = ["#[link(name = \"z\")]", "Programs::start"];
    if cfg!(windows) && missing.iter().any(|m| case.source.contains(m)) {
        return Ok(());
    }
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
        if let Some(p) = program.as_mut().filter(|p| !p.proofs.is_empty()) {
            let Some(z3) = ahom_verify::find() else { return Ok(()) };
            let cache = ahom_verify::Cache::open(None);
            diags.extend(ahom_verify::prove_with(p, Some(&z3), &cache).diags);
        }
    }
    let shown: String = diags.iter().map(|d| d.render(&map)).collect();
    let (kind, rest) = case.kind.split_once(' ').unwrap_or((&case.kind, ""));
    if kind == "error" {
        let (code, text) = rest.split_once(' ').unwrap_or((rest, ""));
        let errors: Vec<_> = diags.iter().filter(|d| d.is_error()).collect();
        let hit = errors.iter().any(|d| {
            let helps = || d.notes.iter().any(|n| n.1.contains(text));
            d.code == code && (d.message.contains(text) || helps())
        });
        expect(hit, format!("expected {rest}, got:\n{shown}"))?;
        // One mistake gives one message.
        return expect(errors.len() == 1, format!("more than one error:\n{shown}"));
    }
    let Some(mut program) = program else { return Err(format!("does not check:\n{shown}")) };
    if kind == "warn" {
        let hit = diags.len() == 1 && diags[0].code == rest;
        return expect(hit, format!("expected one {rest}, got:\n{shown}"));
    }
    expect(diags.is_empty(), format!("unexpected messages:\n{shown}"))?;
    let mut out = Vec::new();
    if kind == "passes" || kind == "fails" {
        let mut failed = None;
        let tests = program.examples.len();
        if program.native {
            for (_, status, message) in ahom_native::test(&mut program, &map, false)? {
                failed = failed.or((status != Some(0)).then_some(message));
            }
            program.examples.retain(|x| !x.params.is_empty());
        }
        for x in &program.examples {
            let trial = if x.params.is_empty() {
                ahom_interp::run_example(&program, x, &mut out, STACK).err().map(|p| p.message)
            } else {
                failure(ahom_interp::try_test(&program, x, 0, STACK))
            };
            failed = failed.or(trial);
        }
        for s in &program.subjects {
            failed = failed.or(failure(ahom_interp::try_function(&program, s, 0, STACK)));
        }
        return match (kind, failed) {
            ("passes", None) => {
                expect(tests > 0 || !program.subjects.is_empty(), "nothing to test".into())
            }
            ("fails", Some(m)) if m.contains(rest) => Ok(()),
            (_, failed) => Err(format!("ended with {failed:?}")),
        };
    }
    let (out, status, message) = if program.native {
        let exe = temp_file();
        ahom_native::build(&mut program, &map, &exe, false)?;
        let out = native(&[&exe], 0);
        let _ = std::fs::remove_file(&exe);
        out
    } else {
        interpret(&program, &map, None)
    };
    // Trailing spaces are easy to lose in the expected text.
    let trim = |s: &str| s.lines().map(str::trim_end).collect::<Vec<_>>().join("\n");
    let ok = match kind {
        "run" => status == 0 && message.is_empty(),
        "status" => status.to_string() == rest && message.is_empty(),
        _ => status == 101 && message.contains(rest),
    };
    expect(ok, format!("ended with status {status}: {message}\nprinted:\n{out}"))?;
    let same = trim(&out) == trim(&case.output);
    expect(same, format!("expected:\n{}\nprinted:\n{out}", case.output))
}

/// What running a program gives: what it prints, how it ends, and what it says about it.
type Outcome = (String, i32, String);

fn interpret(program: &ahom_check::tir::Program, map: &SourceMap, fuel: Option<u64>) -> Outcome {
    let mut out = Vec::new();
    let mut errors = Vec::new();
    let result = ahom_interp::run_for(program, &mut out, &mut errors, STACK, fuel);
    let out = String::from_utf8(out).unwrap();
    let errors = String::from_utf8(errors).unwrap();
    let p = match result {
        Ok(status) => return (out, status as i32, errors),
        Err(p) => p,
    };
    let at = |span: ahom_syntax::Span| {
        let at = map.position(span.file, span.lo);
        format!("{}:{}:{}", at.file, at.line, at.column)
    };
    let mut message = format!("{errors}panic at {}: {}\n", at(p.span), p.message);
    if let Some((note, span)) = p.note.filter(|n| n.1 != Default::default()) {
        message += &format!("  {note}: {}\n", at(span));
    }
    (out, 101, message)
}

/// Hashes of maps are different each time a program runs, so what a message shows from there to the
/// end of the value is left out.
fn without_hashes(out: Outcome) -> Outcome {
    let mut parts = out.2.split("{ hash: ");
    let mut text = parts.next().unwrap_or_default().to_string();
    for p in parts {
        text += "{ hash";
        text += p.find("..").map_or(p, |end| &p[end..]);
    }
    (out.0, out.1, text)
}

fn native(exe: &[&Path], number: usize) -> Outcome {
    // A wrong program may never end.
    let mut child = if cfg!(windows) {
        Command::new(exe[0])
    } else {
        let mut sh = Command::new("sh");
        sh.args(["-c", "ulimit -t 10; ulimit -n 4096; exec \"$0\" \"$@\""]).args(exe);
        sh
    };
    let mut child = child
        // Freed memory is overwritten, and what is never freed is reported.
        .envs([("AHOM_COUNT", "1"), ("MallocScribble", "1"), ("MallocNanoZone", "0")])
        .env("AHOM_PROGRAM", number.to_string())
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let read = |mut from: Box<dyn Read + Send>| {
        std::thread::spawn(move || {
            let mut b = Vec::new();
            from.read_to_end(&mut b).unwrap();
            String::from_utf8_lossy(&b).into_owned()
        })
    };
    let out = read(Box::new(child.stdout.take().unwrap()));
    let err = read(Box::new(child.stderr.take().unwrap()));
    let start = Instant::now();
    let mut pause = Duration::from_micros(200);
    let status = loop {
        if let Some(s) = child.try_wait().unwrap() {
            break s.code().unwrap_or(-2);
        }
        // Connections take long when the other tests keep all processors busy, with any runtime.
        if start.elapsed() > Duration::from_secs(120) {
            child.kill().unwrap();
            child.wait().unwrap();
            break -3;
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(5));
    };
    (out.join().unwrap(), status, err.join().unwrap())
}

fn temp_file() -> PathBuf {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let (n, end) = (NEXT.fetch_add(1, Relaxed), std::env::consts::EXE_SUFFIX);
    let name = format!("ahom-spec-{}-{n}{end}", std::process::id());
    std::env::temp_dir().join(name)
}

/// Does something for each number below `n`, on all processors, or as many as `AHOM_JOBS` says.
fn each<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut out = Vec::new();
        loop {
            let i = next.fetch_add(1, Relaxed);
            if i >= n {
                return out;
            }
            out.push((i, f(i)));
        }
    };
    let mut all: Vec<(usize, T)> = std::thread::scope(|s| {
        let jobs = std::env::var("AHOM_JOBS").ok().and_then(|n| n.parse().ok());
        let all = || std::thread::available_parallelism().map_or(4, |n| n.get());
        let count = jobs.unwrap_or_else(all);
        let start = |_| {
            let thread = std::thread::Builder::new().stack_size(STACK + (16 << 20));
            thread.spawn_scoped(s, work).unwrap()
        };
        let threads: Vec<_> = (0..count).map(start).collect();
        threads.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// The compiler in Ahom shows a panic in the library where the program called it. If the other one
/// shows the place in the library, this leaves out both.
fn without_places(got: &Outcome, wanted: &Outcome) -> (Outcome, Outcome) {
    let (mut a, mut b) = (got.clone(), wanted.clone());
    if b.2.starts_with("panic at <") {
        for text in [&mut a.2, &mut b.2] {
            let rest = text.strip_prefix("panic at ").and_then(|t| t.split_once(": "));
            if let Some((_, rest)) = rest {
                *text = rest.to_string();
            }
        }
    }
    (a, b)
}

/// Runs programs both ways, and reports where they differ. `fuel` limits how long they may take; the
/// ones that need more are left out.
fn compare(programs: &[(String, String)], fuel: Option<u64>, debug: bool) -> usize {
    let made = each(programs.len(), |i| {
        let mut map = SourceMap::default();
        let id = map.add("case.ah".into(), programs[i].1.clone());
        let parsed = parser::parse(id, &programs[i].1);
        if parsed.diags.iter().any(Diagnostic::is_error) {
            return None;
        }
        // Another test reports programs that should check and do not.
        let mut program = ahom_check::check(&mut map, &parsed.file).program?;
        if program.native {
            return None;
        }
        let wanted = interpret(&program, &map, fuel);
        if fuel.is_some() && wanted.2.contains("too long") {
            return None;
        }
        let start = format!("ahom_start_{i}");
        let object = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            ahom_native::object(&mut program, &map, &start, debug)
        }));
        Some((i, wanted, object.unwrap_or(Err("the compiler panicked".into()))))
    });
    let mut failed = Vec::new();
    let mut differs = |i: usize, wanted: &Outcome, got: String| {
        let (name, source) = &programs[i];
        let source = if fuel.is_some() { source } else { "" };
        failed.push(format!("--- {name}\nwanted {wanted:?}\ngot    {got}\n{source}"));
    };
    let (mut ready, mut objects) = (Vec::new(), Vec::new());
    for (i, wanted, object) in made.into_iter().flatten() {
        match object {
            Ok(o) => {
                ready.push((i, wanted));
                objects.push((i, o));
            }
            Err(e) => differs(i, &wanted, e),
        }
    }
    let got = run_all(&objects, None);
    for ((i, wanted), got) in ready.iter().zip(got) {
        if without_hashes(got.clone()) != without_hashes(wanted.clone()) {
            differs(*i, wanted, format!("{got:?}"));
        }
    }
    if OWN_CODE {
        let of = |i: &usize| (*i, programs[*i].1.as_str());
        let made = own_objects(&ready.iter().map(|r| of(&r.0)).collect::<Vec<_>>(), OWN, debug);
        static RUNTIME: std::sync::OnceLock<Vec<u8>> = std::sync::OnceLock::new();
        let got = run_all(&made, Some(RUNTIME.get_or_init(|| own_runtime(false, OWN))));
        for ((i, wanted), got) in ready.iter().zip(got) {
            // There, the program has its number as a name.
            let got = (got.0, got.1, got.2.replace(&format!("{i}.ah:"), "case.ah:"));
            let (a, b) = without_places(&got, wanted);
            if without_hashes(a) != without_hashes(b) {
                differs(*i, wanted, format!("{got:?} from the compiler in Ahom"));
            }
        }
    }
    assert!(failed.is_empty(), "{} differ\n{}", failed.len(), failed.join("\n"));
    ready.len()
}

/// The name that the compiler in Ahom has for this machine, or nothing if it writes no code for it.
const OWN: &str = if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
    "arm64-macos"
} else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
    "x86_64-macos"
} else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
    "arm64-linux"
} else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
    "x86_64-linux"
} else if cfg!(all(windows, target_arch = "x86_64")) {
    "x86_64-windows"
} else {
    ""
};

const OWN_CODE: bool = !OWN.is_empty();

/// This one can also run programs for the others.
const RUNS_OTHERS: bool = cfg!(all(target_os = "macos", target_arch = "aarch64"));

/// Puts programs into one file, and runs each.
fn run_all(objects: &[(usize, Vec<u8>)], runtime: Option<&[u8]>) -> Vec<Outcome> {
    let exe = temp_file();
    ahom_native::bundle(objects, runtime, &exe).unwrap();
    let got = each(objects.len(), |n| native(&[&exe], objects[n].0));
    let _ = std::fs::remove_file(&exe);
    got
}

/// The same for another system or processor, as far as this machine can run such programs. For Linux
/// and Windows, `linux.c` and `windows.c` take the place of the system.
fn run_all_for(target: &str, objects: &[(usize, Vec<u8>)], runtime: &[u8]) -> Vec<Outcome> {
    // Several tests do this at the same time.
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let f = Folder::new(&format!("{target}-{}", NEXT.fetch_add(1, Relaxed)));
    f.write("choose.c", &ahom_native::chooser(objects));
    std::fs::write(f.0.join("rt.o"), runtime).unwrap();
    for (i, o) in objects {
        std::fs::write(f.0.join(format!("{i}.o")), o).unwrap();
    }
    let run = |tool: &Path, args: &[&str]| {
        let ran = Command::new(tool).args(args).current_dir(&f.0).output().unwrap();
        assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
        ran.stdout
    };
    let cc = Path::new("cc");
    let names: Vec<String> = objects.iter().map(|o| format!("{}.o", o.0)).collect();
    let names = names.iter().map(|n| n.as_str());
    let (processor, system) = target.split_once('-').unwrap();
    if system == "macos" {
        let mut args = vec!["-arch", processor, "choose.c", "rt.o", "-o", "all"];
        args.extend(["-Wl,-dead_strip", "-Wl,-stack_size,0x20000000"]);
        run(cc, &args.into_iter().chain(names).collect::<Vec<_>>());
        return each(objects.len(), |n| native(&[f.0.join("all").as_path()], objects[n].0));
    }
    let lld = linker().unwrap();
    // The C program that takes the place of the system, and the names that it knows.
    let source = format!("crates/ahom/tests/{system}.c");
    let source = root().canonicalize().unwrap().join(source);
    let host = f.0.join("host");
    run(cc, &["-O1", "-w", "-arch", processor, source.to_str().unwrap(), "-o", "host"]);
    let known = run(&host, &[]);
    let go = || each(objects.len(), |n| native(&[&host, &f.0.join("all")], objects[n].0));
    if system == "windows" {
        std::fs::write(f.0.join("system.def"), known).unwrap();
        let args =
            ["-flavor", "link", "/lib", "/def:system.def", "/out:system.lib", "/machine:x64"];
        run(&lld, &args);
        let kind = "--target=x86_64-pc-windows-msvc";
        run(cc, &[kind, "-fno-builtin", "-w", "-c", "choose.c"]);
        let mut args = vec!["-flavor", "link", "/subsystem:console", "/entry:main", "/opt:ref"];
        args.extend(["/nodefaultlib", "/dynamicbase", "/out:all"]);
        // This system has larger pages.
        args.extend(["/align:16384", "choose.o", "rt.o", "system.lib"]);
        run(&lld, &args.into_iter().chain(names).collect::<Vec<_>>());
        return go();
    }
    std::fs::write(f.0.join("libc.c"), known).unwrap();
    let kind = if processor == "arm64" { "aarch64" } else { processor };
    let kind = format!("--target={kind}-linux-gnu");
    run(cc, &[&kind, "-fPIC", "-fno-builtin", "-w", "-c", "libc.c", "choose.c"]);
    run(&lld, &["-flavor", "gnu", "-shared", "libc.o", "-o", "libc.so"]);
    let mut args = vec!["-flavor", "gnu", "-pie", "--gc-sections", "-e", "main", "-o", "all"];
    args.extend(["-z", "max-page-size=0x4000", "-z", "separate-loadable-segments"]);
    args.extend(["choose.o", "rt.o", "libc.so"]);
    run(&lld, &args.into_iter().chain(names).collect::<Vec<_>>());
    go()
}

/// The linker that comes with Rust, which knows every format.
fn linker() -> Option<PathBuf> {
    let ran = Command::new("rustc").args(["--print", "target-libdir"]).output().ok()?;
    let lib = PathBuf::from(String::from_utf8(ran.stdout).ok()?.trim());
    let path = lib.parent()?.join("bin/rust-lld");
    path.exists().then_some(path)
}

fn has_rosetta() -> bool {
    // It can hang, and then `AHOM_ROSETTA=no` runs all others.
    if std::env::var("AHOM_ROSETTA").is_ok_and(|v| v == "no") {
        return false;
    }
    let ran = Command::new("arch").args(["-x86_64", "/usr/bin/true"]).output();
    ran.is_ok_and(|r| r.status.success())
}

/// The compiler in Ahom, as the one in Rust makes it.
fn made_by_itself(first: &Path) -> Result<PathBuf, String> {
    let f = Folder::new("made-by-itself");
    let runtime = f.0.join("rt.o");
    std::fs::write(&runtime, runtime_by(first, false, OWN)).unwrap();
    let exe = temp_file();
    let mut c = Command::new(first);
    c.args(["build", "compiler/src/main.ah", "-o", exe.to_str().unwrap()]);
    c.env("AHOM_RT", &runtime).env("AHOM_STD", "library").current_dir(root());
    let out = c.output().unwrap();
    let text = String::from_utf8_lossy(&out.stderr).into_owned();
    if out.status.success() && text.is_empty() { Ok(exe) } else { Err(text) }
}

fn ahomc() -> &'static Path {
    // One failure is enough to know, because this takes long.
    static MADE: std::sync::OnceLock<Result<PathBuf, String>> = std::sync::OnceLock::new();
    let made = MADE.get_or_init(|| {
        let exe = temp_file();
        let (status, _, err) = ahom(&["build", "compiler", "-o", exe.to_str().unwrap()]);
        if status != 0 || !err.is_empty() {
            return Err(format!("{status}: {err}"));
        }
        // Only the runtime in Ahom can talk to other programs on Windows.
        if cfg!(windows) { made_by_itself(&exe) } else { Ok(exe) }
    });
    made.as_ref().unwrap_or_else(|e| panic!("the compiler in Ahom is not there: {e}"))
}

/// The runtime in Ahom, as the compiler in Ahom makes it. It can count memory that is lost.
fn own_runtime(count: bool, target: &str) -> Vec<u8> {
    runtime_by(ahomc(), count, target)
}

fn runtime_by(compiler: &Path, count: bool, target: &str) -> Vec<u8> {
    // Several tests make one at the same time.
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let f = Folder::new(&format!("runtime-{}", NEXT.fetch_add(1, Relaxed)));
    for file in std::fs::read_dir(root().join("compiler/rt")).unwrap() {
        let path = file.unwrap().path();
        let mut text = std::fs::read_to_string(&path).unwrap();
        if count {
            text = text.replace("const COUNT: bool = false", "const COUNT: bool = true");
        }
        f.write(path.file_name().unwrap().to_str().unwrap(), &text);
    }
    let ran = Command::new(compiler)
        .args(["dev", "--target", target, "runtime", "main.ah", "rt.o"])
        .env("AHOM_STD", root().canonicalize().unwrap().join("library"))
        .current_dir(&f.0)
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stderr), "");
    std::fs::read(f.0.join("rt.o")).unwrap()
}

/// Lets the compiler in Ahom make object files of programs, with `debug` for debuggers.
fn own_objects(programs: &[(usize, &str)], target: &str, debug: bool) -> Vec<(usize, Vec<u8>)> {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    let f = Folder::new(&format!("objects-{}", NEXT.fetch_add(1, Relaxed)));
    for (i, source) in programs {
        f.write(&format!("{i}.ah"), source);
    }
    let jobs: Vec<_> = programs.chunks(12).collect();
    each(jobs.len(), |j| {
        let ran = Command::new(ahomc())
            .args(["dev", "--target", target])
            .args(debug.then_some("--debug"))
            .args(["objects", "."])
            .args(jobs[j].iter().map(|p| format!("{}.ah", p.0)))
            .env("AHOM_STD", root().canonicalize().unwrap().join("library"))
            .current_dir(&f.0)
            .output()
            .unwrap();
        assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
    });
    let read = |i: usize| std::fs::read(f.0.join(format!("{i}.o")));
    programs.iter().map(|(i, _)| (*i, read(*i).unwrap())).collect()
}

/// Programs that need the system do the same with the code of both compilers. That of the compiler
/// in Ahom comes with a runtime in Ahom, too.
#[test]
fn both_compilers_make_the_same_programs() {
    make_the_same_programs(false);
}

/// What debuggers need changes the code of the compiler in Ahom, but not what it does.
#[test]
fn programs_for_debuggers_do_the_same() {
    make_the_same_programs(true);
}

fn make_the_same_programs(debug: bool) {
    if !OWN_CODE {
        return;
    }
    let mut all = all_cases();
    all.retain(|c| ["run", "status", "panic"].contains(&c.kind.split(' ').next().unwrap()));
    // Libraries are not linked into the file with all of them.
    all.retain(|c| !c.source.contains("#[link"));
    let sources: Vec<_> = all.iter().enumerate().map(|(i, c)| (i, c.source.as_str())).collect();
    let theirs = each(sources.len(), |i| {
        let mut map = SourceMap::default();
        let id = map.add(format!("{i}.ah"), sources[i].1.into());
        let parsed = parser::parse(id, sources[i].1);
        let mut program = ahom_check::check(&mut map, &parsed.file).program.unwrap();
        (i, ahom_native::object(&mut program, &map, &format!("ahom_start_{i}"), false).unwrap())
    });
    let mut wanted = run_all(&theirs, None);
    // The runtime in Rust counts wrongly now and then when threads end at the same time.
    if wanted.iter().any(|w| w.1 == 0 && w.2.contains("never given back")) {
        for (w, again) in wanted.iter_mut().zip(run_all(&theirs, None)) {
            if again.1 == 0 && !again.2.contains("never given back") {
                *w = again;
            }
        }
    }
    let compare = |target: &str, got: Vec<Outcome>| {
        for (c, (wanted, got)) in all.iter().zip(wanted.iter().zip(&got)) {
            // The compiler in Rust cannot talk to programs there, so nothing says what is right.
            if cfg!(windows) && c.source.contains("Programs::start") {
                continue;
            }
            let (got, wanted) = without_places(got, wanted);
            assert_eq!(got, wanted, "{} for {target}", c.name);
        }
        assert!(got.len() > 350);
    };
    // Debuggers on Windows get nothing yet.
    if debug && cfg!(windows) {
        return;
    }
    let own = own_objects(&sources, OWN, debug);
    compare(OWN, run_all(&own, Some(&own_runtime(true, OWN))));
    for target in ["x86_64-macos", "arm64-linux", "x86_64-linux", "x86_64-windows"] {
        if !RUNS_OTHERS
            || target.starts_with("x86") && !has_rosetta()
            || !target.contains("macos") && linker().is_none()
            || target.contains("windows") && debug
        {
            println!("{target} was left out, because something for it is missing");
            continue;
        }
        let own = own_objects(&sources, target, debug);
        compare(target, run_all_for(target, &own, &own_runtime(true, target)));
    }
}

/// The commands of the compiler in Ahom say and write the same.
#[test]
fn both_command_lines_do_the_same() {
    if !OWN_CODE {
        return;
    }
    let f = Folder::new("commands");
    std::fs::write(f.0.join("rt.o"), own_runtime(false, OWN)).unwrap();
    let all: &[&[&str]] = &[
        &[],
        &["nope"],
        &["help"],
        &["--version"],
        &["run", "a", "b"],
        &["run", "--fast"],
        &["build", "-o"],
        &["test", "--seed", "x"],
        &["fmt"],
        &["doc", "--std"],
        &["new", "Bad Name!"],
        &["new", "my-app"],
        &["run", "my-app"],
        &["test", "my-app", "--only", "greets by"],
        &["build", "my-app", "-o", "my-app"],
        &["build", "my-app", "-o", "app"],
        &["check", "my-app"],
        &["fmt", "--check", "my-app"],
        &["api", "my-app"],
        &["bench", "my-app"],
        &["update", "my-app"],
        &["new", "--lib", "lib"],
        &["run", "lib"],
        &["doc", "lib"],
        &["api", "lib"],
        &["api", "check", "lib"],
    ];
    let run = |exe: &Path, to: &str| {
        let dir = f.0.join(to);
        std::fs::create_dir(&dir).unwrap();
        let mut said = Vec::new();
        for args in all {
            let mut c = Command::new(exe);
            c.args(*args).current_dir(&dir).env("AHOM_RT", f.0.join("rt.o"));
            c.env("AHOM_STD", library_of_both());
            let out = c.output().unwrap();
            let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
            said.push((args, out.status.code(), text(&out.stdout), text(&out.stderr)));
        }
        let read = |name| std::fs::read_to_string(dir.join(name)).unwrap();
        let files = ["std.html", "lib.html", "lib/api.txt", "my-app/src/main.ah", "lib/ahom.toml"];
        (said, files.map(read))
    };
    let (ours, theirs) = std::thread::scope(|s| {
        let ours = s.spawn(|| run(Path::new(env!("CARGO_BIN_EXE_ahom")), "a"));
        let theirs = run(ahomc(), "b");
        (ours.join().unwrap(), theirs)
    });
    for (a, b) in ours.0.iter().zip(&theirs.0) {
        assert_eq!(a, b);
    }
    assert!(ours.1 == theirs.1, "the files differ");
}

/// So many tasks can only wait at the same time if none of them holds a thread.
const MANY_SLEEP: &str = r#"
use std::time::{Clock, sleep};

fn main() {
    let start = Clock::ticks();
    scope {
        for _ in 0..10000 {
            spawn(|| sleep(1000));
        }
    }
    let ms = (Clock::ticks() - start) / 1000000;
    println(&(if ms >= 1000 && ms < 30000 { "in time" } else { "too late" }));
}
"#;

/// A server that answers a thousand clients, all of which stay connected.
const MANY_TALK: &str = r#"
use std::net::{Net, Stream};
use std::os::IoError;

fn echo(stream: Box<dyn Stream>) fails { IoError } {
    let mut s = stream;
    loop {
        let bytes = s.read(100)?;
        if bytes.is_empty() {
            return;
        }
        s.write(&bytes)?;
    }
}

fn ask(stream: Box<dyn Stream>, n: u8) -> Box<dyn Stream> {
    let mut s = stream;
    let answer = try {
        s.write(&[n, 1, 2])?;
        s.read(100)?
    };
    assert(answer == Ok(Vec::from([n, 1, 2])));
    s
}

fn main() fails { IoError } {
    let listener = Net::listen("127.0.0.1:0")?;
    let address = "127.0.0.1:{listener.port()}";
    scope {
        spawn(|| scope {
            for _ in 0..1000 {
                let s = listener.accept() catch { e => panic("{e:?}") };
                spawn(move || echo(s) catch { e => panic("{e:?}") });
            }
        });
        // The system only lets some wait until they are accepted, so at most 50 ask at once.
        let to = &address;
        let mut open = Vec::new();
        for _ in 0..20 {
            let mut some = Vec::new();
            for i in 0..50 {
                some.push(spawn(move || {
                    ask(Net::connect(to) catch { e => panic("{e:?}") }, i)
                }));
            }
            for t in some {
                let s = t.join();
                open.push(spawn(move || s));
            }
        }
        for turn in 0..3 {
            let all: Vec<Box<dyn Stream>> = open.into_iter().map(|t| t.join()).collect();
            assert(all.len() == 1000);
            open = Vec::new();
            for s in all {
                open.push(spawn(move || ask(s, turn)));
            }
        }
    }
    println("done");
}
"#;

/// The first task and another one take turns, and a third one has a time limit again and again.
const MANY_TURNS: &str = r#"
use std::sync::channel;
use std::time::sleep;

fn main() {
    let (ask, asked) = channel::<u64>(1);
    let (say, said) = channel::<u64>(1);
    scope {
        spawn(move || for x in asked {
            let _ = say.send(x + 1);
        });
        spawn(|| for _ in 0..200 {
            race {
                drop(sleep(1)),
                drop(sleep(100000)),
            };
        });
        let mut x = 0;
        while x < 50000 {
            let _ = ask.send(x);
            x = said.recv().unwrap();
        }
        drop(ask);
    }
    println("done");
}
"#;

/// The first task goes to other stacks, although there are no other tasks.
const FIRST_LENDS: &str = r#"
fn sum(n: i32) -> i32 {
    if n == 0 { 0 } else { n + sum(n - 1) }
}

fn main() {
    let r = std::sync::catch_panic(|| sum(4));
    let it = gen {
        yield 1;
        yield 2;
        yield sum(3);
    };
    println("{r:?} {it.collect::<Vec<i32>>():?}");
}
"#;

/// This also passes with `AHOM_WORKERS=1`, which lets one thread run all tasks but the first.
#[test]
fn many_tasks_can_wait() {
    if !OWN_CODE {
        return;
    }
    let sources = [(0, MANY_SLEEP), (1, MANY_TALK), (2, MANY_TURNS), (3, FIRST_LENDS)];
    let check = |target: &str, got: Vec<Outcome>| {
        let all = ["in time\n", "done\n", "done\n", "Ok(10) [1, 2, 6]\n"];
        assert_eq!(got.len(), all.len());
        for (got, wanted) in got.iter().zip(all) {
            assert_eq!(*got, (wanted.to_string(), 0, String::new()), "{target}");
        }
    };
    let make = |target| (own_objects(&sources, target, false), own_runtime(true, target));
    let (objects, runtime) = make(OWN);
    check(OWN, run_all(&objects, Some(&runtime)));
    for target in ["x86_64-macos", "arm64-linux", "x86_64-linux", "x86_64-windows"] {
        if !RUNS_OTHERS
            || target.starts_with("x86") && !has_rosetta()
            || !target.contains("macos") && linker().is_none()
        {
            println!("{target} was left out, because something for it is missing");
            continue;
        }
        let (objects, runtime) = make(target);
        check(target, run_all_for(target, &objects, &runtime));
    }
}

/// The compiler in Ahom makes itself. What comes out makes exactly the same once more.
#[test]
fn the_compiler_makes_itself() {
    if !OWN_CODE {
        return;
    }
    let f = Folder::new("itself");
    std::fs::write(f.0.join("rt.o"), own_runtime(false, OWN)).unwrap();
    let make = |with: &Path, to: &str| {
        std::fs::create_dir(f.0.join(to)).unwrap();
        // The name of the file is a part of what the linker writes.
        let out = f.0.join(to).join(format!("ahomc{}", std::env::consts::EXE_SUFFIX));
        let ran = Command::new(with)
            .args(["build", "compiler/src/main.ah", "-o", out.to_str().unwrap()])
            .env("AHOM_RT", f.0.join("rt.o"))
            .env("AHOM_STD", "library")
            .current_dir(root())
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&ran.stderr), "");
        (std::fs::read(&out).unwrap(), out)
    };
    let (first, exe) = make(ahomc(), "first");
    let (second, _) = make(&exe, "second");
    assert!(first == second, "the compiler makes something else when it made itself");
}

/// Programs with windows use a library in Ahom, which draws this picture.
#[test]
fn windows_need_no_rust() {
    if !RUNS_OTHERS {
        return;
    }
    let f = Folder::new("windows");
    std::fs::write(f.0.join("rt.o"), own_runtime(false, OWN)).unwrap();
    let source = r#"
        use std::ui::{self, Color, View, Window};

        fn view(_s: &u32, v: &mut View<u32>) {
            v.title("MMMMMMMM");
            v.button("Go", 1).fill(Color::rgb(200, 40, 80));
            v.card(|v| {
                v.text("In a card");
            });
        }

        fn main() {
            let w = Window::new("Test").size(200.0, 160.0);
            println("{ui::save_picture("out.bmp", &w, 2.0, &0, view)}");
        }
    "#;
    f.write("main.ah", source);
    let run = |exe: &Path, args: &[&str]| {
        let ran = Command::new(exe)
            .args(args)
            .env("AHOM_STD", root().canonicalize().unwrap().join("library"))
            .env("AHOM_RT", f.0.join("rt.o"))
            .env("AHOM_UI", f.0.join("ui.o"))
            .current_dir(&f.0)
            .output()
            .unwrap();
        assert_eq!(String::from_utf8_lossy(&ran.stderr), "");
        String::from_utf8(ran.stdout).unwrap()
    };
    let library = root().canonicalize().unwrap().join("compiler/ui/macos/main.ah");
    run(ahomc(), &["dev", "library", library.to_str().unwrap(), "ui.o"]);
    run(ahomc(), &["build", "main.ah", "-o", "window"]);
    assert_eq!(run(&f.0.join("window"), &[]), "true\n");

    let bytes = std::fs::read(f.0.join("out.bmp")).unwrap();
    let number = |at: usize| i32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
    assert_eq!((number(18), number(22)), (400, -320));
    let start = number(10) as usize;
    let pixel = |x: usize, y: usize| {
        let at = start + (y * 400 + x) * 4;
        [bytes[at + 2], bytes[at + 1], bytes[at]]
    };
    let back = [246, 247, 249];
    assert_eq!([pixel(2, 2), pixel(397, 317)], [back, back]);
    // How many pixels of some rows look like this.
    let count = |rows: std::ops::Range<usize>, look: &dyn Fn([u8; 3]) -> bool| {
        rows.flat_map(|y| (0..400).map(move |x| (x, y))).filter(|p| look(pixel(p.0, p.1))).count()
    };
    let dark = count(0..90, &|p| p.iter().all(|c| *c < 80));
    assert!((1000..6000).contains(&dark), "the title has {dark} dark pixels");
    let red = count(0..320, &|p| p == [200, 40, 80]);
    assert!((3000..12000).contains(&red), "the button has {red} pixels");
    let white = count(170..320, &|p| p == [255, 255, 255]);
    assert!(white > 10000, "the card has {white} pixels");
}

fn runnable() -> Vec<Case> {
    programs(&["run", "status", "panic"])
}

fn programs(kinds: &[&str]) -> Vec<Case> {
    let only = std::env::var("AHOM_CASE").unwrap_or_default();
    let mut all = all_cases();
    all.retain(|c| kinds.contains(&c.kind.split(' ').next().unwrap()) && c.name.contains(&only));
    // The interpreter cannot run these, and a change could make them do anything.
    all.retain(|c| {
        ![
            "unsafe",
            "size_of",
            "impl Drop",
            "std::",
            "scope {",
            "race {",
            "swap(&mut",
            "rotate_left(2)",
        ]
        .iter()
        .any(|w| c.source.contains(w))
    });
    all
}

/// Native programs do the same as interpreted ones, down to the last message.
#[test]
fn native_programs_behave_the_same() {
    let mut all: Vec<_> = runnable().into_iter().map(|c| (c.name, c.source)).collect();
    // Longer programs, for what is hard to get right in native code.
    for f in std::fs::read_dir(root().join("tests/native")).unwrap() {
        let path = f.unwrap().path();
        all.push((path.display().to_string(), std::fs::read_to_string(path).unwrap()));
    }
    assert_eq!(compare(&all, None, false), all.len());
    // What a debugger needs changes the code, but not what it does.
    if cfg!(not(windows)) {
        assert_eq!(compare(&all, None, true), all.len());
    }
}

const DEBUGGED: &str = r#"struct Point { x: i32, name: String }

fn sum(p: &Point, more: i32) -> i32 {
    let twice = more * 2;
    p.x + twice
}

fn main() {
    let p = Point { x: 40, name: "corner".to_string() };
    let xs = Vec::from([5, 6]);
    println("{sum(&p, 1)} {xs.len()}");
}
"#;

/// Waits for a program, but not longer than a minute.
fn within_a_minute(c: &mut Command) -> String {
    let f = temp_file();
    let to = std::fs::File::create(&f).unwrap();
    let mut child =
        c.stdin(Stdio::null()).stdout(to.try_clone().unwrap()).stderr(to).spawn().unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(60) {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("{c:?} does not end: {}", std::fs::read_to_string(&f).unwrap());
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let text = String::from_utf8_lossy(&std::fs::read(&f).unwrap()).into_owned();
    let _ = std::fs::remove_file(&f);
    text
}

/// Whether `lldb` may look at programs. If not, it would ask somebody for a password.
fn may_debug() -> bool {
    let status = Command::new("DevToolsSecurity").arg("-status").output();
    cfg!(target_os = "macos")
        && status.is_ok_and(|s| String::from_utf8_lossy(&s.stdout).contains("enabled"))
        && Command::new("lldb").arg("--version").output().is_ok()
}

/// A debugger stops at lines of the program `d` and shows variables. Says whether there is one.
/// `AHOM_GDB` insists on `gdb`.
fn debug(dir: &Path) -> bool {
    let must = std::env::var_os("AHOM_GDB").is_some();
    let gdb = must || Command::new("gdb").arg("--version").output().is_ok();
    let (mut c, commands, wanted): (_, &[&str], _) = if gdb {
        let mut c = Command::new("gdb");
        c.args(["-batch", "-nx", "d"]);
        let commands = &[
            "break d.ah:5",
            "run",
            "print twice",
            "print p->x",
            "print p->name.len",
            "up",
            "print xs.len",
        ];
        (c, commands, ["d.ah:5", "$1 = 2\n", "$2 = 40\n", "$3 = 6\n", "$4 = 2\n"])
    } else if may_debug() {
        let mut c = Command::new("lldb");
        c.args(["-b", "-x", "d"]);
        let commands = &[
            "breakpoint set -f d.ah -l 5",
            "run",
            "frame variable twice p->x p->name.len",
            "up",
            "frame variable xs.len",
        ];
        (c, commands, ["d.ah:5", "twice = 2\n", "p->x = 40\n", "p->name.len = 6\n", "xs.len = 2\n"])
    } else {
        return false;
    };
    for one in commands {
        c.args([if gdb { "-ex" } else { "-o" }, one]);
    }
    let text = within_a_minute(c.current_dir(dir));
    for line in wanted {
        assert!(text.contains(line), "`{line}` in {text}");
    }
    true
}

#[test]
fn a_debugger_understands_programs() {
    if cfg!(windows) {
        return;
    }
    let f = Folder::new("debug");
    f.write("d.ah", DEBUGGED);
    let (status, _, err) = f.ahom(&["build", "--debug", "d.ah", "-o", "d"]);
    assert_eq!(status, 0, "{err}");
    if !debug(&f.0) {
        println!("there is no debugger here");
    }
}

/// The compiler in Ahom tells debuggers the same.
#[test]
fn a_debugger_understands_programs_without_rust() {
    if cfg!(windows) {
        return;
    }
    let f = Folder::new("debug-own");
    f.write("d.ah", DEBUGGED);
    let (processor, system) = (std::env::consts::ARCH, std::env::consts::OS);
    let target = format!("{}-{system}", processor.replace("aarch64", "arm64"));
    std::fs::write(f.0.join("rt.o"), own_runtime(false, &target)).unwrap();
    let ran = Command::new(ahomc())
        .args(["build", "--debug", "d.ah", "-o", "d"])
        .env("AHOM_STD", root().canonicalize().unwrap().join("library"))
        .env("AHOM_RT", f.0.join("rt.o"))
        .current_dir(&f.0)
        .output()
        .unwrap();
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
    let ran = Command::new(f.0.join("d")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "42 2\n");
    if !debug(&f.0) {
        println!("there is no debugger here");
    }
    let has_tool = Command::new("xcrun").args(["--find", "dwarfdump"]).output();
    if !has_tool.is_ok_and(|t| t.status.success()) {
        return;
    }
    let dump = |args: &[&str]| {
        let ran = Command::new("xcrun").arg("dwarfdump").args(args).current_dir(&f.0).output();
        let ran = ran.unwrap();
        let text = String::from_utf8_lossy(&ran.stdout).into_owned();
        assert!(ran.status.success(), "{text}");
        text
    };
    assert!(dump(&["--verify", "d.dSYM"]).contains("No errors."));
    // Both compilers know the same functions, variables and types, in some order.
    let (status, _, err) = f.ahom(&["build", "--debug", "d.ah", "-o", "theirs"]);
    assert_eq!(status, 0, "{err}");
    let known = |program: &str| {
        let text = dump(&["--debug-info", program]);
        // The runtime in Rust comes after the program.
        let mut entries: Vec<String> = (text.split("Compile Unit:").nth(1).unwrap())
            .split("\n\n")
            .skip(2)
            .map(|entry| {
                let kept = |l: &&str| {
                    ["TAG", "name", "byte_size", "encoding", "decl_line", "member", "AT_type"]
                        .iter()
                        .any(|w| l.contains(w))
                };
                // Places in the file differ.
                let words = entry.lines().filter(kept).flat_map(|l| l.split_whitespace());
                words.filter(|w| !w.contains("0x")).collect::<Vec<_>>().join(" ")
            })
            .collect();
        entries.sort();
        entries
    };
    let ours = known("d.dSYM");
    assert!(ours.len() > 20, "{ours:?}");
    assert_eq!(ours, known("theirs.dSYM"));
    let lines = |program: &str| {
        let text = dump(&["--debug-line", program]);
        let table = text.split("debug_line[").nth(1).unwrap().to_string();
        let rows = table.lines().filter(|l| l.ends_with("is_stmt") || l.contains("is_stmt "));
        rows.filter_map(|l| l.split_whitespace().nth(1)).map(String::from).collect::<BTreeSet<_>>()
    };
    assert_eq!(lines("d.dSYM"), lines("theirs.dSYM"));
}

/// So do programs that were changed, as long as they still make sense.
#[test]
fn changed_programs_behave_the_same() {
    let rounds = std::env::var("AHOM_NATIVE_ROUNDS").map_or(4, |n| n.parse().unwrap());
    let mut random = random(std::env::var("AHOM_SEED").map_or(0, |n| n.parse().unwrap()));
    let mut all = Vec::new();
    for case in runnable() {
        for _ in 0..rounds {
            let kind = 4 + random(3);
            let text = damage(&case.source, kind, &mut random);
            if text.trim_end() != case.source.trim_end() {
                all.push((case.name.clone(), text));
            }
        }
    }
    let ran = compare(&all, Some(5000), false);
    println!("{ran} of {} programs ran", all.len());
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
    cases_in("tests/spec")
}

/// Programs for rules that only the compiler in Ahom knows. `run` prints what follows `//=`, and
/// `proves TEXT` is what `ahom test` says
/// when it has the solver. `fails_tests TEXT` is for a `test` that fails, which `ahom build` does not
/// run.
fn own_cases() -> Vec<Case> {
    cases_in("tests/own")
}

fn judge_own(case: &Case, f: &Folder, runtime: &Path) -> Result<(), String> {
    let file = format!("{}.ah", case.name.replace('/', "-"));
    f.write(&file, &format!("{}\n", case.source.trim_end()));
    let (kind, text) = case.kind.split_once(' ').unwrap_or((&case.kind, ""));
    let z3 = ahom_verify::find();
    if kind == "proves" && z3.is_none() {
        return Ok(());
    }
    let ran = |args: &[&str]| {
        let mut c = Command::new(ahomc());
        c.args(args).current_dir(&f.0).env("AHOM_RT", runtime).env("AHOM_CACHE", &f.0);
        c.env("AHOM_STD", root().canonicalize().unwrap().join("library"));
        let out = c.output().unwrap();
        let text = [out.stdout, out.stderr].concat();
        (out.status.code().unwrap_or(-1), String::from_utf8(text).unwrap())
    };
    let (status, out) = ran(&["fmt", "--check", &file]);
    // Text with a mistake in its syntax has no layout.
    let has_layout = !case.kind.starts_with("error E0002");
    expect(status == 0 || !has_layout, format!("this is not in the standard layout: {out}"))?;
    let exe = f.0.join(format!("{file}.exe"));
    let build = ["build", &file, "-o", exe.to_str().unwrap()];
    let (status, out) = match kind {
        "panic" | "run" | "status" => ran(&["run", &file]),
        "error" => ran(&["check", &file]),
        _ => ran(&["test", &file]),
    };
    if kind == "run" {
        let shown: String = out.split_inclusive('\n').filter(|l| !l.starts_with("panic")).collect();
        if shown != case.output {
            return Err(format!("wanted\n{}but got\n{out}", case.output));
        }
    }
    let wanted = match kind {
        "passes" | "run" => 0,
        "panic" => 101,
        "status" => text.split(' ').next().unwrap().parse().unwrap(),
        "proves" => i32::from(out.contains("FAILED")),
        _ => 1,
    };
    let (code, text) = if kind == "status" {
        ("", text.split_once(' ').unwrap().1)
    } else if kind == "error" {
        text.split_once(' ').unwrap()
    } else {
        ("", text)
    };
    let fits = status == wanted && out.contains(text) && out.contains(code);
    expect(fits, format!("wanted {} but got {status}:\n{out}", case.kind))?;
    if ["passes", "fails"].contains(&kind) {
        let (status, out) = ran(&build);
        expect(status == wanted && exe.exists() == (wanted == 0), format!("build: {out}"))?;
        expect(out.contains(text), format!("build: {out}"))?;
    }
    Ok(())
}

#[test]
fn rules_of_the_compiler_in_ahom_hold() {
    if !OWN_CODE {
        return;
    }
    let f = Folder::new("own-rules");
    let runtime = f.0.join("rt.o");
    std::fs::write(&runtime, own_runtime(false, OWN)).unwrap();
    let all = own_cases();
    assert!(!all.is_empty());
    let results = each(all.len(), |i| judge_own(&all[i], &f, &runtime));
    let failed: Vec<String> = all
        .iter()
        .zip(results)
        .filter_map(|(c, r)| r.err().map(|e| format!("--- {}\n{e}", c.name)))
        .collect();
    assert!(failed.is_empty(), "{} of {} failed\n{}", failed.len(), all.len(), failed.join("\n"));
}

fn cases_in(folder: &str) -> Vec<Case> {
    let mut files: Vec<PathBuf> =
        std::fs::read_dir(root().join(folder)).unwrap().map(|e| e.unwrap().path()).collect();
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
    let all = all_cases();
    assert!(all.len() > 100, "the cases are found");
    let results = each(all.len(), |i| judge(&all[i]));
    let failed: Vec<String> = all
        .iter()
        .zip(results)
        .filter_map(|(c, r)| r.err().map(|e| format!("--- {}\n{e}", c.name)))
        .collect();
    assert!(failed.is_empty(), "{} of {} failed\n{}", failed.len(), all.len(), failed.join("\n"));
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
        .chain(own_cases().iter().map(|c| c.name.split('/').next().unwrap().to_string()))
        .chain(
            ["mod.file", "mod.package", "mod.warehouse", "mod.rights", "mod.api"].map(String::from),
        )
        .filter(|n| n != "later")
        .collect();
    assert_eq!(now, tested);
}

/// The program that is tested. `AHOM_TOOL` can name another one, such as that in Ahom.
fn tool() -> Command {
    let own = env!("CARGO_BIN_EXE_ahom").to_string();
    Command::new(std::env::var("AHOM_TOOL").unwrap_or(own))
}

fn ahom(args: &[&str]) -> (i32, String, String) {
    let out = tool().args(args).current_dir(root()).output().unwrap();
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

/// A folder that goes away with its value.
struct Folder(PathBuf);

impl Folder {
    fn new(name: &str) -> Folder {
        let dir = std::env::temp_dir().join(format!("ahom-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        Folder(ahom_syntax::package::real(&dir).unwrap())
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }

    fn ahom(&self, args: &[&str]) -> (i32, String, String) {
        let mut ahom = tool();
        ahom.args(args).current_dir(&self.0).env("AHOM_CACHE", self.0.join("cache"));
        let out = ahom.output().unwrap();
        let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
        (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
    }

    fn git(&self, args: &[&str]) {
        let mut git = Command::new("git");
        git.arg("-C").arg(self.0.join("far")).args(["-c", "user.name=a", "-c", "user.email=a@b.c"]);
        let out = git.args(["-c", "commit.gpgsign=false"]).args(args).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn package(name: &str, uses: &str) -> String {
    format!("[package]\nname = \"{name}\"\n\n[dependencies]\n{uses}\n")
}

#[test]
fn packages_use_each_other() {
    let f = Folder::new("packages");
    f.write("app/ahom.toml", &package("app", "near = { path = \"../near\" } # beside this one"));
    let main = "use near::{Pair, twice};\n\nfn main() {\n    let p = Pair::new(twice(2), 3);\n    \
                println(\"{p.sum()} {::near::twice(1)} {app::name()} {near::deep()}\");\n}\n";
    f.write("app/src/main.ah", main);
    f.write("app/src/lib.ah", "pub fn name() -> i32 { near::twice(5) }\ntest \"own\" {}\n");
    f.write("near/ahom.toml", &package("near", "deep = { path = \"../deep\" }"));
    let near = "mod pair;\npub use pair::Pair;\n/// Twice as much.\npub fn twice(x: i32) -> i32 { x * 2 }\n\
                pub fn deep() -> i32 { deep::seven() }\nfn hidden() {}\ntest \"not of app\" {}\n";
    f.write("near/src/lib.ah", near);
    let pair = "pub struct Pair { a: i32, b: i32 }\nimpl Pair {\n    pub fn new(a: i32, b: i32) -> \
                Pair { Pair { a, b } }\n    pub fn sum(&self) -> i32 { crate::twice(self.a) + self.b \
                }\n}\n";
    f.write("near/src/pair.ah", pair);
    f.write("deep/ahom.toml", &package("deep", ""));
    f.write("deep/src/lib.ah", "pub fn seven() -> i32 { 7 }\n");
    let ok = |out: &str| (0, out.to_string(), String::new());
    assert_eq!(f.ahom(&["run", "app"]), ok("11 2 10 7\n"));
    assert_eq!(f.ahom(&["test", "app"]), ok("1 passed, 0 failed\n"));
    assert_eq!(f.ahom(&["test", "near"]), ok("1 passed, 0 failed\n"));

    let fails = |args: &[&str], texts: &[&str]| {
        let (status, _, err) = f.ahom(args);
        assert_eq!(status, 1, "{err}");
        for t in texts {
            assert!(err.contains(t), "`{t}` in {err}");
        }
    };
    f.write("app/src/main.ah", "fn main() { deep::seven(); }");
    fails(&["check", "app"], &["E0101", "deep"]);
    f.write("app/src/main.ah", "fn main() { near::hidden(); }");
    fails(&["check", "app"], &["`hidden` is private"]);

    let unsafe_code = "pub fn seven() -> i32 {\n    let x = 7;\n    let p = &x as *const i32;\n    \
                       unsafe { *p }\n}\n";
    f.write("deep/src/lib.ah", unsafe_code);
    f.write("app/src/main.ah", main);
    fails(&["run", "app"], &["E0013", "the package `deep` has unsafe code"]);
    let allow = "near = { path = \"../near\", allow = [\"unsafe\"] }";
    f.write("app/ahom.toml", &package("app", allow));
    // Its own manifest does not give it on.
    fails(&["run", "app"], &["E0013"]);
    f.write(
        "near/ahom.toml",
        &package("near", "deep = { path = \"../deep\", allow = [\"unsafe\"] }"),
    );
    assert_eq!(f.ahom(&["run", "app"]), ok("11 2 10 7\n"));
    f.write("app/ahom.toml", &package("app", "near = { path = \"../near\" }"));
    fails(&["run", "app"], &["E0013"]);

    let host = "use std::fs::Files;\npub fn seven() -> i32 { provide { Files::host() } { 7 } }\n";
    f.write("deep/src/lib.ah", host);
    fails(&["run", "app"], &["E0013", "reaches the system by itself", "allow = [\"system\"]"]);

    for (manifest, text) in [
        ("name = \"a\"", "belongs under `[package]`"),
        ("[package]\nname = \"A b\"", "small letters"),
        ("[package]\nname = \"a\"\nedition = \"9\"", "only knows edition 1"),
        ("[package]\nname = \"a\"\n[dependencies]\nb = \"1.0\"", "a dependency is"),
        ("[package]\nname = \"a\"\n[dependencies]\nb = { path = \"../gone\" }", "no folder"),
        (
            "[package]\nname = \"a\"\n[dependencies]\nb = { git = \"ext::sh\", rev = \"1\" }",
            "address",
        ),
        (
            "[package]\nname = \"a\"\n[dependencies]\nb = { git = \"https://a\", rev = \"--x\" }",
            "not a tag",
        ),
    ] {
        f.write("app/ahom.toml", manifest);
        fails(&["check", "app"], &[text, "ahom.toml"]);
    }
}

#[test]
fn a_public_api_stays_as_it_was() {
    let f = Folder::new("api");
    let manifest = |v: &str| {
        f.write("ahom.toml", &format!("[package]\nname = \"shop\"\nversion = \"{v}\"\n"));
    };
    manifest("1.0.0");
    let old = "//! Prices.\n\nmod money;\npub use money::Cents;\n\n/// What `n` of them cost, if n < 9.\n\
               pub fn total<T: Clone>(\n    price: Cents, // for one\n    mut n: i64,\n) -> Cents\n    \
               requires n >= 0\n{\n    Cents::new(price.get() * n)\n}\nfn hidden() {}\n";
    let money = "#[derive(Copy, Clone)]\npub struct Cents { n: i64 }\nimpl Cents {\n    \
                 pub fn new(n: i64) -> Cents { Cents { n } }\n    \
                 pub fn get(&self) -> i64 { self.n }\n    fn own(&self) {}\n}\n\
                 impl Display for Cents {\n    \
                 fn to_string(&self) -> String { \"c\".to_string() }\n}\n";
    f.write("src/lib.ah", old);
    f.write("src/money.ah", money);
    let (status, _, err) = f.ahom(&["api"]);
    assert_eq!(status, 0, "{err}");
    let text = std::fs::read_to_string(f.0.join("api.txt")).unwrap();
    for line in [
        "version 1.0.0\n",
        "\nfn total<T: Clone>(price: Cents, n: i64) -> Cents\n    requires n >= 0\n",
        "\nfn Cents::new(n: i64) -> Cents\n",
        "\nstruct Cents\n    derive Copy\n    derive Clone\n    private fields\n",
        "\nimpl Display for Cents\n",
    ] {
        assert!(text.contains(line), "`{line}` in {text}");
    }
    assert!(!text.contains("hidden") && !text.contains("own"), "{text}");
    assert_eq!(f.ahom(&["api", "check"]).0, 0);

    f.write("src/lib.ah", &old.replace("    requires n >= 0\n", "    ensures true\n"));
    let (status, out, _) = f.ahom(&["api", "check"]);
    assert!(status == 0 && out.ends_with("nothing breaks, 2 other changes\n"), "{out}");
    f.write("src/lib.ah", &old.replace("n >= 0", "n > 0"));
    let (status, out, _) = f.ahom(&["api", "check"]);
    assert!(status == 1 && out.contains("BREAKS added to fn total"), "{out}");
    manifest("1.1.0");
    assert_eq!(f.ahom(&["api", "check"]).0, 1);
    manifest("2.0.0");
    assert_eq!(f.ahom(&["api", "check"]).0, 0);

    assert_eq!(f.ahom(&["doc"]).0, 0);
    let page = std::fs::read_to_string(f.0.join("shop.html")).unwrap();
    for part in
        ["<p>Prices.</p>", "What <code>n</code> of them cost, if n &lt; 9.", "Version 2.0.0"]
    {
        assert!(page.contains(part), "`{part}` in {page}");
    }
    assert_eq!(f.ahom(&["doc", "--std"]).0, 0);
    let page = std::fs::read_to_string(f.0.join("std.html")).unwrap();
    assert!(page.contains(">HashMap</a>"));
}

#[test]
fn packages_come_from_git() {
    let f = Folder::new("git");
    f.write("far/ahom.toml", &package("far", ""));
    f.write("far/src/lib.ah", "pub fn age() -> i32 { 1 }\n");
    f.git(&["init", "-q", "-b", "main"]);
    f.git(&["add", "-A"]);
    f.git(&["commit", "-qm", "one"]);
    let far = f.0.join("far").display().to_string().replace('\\', "/");
    let far = far.trim_start_matches('/');
    let from = format!("far = {{ git = \"file:///{far}\", rev = \"main\" }}");
    f.write("app/ahom.toml", &package("app", &from));
    f.write("app/src/main.ah", "fn main() { println(\"{far::age()}\"); }\n");
    let run = || f.ahom(&["run", "app"]);
    let (status, out, err) = run();
    assert_eq!((status, out.as_str()), (0, "1\n"), "{err}");
    assert!(err.starts_with("fetching "), "{err}");
    assert_eq!(run(), (0, "1\n".into(), String::new()));

    // A newer commit changes nothing until it is asked for, not even without the kept files.
    f.write("far/src/lib.ah", "pub fn age() -> i32 { 2 }\n");
    f.git(&["commit", "-qam", "two"]);
    assert_eq!(run().1, "1\n");
    std::fs::remove_dir_all(f.0.join("cache")).unwrap();
    let (_, out, err) = run();
    assert!(out == "1\n" || err.contains("another commit now"), "{out}{err}");
    let (status, _, err) = f.ahom(&["update", "app"]);
    assert_eq!(status, 0, "{err}");
    assert_eq!(run().1, "2\n");
}

/// Packages with versions, which only the compiler in Ahom knows, from a folder that is a warehouse.
#[test]
fn packages_come_from_a_warehouse() {
    let f = Folder::new("warehouse");
    f.write("ware/readme", "");
    let named = |name: &str| f.0.join(format!("{name}{}", std::env::consts::EXE_SUFFIX));
    let (ahom, awm) = (named("ahom"), named("awm"));
    std::fs::copy(ahomc(), &ahom).unwrap();
    std::fs::hard_link(&ahom, &awm).unwrap();
    std::fs::write(f.0.join("rt.o"), own_runtime(false, OWN)).unwrap();
    let call = |program: &Path, dir: &str, ware: &str, args: &[&str]| {
        let mut c = Command::new(program);
        c.args(args).current_dir(f.0.join(dir)).env("AHOM_STD", library_of_both());
        c.env("AHOM_RT", f.0.join("rt.o"))
            .env("AHOM_HOME", f.0.join("home"))
            .env("AHOM_CACHE", f.0.join("cache"));
        c.env("AHOM_WAREHOUSE", if ware.is_empty() { ware.into() } else { f.0.join(ware) });
        let out = c.stdin(Stdio::null()).output().unwrap();
        let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
        (out.status.code().unwrap(), text(out.stdout), text(out.stderr))
    };
    let fine = |program: &Path, dir: &str, args: &[&str]| {
        let (status, out, err) = call(program, dir, "ware", args);
        assert_eq!(status, 0, "{args:?}: {out}{err}");
        out
    };
    let fails = |program: &Path, dir: &str, ware: &str, args: &[&str], text: &str| {
        let (status, out, err) = call(program, dir, ware, args);
        assert!(status != 0 && err.contains(text), "{args:?}: `{text}` in {out}{err}");
    };
    let library = |name: &str, version: &str, more: &str, uses: &str, code: &str| {
        let head = "about = \"For a test.\"\nlicense = \"MIT\"";
        let of = format!("name = \"{name}\"\nversion = \"{version}\"\n{head}\n{more}");
        let text = format!("[package]\n{of}\n[dependencies]\n{uses}\n");
        f.write(&format!("{name}/ahom.toml"), &text);
        f.write(&format!("{name}/src/lib.ah"), code);
    };
    let one = "pub struct Rect { pub w: i32 }\npub fn rect(w: i32) -> Rect { Rect { w } }\n";
    library("shapes", "1.2.0", "", "", one);
    f.write("shapes/a.pem", "secret");
    f.write("shapes/notes.txt", "-----BEGIN PRIVATE KEY-----");
    f.write("shapes/.env", "secret");
    f.write("shapes/target/made", "");
    let shown = fine(&awm, ".", &["publish", "shapes", "--dry-run"]);
    assert!(shown.contains(": 2 files") && shown.ends_with("nothing was published\n"), "{shown}");
    assert!(shown.contains("a secret: a.pem") && shown.contains("a secret: notes.txt"), "{shown}");
    assert!(!f.0.join("ware/index").exists());
    fine(&awm, ".", &["publish", "shapes"]);
    fails(&awm, ".", "ware", &["publish", "shapes"], "a version never changes");

    // A change that breaks others needs another number.
    library("shapes", "1.4.0", "", "", "pub struct Rect { pub w: i32 }\n");
    fails(&awm, ".", "ware", &["publish", "shapes"], "1.4.0 after 1.2.0 does not say so");
    library("shapes", "1.4.0", "", "", &format!("{one}pub fn four() -> i32 {{ 4 }}\n"));
    fine(&awm, ".", &["publish", "shapes"]);
    library("shapes", "2.0.0", "", "", &one.replace("i32", "i64"));
    fine(&awm, ".", &["publish", "shapes"]);
    library("charts", "1.0.0", "", "shapes = \"1.4\"", "pub fn bars() -> i32 { shapes::four() }\n");
    fine(&awm, ".", &["publish", "charts"]);
    let raw = "pub fn read(x: &i32) -> i32 { let p = x as *const i32; unsafe { *p } }\n";
    library("raw", "0.1.0", "", "", raw);
    fails(&awm, ".", "ware", &["publish", "raw"], "what `asks` in the ahom.toml names");
    library("raw", "0.1.0", "asks = [\"unsafe\"]", "", raw);
    fine(&awm, ".", &["publish", "raw"]);
    library("near", "0.1.0", "", "shapes = { path = \"../shapes\" }", "");
    fails(&awm, ".", "ware", &["publish", "near"], "can only use others from there");

    // Each program has the versions that it asks for, and its lock file names them.
    let lock = |app: &str| {
        let text = std::fs::read_to_string(f.0.join(app).join("ahom.lock")).unwrap();
        let lines = text.lines().filter(|l| !l.starts_with('#'));
        lines.map(|l| l.rsplit_once(' ').unwrap().0.to_string()).collect::<Vec<_>>()
    };
    fine(&ahom, ".", &["new", "one"]);
    fine(&ahom, ".", &["new", "two"]);
    fine(&awm, "one", &["add", "shapes@1.2"]);
    fine(&awm, "two", &["add", "shapes"]);
    assert_eq!(
        (lock("one"), lock("two")),
        (vec!["shapes 1.2.0".into()], vec!["shapes 2.0.0".into()])
    );
    f.write("one/src/main.ah", "fn main() { println(\"{shapes::rect(3).w}\"); }\n");
    f.write("two/src/main.ah", "fn main() { println(\"{shapes::rect(1 << 40).w}\"); }\n");
    // What is here already needs no warehouse.
    assert_eq!(call(&ahom, "one", "", &["run"]), (0, "3\n".into(), String::new()));
    assert_eq!(call(&ahom, "two", "", &["run"]), (0, "1099511627776\n".into(), String::new()));

    // The lowest version that is enough for all, and two that do not fit next to each other.
    let shown = fine(&awm, "two", &["add", "charts"]);
    assert!(shown.contains("shapes is there as 2.0.0 and 1.4.0"), "{shown}");
    let tree = "two 0.1.0\n  shapes 2.0.0\n  charts 1.0.0\n    shapes 1.4.0\n";
    assert!(fine(&awm, "two", &["tree"]).starts_with(tree));
    fine(&awm, "one", &["add", "charts"]);
    assert_eq!(lock("one"), ["charts 1.0.0", "shapes 1.4.0"]);
    fine(&awm, "one", &["remove", "charts"]);
    assert_eq!(lock("one"), ["shapes 1.4.0"]);

    // Types of two versions are two types, and the message says which.
    f.write(
        "charts/src/lib.ah",
        "pub fn bars() -> i32 { 4 }\npub fn show(r: shapes::Rect) -> i32 { r.w }\n",
    );
    let text = std::fs::read_to_string(f.0.join("charts/ahom.toml")).unwrap();
    f.write("charts/ahom.toml", &text.replace("1.0.0", "1.1.0"));
    fine(&awm, ".", &["publish", "charts"]);
    fine(&awm, "two", &["update"]);
    let kept = std::fs::read_to_string(f.0.join("two/src/main.ah")).unwrap();
    f.write("two/src/main.ah", "fn main() { charts::show(shapes::rect(1)); }\n");
    let text = "one of shapes 1.4.0, used by charts, and one of shapes 2.0.0, used by this program";
    fails(&ahom, "two", "ware", &["check"], text);
    f.write("two/src/main.ah", &kept);

    // Nothing is allowed without a yes, and then everything stays as it was.
    let manifest = || std::fs::read_to_string(f.0.join("one/ahom.toml")).unwrap();
    let before = manifest();
    fails(&awm, "one", "ware", &["add", "raw"], "raw was not added");
    assert_eq!((manifest(), lock("one")), (before, vec!["shapes 1.4.0".to_string()]));
    fine(&awm, "one", &["add", "raw", "--allow", "unsafe"]);
    assert!(manifest().contains("raw = { version = \"0.1.0\", allow = [\"unsafe\"] }"));
    fine(&awm, "one", &["remove", "raw"]);

    // A newer version comes only when it is asked for.
    library("shapes", "1.5.0", "", "", &format!("{one}pub fn four() -> i32 {{ 5 }}\n"));
    fine(&awm, ".", &["publish", "shapes"]);
    fine(&ahom, "one", &["run"]);
    assert_eq!(lock("one"), ["shapes 1.4.0"]);
    let shown = fine(&awm, "one", &["update"]);
    assert!(shown.starts_with("shapes 1.4.0 is 1.5.0 now\nthere is shapes 2.0.0 too"), "{shown}");
    assert_eq!(lock("one"), ["shapes 1.5.0"]);

    // What changed on the way is refused, and leaves nothing behind.
    let index = std::fs::read_to_string(f.0.join("ware/index/shapes")).unwrap();
    let sum = index.lines().last().unwrap().split(' ').nth(1).unwrap().to_string();
    let archive = f.0.join(format!("ware/archives/{sum}.tar.gz"));
    let kept = std::fs::read(&archive).unwrap();
    let mut other = kept.clone();
    other[20] ^= 1;
    std::fs::write(&archive, other).unwrap();
    remove_read_only(&f.0.join("home/warehouse/shapes/2.0.0"));
    fails(&ahom, "two", "ware", &["run"], "is not the one that was published");
    assert!(!f.0.join("home/warehouse/shapes/2.0.0").exists());
    std::fs::write(&archive, kept).unwrap();
    // Not even the warehouse can put something else in the place of a version.
    let changed = index.replace(&sum, &"0".repeat(64));
    std::fs::write(f.0.join("ware/index/shapes"), changed).unwrap();
    fails(&ahom, "two", "ware", &["run"], "is not the one that the lock file names");
    std::fs::write(f.0.join("ware/index/shapes"), index).unwrap();
    // Several programs can fetch the same at the same time.
    let ran = each(4, |_| call(&ahom, "two", "ware", &["run"]));
    assert!(ran.iter().all(|r| r.0 == 0 && r.1 == "1099511627776\n"), "{ran:?}");
    let left = std::fs::read_dir(f.0.join("home/warehouse/shapes")).unwrap();
    assert!(left.into_iter().all(|e| !e.unwrap().file_name().to_string_lossy().starts_with('.')));
    fails(&awm, "one", "", &["add", "charts"], "there is no public warehouse yet");
    // Windows does not remove what is read-only.
    remove_read_only(&f.0.join("home"));
}

/// Removes a folder in which files are read-only.
fn remove_read_only(dir: &Path) {
    for e in std::fs::read_dir(dir).unwrap().map(|e| e.unwrap()) {
        let mut rights = e.metadata().unwrap().permissions();
        if e.path().is_dir() {
            remove_read_only(&e.path());
        } else {
            #[allow(clippy::permissions_set_readonly_false)]
            rights.set_readonly(false);
            std::fs::set_permissions(e.path(), rights).unwrap();
            std::fs::remove_file(e.path()).unwrap();
        }
    }
    std::fs::remove_dir(dir).unwrap();
}

/// Tokens or a syntax tree without what only the compiler in Ahom has: attributes on parameters,
/// paths that belong to another module, formats, and patterns such as `1..`.
fn known_to_both(tree: &str) -> String {
    // Only one of them has the versions of packages.
    let mut parts = tree.split(", version: \"");
    let mut out = parts.next().unwrap_or_default().to_string();
    out.extend(parts.map(|p| p.split_once('"').map_or(p, |x| x.1)));
    out.replace(", within: None", "")
        .replace(", attrs: []", "")
        .replace(", form: None", "")
        .replace(", is_gen: false", "")
        .replace("lo: Some(PatLit", "lo: PatLit")
        .replace("hi: Some(PatLit", "hi: PatLit")
        .replace(" }), hi: PatLit", " }, hi: PatLit")
        .replace(" }), inclusive: ", " }, inclusive: ")
}

/// The compiler in Ahom has to read modules and packages like this one does.
#[test]
fn both_loaders_agree() {
    let f = Folder::new("loaders");
    let exe = ahomc();
    let agree = |path: &Path, lock: Option<&Path>| {
        let run = || {
            let mut c = Command::new(&exe);
            c.args(["dev", "load"]).arg(path).env("AHOM_CACHE", f.0.join("cache"));
            let out = c.output().unwrap();
            assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
            String::from_utf8(out.stdout).unwrap()
        };
        let theirs = run();
        if let Some(l) = lock {
            assert!(l.exists(), "nothing was fetched: {theirs}");
        }
        // What it fetched and noted is all that the other one gets.
        let noted = lock.map(|l| std::fs::read_to_string(l).unwrap());
        if lock.is_some() {
            let (status, _, err) = f.ahom(&["check", path.to_str().unwrap()]);
            assert_eq!((status, err.as_str()), (0, ""));
        }
        assert_eq!(noted, lock.map(|l| std::fs::read_to_string(l).unwrap()));
        let read = |p: &Path| std::fs::read_to_string(p);
        let ours = match lock {
            // The cache is a variable of the process, which other tests share.
            Some(_) => return assert!(theirs.contains("may_system: false"), "{theirs}"),
            None => ahom_syntax::loader::load_with(path, &read).unwrap(),
        };
        let mut text = format!("{:?}\n", ours.root);
        text.extend(ours.diags.iter().map(|d| d.render(&ours.map)));
        assert!(known_to_both(&theirs) == known_to_both(&text), "{path:?}: {theirs}\n{text}");
    };
    agree(&root().join("compiler/src/main.ah"), None);
    for dir in ["ok", "missing", "both"] {
        agree(&root().join(format!("tests/modules/{dir}/main.ah")), None);
    }

    f.write(
        "near/ahom.toml",
        &package("near", "deep = { path = \"../deep\", allow = [\"unsafe\"] }"),
    );
    f.write("near/src/lib.ah", "mod pair;\npub fn one() -> i32 { 1 }\n");
    f.write("near/src/pair.ah", "pub struct Pair {}\n");
    f.write("deep/ahom.toml", &package("deep", "near = { path = \"../near\" }"));
    f.write("deep/src/lib.ah", "pub fn seven() -> i32 { 7 }\n");
    f.write("empty/ahom.toml", &package("empty", ""));
    let app = f.0.join("app/src/main.ah");
    f.write("app/src/main.ah", "fn main() {}\n");
    f.write("app/src/lib.ah", "pub fn name() -> i32 { 1 }\n");
    let near = "near = { path = \"../near\", allow = [\"unsafe\", \"system\"] } # close";
    for uses in [
        near.to_string(),
        format!("{near}\n{near}"),
        "near = { path = \"../near\" }".into(),
        "empty = { path = \"../empty\" }".into(),
        "B = { path = \"..\" }".into(),
        "b = { path = \"../gone\" }".into(),
        "b = { path = \"../near\", rev = \"1\" }".into(),
        "b = { path = \"../near\", how = \"1\" }".into(),
        "b = { path = \"../near\", allow = [\"all\"] }".into(),
        "b = { git = \"ext::sh\", rev = \"1\" }".into(),
        "b = { git = \"https://a\", rev = \"--x\" }".into(),
        "b = { git = \"https://a\" }".into(),
        "b = { path = \"a\\n\" }".into(),
        "b = { path = \"a }".into(),
        "b = { path = \"a\" ".into(),
        "b = { allow = [\"é\" \"b\"] }".into(),
        "[other]".into(),
        "[package".into(),
        "= 1".into(),
    ] {
        f.write("app/ahom.toml", &package("app", &uses));
        agree(&app, None);
        agree(&f.0.join("app/src/lib.ah"), None);
    }
    for text in [
        "",
        "name = \"a\"",
        "[package]\nname = \"A b\"",
        "[package]\nname = \"fn\"",
        "[package]\nname = \"a\" x",
        "[package]\nname = \"a\"\nedition = \"9\"",
        "[package]\nname = \"a\"\nversion = \"1.2.3\"\nedition = \"1\"\n",
        "[package]\nname = [\"a\"]",
    ] {
        f.write("app/ahom.toml", text);
        agree(&app, None);
    }

    f.write("far/ahom.toml", &package("far", ""));
    f.write("far/src/lib.ah", "pub fn age() -> i32 { 1 }\n");
    f.git(&["init", "-q", "-b", "main"]);
    f.git(&["add", "-A"]);
    f.git(&["commit", "-qm", "one"]);
    let far = f.0.join("far").display().to_string().replace('\\', "/");
    let far = far.trim_start_matches('/');
    let from = format!("far = {{ git = \"file:///{far}\", rev = \"main\" }}");
    f.write("app/ahom.toml", &package("app", &from));
    f.write("app/src/main.ah", "fn main() { println(\"{far::age()}\"); }\n");
    agree(&app, Some(&f.0.join("app/ahom.lock")));
}

/// All programs of the specification, which get files in a folder, and the examples.
fn program_files(f: &Folder) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let all = |place: &str| {
        let all = std::fs::read_dir(root().join(place)).unwrap().map(|e| e.unwrap().path());
        let mut all: Vec<_> = all.filter(|p| p.extension().is_some_and(|e| e == "ah")).collect();
        all.sort();
        all
    };
    for path in all("tests/spec") {
        let name = path.file_stem().unwrap().to_str().unwrap();
        for c in cases(name, &std::fs::read_to_string(&path).unwrap()) {
            let name = format!("cases/{}.ah", c.name.replace('/', "-"));
            f.write(&name, &c.source);
            files.push(f.0.join(name));
        }
    }
    files.extend(all("examples"));
    assert!(files.len() > 500);
    files
}

/// Everything that came out of proofs, as `ahomc prove` prints it.
fn proof_text(path: &Path, z3: &Path, cache: &ahom_verify::Cache) -> String {
    let place = |s: &ahom_syntax::Span| format!("{}:{}-{}", s.file.0, s.lo, s.hi);
    let read = |p: &Path| std::fs::read_to_string(p);
    let mut l = ahom_syntax::loader::load_with(path, &read).unwrap();
    let mut out = format!("== {}\n", path.display());
    let mut diags = std::mem::take(&mut l.diags);
    if diags.is_empty() {
        let found = ahom_check::check_to_prove_all(&mut l.map, &l.root);
        diags = found.diags;
        if let Some(p) = found.program.filter(|p| !p.proofs.is_empty()) {
            let outcomes = ahom_verify::prove(&p, Some(z3), cache);
            for (proof, o) in p.proofs.iter().zip(outcomes.iter().flatten()) {
                let name = format!("{}<{}> {}", proof.name, proof.args, place(&proof.span));
                let problems = match o {
                    ahom_verify::Outcome::Proved => {
                        out += &format!("proved {name}\n");
                        continue;
                    }
                    ahom_verify::Outcome::Failed(problems) => problems,
                    ahom_verify::Outcome::Skipped(x) => {
                        out += &format!("skipped {name}: {} {}\n", place(&x.span), x.message);
                        continue;
                    }
                };
                out += &format!("failed {name}\n");
                for x in problems {
                    let unsure = if x.unsure { " (unsure)" } else { "" };
                    out += &format!("  {} {}{unsure}\n", place(&x.span), x.message);
                    for (at, text) in &x.notes {
                        let at = at.as_ref().map_or("-".into(), place);
                        out += &format!("    {at} {text}\n");
                    }
                    out.extend(x.values.iter().map(|(name, v)| format!("    {name} = {v}\n")));
                }
            }
            let r = ahom_verify::report(&p, outcomes, false);
            out += &format!("{} proved, {} failed, {} skipped\n", r.proved, r.failed, r.skipped);
            diags.extend(r.diags);
        }
    }
    out.extend(diags.iter().map(|d| d.render(&l.map)));
    out
}

/// The compiler in Ahom has to prove the same, with the same questions to the solver, and to say
/// the same about what it cannot prove.
#[test]
fn both_provers_agree() {
    // Programs in Ahom cannot talk to others on Windows yet.
    let Some(z3) = ahom_verify::find().filter(|_| !cfg!(windows)) else { return };
    let f = Folder::new("provers");
    let exe = ahomc();
    let only = std::env::var("AHOM_CASE").unwrap_or_default();
    let mut files = program_files(&f);
    files.retain(|p| p.to_str().unwrap().contains(&only));
    // What was proved is kept by a hash of all that the solver was told before.
    let hashes = |cache: &Path| {
        let text = std::fs::read_to_string(cache.join("proofs")).unwrap_or_default();
        let mut all: Vec<String> = text.lines().map(str::to_string).collect();
        all.sort();
        all
    };
    let slow = AtomicUsize::new(0);
    let check = |i: usize| {
        let (ours, theirs) = (f.0.join(format!("ours/{i}")), f.0.join(format!("theirs/{i}")));
        let cache = ahom_verify::Cache::open(Some(ours.join("proofs")));
        let wanted = proof_text(&files[i], &z3, &cache);
        let ran = Command::new(exe)
            .args(["dev", "prove"])
            .arg(&files[i])
            .env("AHOM_STD", library_of_both())
            .env("AHOM_Z3", &z3)
            .env("AHOM_CACHE", &theirs)
            .output()
            .unwrap();
        let got = String::from_utf8_lossy(&ran.stdout).into_owned();
        let errors = String::from_utf8_lossy(&ran.stderr).into_owned();
        let (a, b) = (hashes(&ours), hashes(&theirs));
        let count = (wanted.matches("\nproved ").count(), a.len());
        if got == wanted && errors.is_empty() && a == b {
            return (count, None);
        }
        let name = files[i].display();
        // If the solver had no more time, the clock decides how far it came. Nothing is proved then.
        let late = |s: &str| s.contains(TIME_UP);
        if (late(&wanted) || late(&got)) && errors.is_empty() {
            let failed = |s: &str| s.contains("\nfailed ");
            assert!(failed(&wanted) && failed(&got), "{wanted}{got}");
            println!("no time for all of {}", files[i].display());
            slow.fetch_add(1, Relaxed);
            return (count, None);
        }
        let asked = if a == b { "" } else { "other questions were proved\n" };
        (count, Some(format!("--- {name}\n{asked}wanted:\n{wanted}got:\n{got}{errors}")))
    };
    let next = AtomicUsize::new(0);
    let work = || {
        let mut out = Vec::new();
        loop {
            let i = next.fetch_add(1, Relaxed);
            if i >= files.len() {
                return out;
            }
            out.push(check(i));
        }
    };
    let found: Vec<_> = std::thread::scope(|s| {
        let start = || std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, work).unwrap();
        let all: Vec<_> = (0..4).map(|_| start()).collect();
        all.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    let proved: usize = found.iter().map(|f| f.0.0).sum();
    let asked: usize = found.iter().map(|f| f.0.1).sum();
    println!("{} programs, {proved} proved functions, {asked} proved questions", files.len());
    let wrong: Vec<String> = found.into_iter().filter_map(|f| f.1).collect();
    assert!(wrong.is_empty(), "{} programs differ\n{}", wrong.len(), wrong.join("\n"));
    assert!(slow.load(Relaxed) < 3, "too many proofs take longer than they may");
    assert!(!only.is_empty() || files.len() > 500 && proved > 500);
}

/// What the last problem of a function says if the solver had no more time.
const TIME_UP: &str = "the time for this function was up";

/// A solver that ends because its time is up is not broken, and proves nothing more.
#[test]
#[cfg(unix)]
fn a_solver_can_run_out_of_time() {
    use std::os::unix::fs::PermissionsExt;
    let f = Folder::new("late");
    let answers = r#"#!/bin/sh
n=0
while read -r line; do
    case "$line" in
    "(check-sat)")
        n=$((n + 1))
        if [ $n -gt 3 ]; then echo timeout; exit 1; fi
        if [ $n -eq 1 ]; then echo unknown; else echo unsat; fi ;;
    "(get-value"*) echo "()" ;;
    "(echo "*) echo "--ahom--" ;;
    esac
done
"#;
    f.write("z3", answers);
    let (z3, path) = (f.0.join("z3"), f.0.join("a.ah"));
    std::fs::set_permissions(&z3, std::fs::Permissions::from_mode(0o755)).unwrap();
    f.write("a.ah", "fn f(a: i32, b: i32, c: i32) -> i32 {\n    a + b + c + 1\n}\n\nfn main() {}\n");
    let wanted = proof_text(&path, &z3, &ahom_verify::Cache::open(None));
    let ran = Command::new(ahomc())
        .args(["dev", "prove"])
        .arg(&path)
        .env("AHOM_STD", library_of_both())
        .env("AHOM_Z3", &z3)
        .env("AHOM_CACHE", f.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), wanted);
    assert!(wanted.contains("failed f<>") && wanted.contains(TIME_UP), "{wanted}");
}

/// A function that fails often enough is given up, and says so.
#[test]
fn hopeless_proofs_come_to_an_end() {
    let Some(z3) = ahom_verify::find().filter(|_| !cfg!(windows)) else { return };
    let f = Folder::new("hopeless");
    let adds: String = (0..20).map(|i| format!("    let _b{i} = a[{i}] + 1;\n")).collect();
    f.write("a.ah", &format!("fn many(a: [i32; 20]) {{\n{adds}}}\n\nfn main() {{}}\n"));
    let path = f.0.join("a.ah");
    let wanted = proof_text(&path, &z3, &ahom_verify::Cache::open(None));
    let ran = Command::new(ahomc())
        .args(["dev", "prove"])
        .arg(&path)
        .env("AHOM_STD", library_of_both())
        .env("AHOM_Z3", &z3)
        .env("AHOM_CACHE", f.0.join("cache"))
        .output()
        .unwrap();
    assert_eq!(String::from_utf8_lossy(&ran.stdout), wanted);
    assert_eq!(wanted.matches("error[E0701]").count(), 16, "{wanted}");
    assert_eq!(wanted.matches("help: no more problems were looked for").count(), 1, "{wanted}");
}

/// The place where two texts stop to be the same, with a little of what follows.
fn first_difference(theirs: &str, ours: &str) -> String {
    let at = theirs.chars().zip(ours.chars()).take_while(|(a, b)| a == b).count();
    let part = |s: &str| s.chars().skip(at.saturating_sub(60)).take(160).collect::<String>();
    format!("{:?} is not {:?}", part(theirs), part(ours))
}

/// The compiler in Ahom has to find the same mistakes, and to make the same programs.
/// The library with as little of the modules that only the compiler in Ahom knows as the other one
/// has.
fn library_of_both() -> &'static Path {
    static MADE: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    MADE.get_or_init(|| {
        let from = root().join("library");
        let to =
            Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("library-{}", std::process::id()));
        std::fs::create_dir_all(to.join("std")).unwrap();
        for part in ["", "std"] {
            for e in std::fs::read_dir(from.join(part)).unwrap().map(|e| e.unwrap()) {
                if e.path().is_file() {
                    std::fs::copy(e.path(), to.join(part).join(e.file_name())).unwrap();
                }
            }
        }
        std::fs::write(to.join("std/any.ah"), ahom_check::ANY).unwrap();
        to
    })
}

#[test]
fn both_checkers_agree() {
    let f = Folder::new("checkers");
    let exe = ahomc();
    let only = std::env::var("AHOM_CASE").unwrap_or_default();
    let mut files = program_files(&f);
    files.retain(|p| p.to_str().unwrap().contains(&only));
    let place = |s: &ahom_syntax::Span| format!("{}:{}-{}", s.file.0, s.lo, s.hi);
    let ours = |path: &Path| {
        let read = |p: &Path| std::fs::read_to_string(p);
        let load = || ahom_syntax::loader::load_with(path, &read).unwrap();
        let mut l = load();
        let mut out = format!("== {}\n", path.display());
        let mut diags = std::mem::take(&mut l.diags);
        if diags.is_empty() {
            let mut same = load();
            let public = ahom_check::offers(&mut same.map, &same.root, false).public;
            let found = ahom_check::inspect(&mut l.map, &l.root);
            diags = found.diags;
            out.extend(found.program.map(|p| format!("{p:?}\n")));
            out += &format!("{public:?}\n");
            let n = found.notes;
            out.extend(n.types.iter().map(|(s, t)| format!("type {} {t}\n", place(s))));
            let link = |(a, b): &(_, _)| format!("link {} {}\n", place(a), place(b));
            out.extend(n.links.iter().map(link));
            out.extend(n.declared.iter().map(|s| format!("declared {}\n", place(s))));
            out.extend(n.kinds.iter().map(|(s, k)| format!("kind {} {k:?}\n", place(s))));
            out += &format!("{:?}\n", n.choices);
        }
        out.extend(diags.iter().map(|d| d.render(&l.map)));
        out
    };
    let next = AtomicUsize::new(0);
    let jobs: Vec<&[PathBuf]> = files.chunks(25).collect();
    let work = || {
        let mut wrong = Vec::new();
        while let Some(part) = jobs.get(next.fetch_add(1, Relaxed)) {
            let run = |files: &[PathBuf]| {
                let mut c = Command::new(&exe);
                c.args(["dev", "found"]).args(files).env("AHOM_STD", library_of_both());
                let out = c.output().unwrap();
                // Only the compiler in Ahom knows edges, and these programs have none.
                let mut text = String::from_utf8_lossy(&out.stdout).replace("edges: [], ", "");
                text = text.replace(", given: [], modifies: ", ", modifies: ");
                // The same is true for where a `dyn` leads to one of a trait above.
                while let Some(at) = text.find(", above: [") {
                    let end = at + text[at..].find("], examples: [").expect("what comes after it");
                    text.replace_range(at..=end, "");
                }
                known_to_both(&text)
            };
            let theirs = run(part);
            assert!(
                theirs.contains(
                    "
kind "
                ),
                "nothing was found"
            );
            if theirs == part.iter().map(|p| known_to_both(&ours(p))).collect::<String>() {
                continue;
            }
            for p in part.iter() {
                let (theirs, ours) = (run(&[p.to_path_buf()]), known_to_both(&ours(p)));
                if theirs != ours {
                    wrong.push(format!("{}: {}", p.display(), first_difference(&theirs, &ours)));
                }
            }
        }
        wrong
    };
    let wrong: Vec<String> = std::thread::scope(|s| {
        let start = || std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, work).unwrap();
        let all: Vec<_> = (0..4).map(|_| start()).collect();
        all.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    assert!(
        wrong.is_empty(),
        "the two compilers do not agree on {}:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
}

/// As much stack as `ahom` has. Inputs for contracts end after 100000 calls, which fit into this.
const DEEP: usize = 1 << 30;

/// Runs a program and everything that `ahom test` would, and writes down how it ended, like
/// `ahomc outcomes` does. `None` if the program has errors.
fn outcomes(path: &Path) -> Option<String> {
    let mut l = ahom_syntax::loader::load(path).unwrap();
    if !l.diags.is_empty() {
        return None;
    }
    let p = ahom_check::check(&mut l.map, &l.root).program?;
    if p.native {
        return Some("native\n".into());
    }
    let describe = |p: &ahom_interp::Panic| {
        let at = |span: ahom_syntax::Span| {
            let at = l.map.position(span.file, span.lo);
            format!("{}:{}:{}", at.file, at.line, at.column)
        };
        let mut out = format!("panic at {}: {}\n", at(p.span), p.message);
        if let Some((note, span)) = p.note.as_ref().filter(|n| n.1 != Default::default()) {
            out += &format!("  {note}: {}\n", at(*span));
        }
        out
    };
    let (out, status, errors) = interpret(&p, &l.map, None);
    let mut all = format!("main {status} {out:?} {errors:?}\n");
    let tried = |name: &str, trial: Option<ahom_interp::Trial>| match trial {
        None => format!("tried {name} never\n"),
        Some(t) => {
            let failure = t.failure.map(|f| (f.0, describe(&f.1)));
            format!("tried {name} {} {} {failure:?} \"\"\n", t.ran, t.cut)
        }
    };
    for x in &p.examples {
        if !x.params.is_empty() {
            all += &tried(&x.name, ahom_interp::try_test(&p, x, 0, DEEP));
            continue;
        }
        let mut out = Vec::new();
        let failure = ahom_interp::run_example(&p, x, &mut out, DEEP).err();
        let out = String::from_utf8(out).unwrap();
        let failure = failure.map(|p| describe(&p));
        all += &format!("example {} {out:?} \"\" {failure:?}\n", x.name);
    }
    for s in &p.subjects {
        let trial = ahom_interp::try_function(&p, s, 0, DEEP);
        all += &tried(&p.fns[s.id].name, trial);
    }
    Some(all)
}

/// The interpreter in Ahom gives every program the output, the messages and the status that this
/// one gives it, and finds the same values that break a contract.
#[test]
fn both_interpreters_agree() {
    let f = Folder::new("interpreters");
    let only = std::env::var("AHOM_CASE").unwrap_or_default();
    let mut files = Vec::new();
    for c in all_cases().iter().filter(|c| c.name.contains(&only)) {
        let name = format!("{}.ah", c.name.replace('/', "-"));
        f.write(&name, &c.source);
        files.push(f.0.join(name));
    }
    let wanted = each(files.len(), |i| {
        let file = files[i].clone();
        let thread = std::thread::Builder::new().stack_size(DEEP + (16 << 20));
        thread.spawn(move || outcomes(&file)).unwrap().join().unwrap()
    });
    let ready: Vec<_> = files.iter().zip(wanted).filter_map(|(f, w)| Some((f, w?))).collect();
    let jobs: Vec<_> = ready.chunks(10).collect();
    let wrong: Vec<String> = each(jobs.len(), |j| {
        let mut c = Command::new(ahomc());
        c.args(["dev", "outcomes"]).args(jobs[j].iter().map(|p| p.0));
        c.env("AHOM_STD", library_of_both());
        let ran = c.output().unwrap();
        let out = String::from_utf8_lossy(&ran.stdout).into_owned();
        let mut wrong = Vec::new();
        for (path, wanted) in jobs[j] {
            let start = format!("== {}\n", path.display());
            let got = out.split_once(&start).map_or("nothing", |x| x.1);
            let got = got.split_once("\n== ").map_or(got, |x| x.0).trim_end();
            // How deep a function can call itself is not the same everywhere, so a search for inputs
            // that break something may only find a full stack in one of them.
            let full = |l: &str| l.contains("the stack is full");
            let same = |(a, b): (&str, &str)| {
                a == b || a.starts_with("tried ") && b.starts_with("tried ") && full(a) != full(b)
            };
            let wanted = wanted.trim_end();
            let lines = got.lines().count() == wanted.lines().count();
            if !lines || !got.lines().zip(wanted.lines()).all(same) {
                let name = path.file_name().unwrap().display();
                wrong.push(format!("--- {name}\nwanted\n{wanted}\ngot\n{got}"));
            }
        }
        if !ran.status.success() {
            wrong.push(String::from_utf8_lossy(&ran.stderr).into_owned());
        }
        wrong
    })
    .into_iter()
    .flatten()
    .collect();
    assert!(wrong.is_empty(), "{} of {} differ\n{}", wrong.len(), ready.len(), wrong.join("\n"));
    let native = ready.iter().filter(|r| r.1 == "native\n").count();
    println!("{} programs agree, and {native} only work as native ones", ready.len() - native);
    assert!(!only.is_empty() || ready.len() - native > 300);
}

/// Gives the server in Ahom what the one in Rust got, and compares what they say.
fn also(input: &[u8], status: u8, output: &[u8]) {
    let mut c = Command::new(ahomc());
    c.arg("lsp").env("AHOM_STD", library_of_both());
    c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut server = c.spawn().unwrap();
    let mut to = server.stdin.take().unwrap();
    let input = input.to_vec();
    // It can stop before it has read everything.
    let sent = std::thread::spawn(move || drop(to.write_all(&input)));
    let ran = server.wait_with_output().unwrap();
    sent.join().unwrap();
    let errors = String::from_utf8_lossy(&ran.stderr);
    let (wanted, got) = (String::from_utf8_lossy(output), String::from_utf8_lossy(&ran.stdout));
    // Names that only the compiler in Ahom has.
    let mut known = String::new();
    for message in got.split_inclusive("Content-Length") {
        let mut text = message.to_string();
        for name in ["assert_eq", "assert_ne", "todo", "unreachable"] {
            if let Some(at) = text.find(&format!("{{\"label\":\"{name}\"")) {
                let end = at + text[at..].find("},").unwrap() + 2;
                text.replace_range(at..end, "");
            }
        }
        let cut = message.len() - text.len();
        if let (true, Some((size, rest))) = (cut > 0, text.split_once("\r\n")) {
            let size: usize = size.trim_start_matches(": ").parse().unwrap();
            text = format!(": {}\r\n{rest}", size - cut);
        }
        known += &text;
    }
    let got = known;
    let mut pairs = wanted.split("Content-Length").zip(got.split("Content-Length"));
    if let Some((wanted, got)) = pairs.find(|p| p.0 != p.1) {
        panic!("wanted\n{wanted}\ngot\n{got}\n{errors}");
    }
    assert_eq!((got.len(), ran.status.code()), (wanted.len(), Some(status.into())), "{errors}");
}

/// A panic while a program is checked is no reason for the server in Ahom to stop. The editor is
/// told once, each request has an answer, and the next text is checked as usual.
#[test]
fn the_server_goes_on_after_a_panic() {
    // Checking such a sum needs more stack than there is.
    let deep = format!("fn main() {{ let x = {}1; }}", "1 + ".repeat(200_000));
    let mut sent = String::new();
    let mut send = |m: String| sent += &format!("Content-Length: {}\r\n\r\n{m}", m.len());
    let document = "\"textDocument\":{\"uri\":\"file:///deep.ah\"}";
    for (i, text) in
        ["fn main() {}", &deep, &deep, "fn main() { let y = missing; }"].iter().enumerate()
    {
        send(format!(
            "{{\"method\":\"textDocument/didChange\",\"params\":{{{document},\
             \"contentChanges\":[{{\"text\":\"{text}\"}}]}}}}"
        ));
        send(format!(
            "{{\"id\":{i},\"method\":\"textDocument/hover\",\"params\":{{{document},\
             \"position\":{{\"line\":0,\"character\":3}}}}}}"
        ));
    }
    send("{\"id\":4,\"method\":\"shutdown\"}".into());
    send("{\"method\":\"exit\"}".into());
    // What the compiler in Rust makes cannot end such a sum, so this one is made by itself.
    let server = made_by_itself(ahomc()).unwrap();
    let mut c = Command::new(&server);
    c.arg("lsp").env("AHOM_STD", root().canonicalize().unwrap().join("library"));
    c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
    let mut server = c.spawn().unwrap();
    let mut to = server.stdin.take().unwrap();
    let writer = std::thread::spawn(move || drop(to.write_all(sent.as_bytes())));
    let ran = server.wait_with_output().unwrap();
    writer.join().unwrap();
    let out = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(ran.status.code(), Some(0), "{out}");
    assert_eq!(out.matches("window/showMessage").count(), 1, "{out}");
    for id in 0..5 {
        assert!(out.contains(&format!("\"id\":{id},")), "{id} has an answer: {out}");
    }
    assert!(out.contains("`missing` is not found"), "{out}");
}

/// An editor that only the server in Ahom is asked by. Its files are in a folder.
struct Editor<'a> {
    folder: &'a Path,
    sent: String,
    next: usize,
}

impl Editor<'_> {
    fn send(&mut self, method: &str, file: &str, more: &str) -> usize {
        self.next += 1;
        // Only a question has a number.
        let asks = !method.starts_with("did");
        let id = if asks { format!("\"id\":{},", self.next) } else { String::new() };
        let uri = ahom_lsp::to_uri(&self.folder.join(file));
        let m = format!(
            "{{{id}\"method\":\"textDocument/{method}\",\"params\":{{{more}\
             \"textDocument\":{{\"uri\":\"{uri}\"}}}}}}"
        );
        self.sent += &format!("Content-Length: {}\r\n\r\n{m}", m.len());
        self.next
    }

    fn change(&mut self, file: &str, text: &str) {
        let text = ahom_lsp::json::Json::from(text).to_string();
        self.send("didChange", file, &format!("\"contentChanges\":[{{\"text\":{text}}}],"));
    }

    /// Asks about the place where `what` starts in `text`.
    fn ask(&mut self, method: &str, file: &str, text: &str, what: &str, more: &str) -> usize {
        let at = text.find(what).unwrap();
        let line = text[..at].matches('\n').count();
        let column = at - text[..at].rfind('\n').map_or(0, |i| i + 1);
        let position = format!("\"position\":{{\"line\":{line},\"character\":{column}}},{more}");
        self.send(method, file, &position)
    }

    /// Everything that the server says.
    fn end(self) -> Vec<ahom_lsp::json::Json> {
        let mut c = Command::new(ahomc());
        c.arg("lsp").env("AHOM_STD", root().canonicalize().unwrap().join("library"));
        c.stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let mut server = c.spawn().unwrap();
        let mut to = server.stdin.take().unwrap();
        let sent = self.sent;
        let writer = std::thread::spawn(move || drop(to.write_all(sent.as_bytes())));
        let ran = server.wait_with_output().unwrap();
        writer.join().unwrap();
        let text = String::from_utf8(ran.stdout).unwrap();
        let parts = text.split("Content-Length: ").skip(1);
        parts.map(|m| ahom_lsp::json::Json::parse(m.split_once("\r\n\r\n").unwrap().1).unwrap()).collect()
    }
}

/// The answer to a question of an `Editor`.
fn answer(all: &[ahom_lsp::json::Json], id: usize) -> &ahom_lsp::json::Json {
    all.iter().find(|m| m.get("id").num() == Some(id)).unwrap()
}

/// The server in Ahom only keeps one program, and checks another one again when somebody asks.
#[test]
fn questions_about_several_programs_are_answered() {
    let f = Folder::new("programs");
    let text = |name: &str| format!("fn {name}() {{}}\n\nfn main() {{\n    {name}();\n}}\n");
    let (one, two, broken) = (text("one"), text("two"), "fn main() {");
    let mut e = Editor { folder: &f.0, sent: String::new(), next: 0 };
    e.change("one.ah", &one);
    e.change("two.ah", &two);
    e.change("broken.ah", broken);
    let mut asked = Vec::new();
    for _ in 0..2 {
        asked.push((e.ask("hover", "one.ah", &one, "one();", ""), "fn one()"));
        e.ask("hover", "broken.ah", broken, "main", "");
        asked.push((e.ask("hover", "two.ah", &two, "two();", ""), "fn two()"));
    }
    // A change of a program that is not the last one.
    let changed = text("another");
    e.change("one.ah", &changed);
    asked.push((e.ask("hover", "one.ah", &changed, "another();", ""), "fn another()"));
    asked.push((e.ask("hover", "two.ah", &two, "two();", ""), "fn two()"));
    let never = e.ask("hover", "closed.ah", &two, "two();", "");
    let all = e.end();
    for (id, wanted) in asked {
        let found = answer(&all, id).get("result.contents.value").str().unwrap_or("nothing");
        assert_eq!(found, format!("```ahom\n{wanted}\n```"));
    }
    assert_eq!(answer(&all, never).get("result"), &ahom_lsp::json::Json::Null);
}

/// The errors of a file go when it is closed, unless another file of its program is open. Then they
/// are those of the text on the disk.
#[test]
fn errors_go_when_files_are_closed() {
    let f = Folder::new("closed");
    let main = "mod part;\n\nfn main() {\n    part::f();\n}\n";
    let (good, bad) = ("pub fn f() {}\n", "pub fn f() {\n    missing();\n}\n");
    f.write("alone.ah", "fn main() {");
    f.write("src/main.ah", main);
    f.write("src/part.ah", good);
    let mut e = Editor { folder: &f.0, sent: String::new(), next: 0 };
    let counts = |all: &[ahom_lsp::json::Json], file: &str| -> Vec<usize> {
        let uri = ahom_lsp::to_uri(&f.0.join(file));
        let mine = all.iter().filter(|m| m.get("params.uri").str() == Some(&uri));
        mine.map(|m| m.get("params.diagnostics").list().len()).collect()
    };
    // One that does not parse, and one that does.
    for text in ["fn main() {", bad] {
        e.change("alone.ah", text);
        e.send("didClose", "alone.ah", "");
    }
    e.change("src/main.ah", main);
    e.change("src/part.ah", "pub fn f() {");
    e.send("didClose", "src/part.ah", "");
    let all = e.end();
    assert_eq!(counts(&all, "alone.ah"), [1, 0, 2, 0]);
    let part = counts(&all, "src/part.ah");
    assert_eq!((part[0], part.last()), (1, Some(&0)), "{part:?}");

    // What is wrong on the disk stays as long as the program is open.
    f.write("src/part.ah", bad);
    let mut e = Editor { folder: &f.0, sent: String::new(), next: 0 };
    e.change("src/main.ah", main);
    e.change("src/part.ah", bad);
    e.send("didClose", "src/part.ah", "");
    assert_eq!(counts(&e.end(), "src/part.ah").last(), Some(&1));
    let mut e = Editor { folder: &f.0, sent: String::new(), next: 0 };
    e.change("src/main.ah", main);
    e.change("src/part.ah", bad);
    e.send("didClose", "src/part.ah", "");
    e.send("didClose", "src/main.ah", "");
    assert_eq!(counts(&e.end(), "src/part.ah").last(), Some(&0));
}

/// A variable can be used with a format, and in one.
#[test]
fn names_in_formats_can_change() {
    let f = Folder::new("formats");
    let text = "fn main() {\n    let big = 3.5;\n    let wide = 9;\n    \
                println(\"{big:>4} {big:>wide$.wide$} {big} {wide:?}\");\n}\n";
    let mut e = Editor { folder: &f.0, sent: String::new(), next: 0 };
    e.change("a.ah", text);
    let new = "\"newName\":\"fresh\",";
    let ids = ["big", "wide"].map(|n| e.ask("rename", "a.ah", text, n, new));
    let hover = e.ask("hover", "a.ah", text, "big:>4", "");
    let all = e.end();
    for (id, count) in ids.into_iter().zip([4, 4]) {
        let edits = answer(&all, id).get("result.changes").to_string();
        assert_eq!(edits.matches("fresh").count(), count, "{edits}");
    }
    assert_eq!(answer(&all, hover).get("result.contents.value").str(), Some("```ahom\nbig: f64\n```"));
}

/// Words and bytes that only the compiler in Ahom knows have the colours of words and texts.
#[test]
fn newer_words_have_colours() {
    let f = Folder::new("words");
    let text = "gen fn up(is: i32) -> i32 {\n    yield is;\n}\n\nfn main() {\n    \
                let g = gen { yield 1; };\n    if Some(b'x') is Some(_) {}\n    \
                let yield = 1;\n    up(yield);\n}\n";
    let mut e = Editor { folder: &f.0, sent: String::new(), next: 0 };
    e.change("a.ah", text);
    let id = e.send("semanticTokens/full", "a.ah", "");
    let all = e.end();
    let data = answer(&all, id).get("result.data");
    let data: Vec<usize> = data.list().iter().map(|n| n.num().unwrap()).collect();
    let (mut line, mut column, mut found) = (0, 0, Vec::new());
    for t in data.chunks(5) {
        column = if t[0] > 0 { t[1] } else { column + t[1] };
        line += t[0];
        let word = &text.lines().nth(line).unwrap()[column..column + t[2]];
        if ["gen", "yield", "is", "b'x'"].contains(&word) {
            found.push(format!("{word} {}", t[3]));
        }
    }
    let wanted =
        ["gen 0", "is 7", "yield 0", "is 7", "gen 0", "yield 0", "b'x' 1", "is 0", "yield 7", "yield 7"];
    assert_eq!(found, wanted);
}

/// Both servers say the same about every program, right or wrong, at some places in it.
#[test]
fn both_servers_agree_about_all_programs() {
    use ahom_lsp::json::{Json, map};
    let f = Folder::new("servers");
    let only = std::env::var("AHOM_CASE").unwrap_or_default();
    let mut all: Vec<_> = all_cases().into_iter().filter(|c| c.name.contains(&only)).collect();
    // The one in Ahom knows a type there that the other one does not.
    all.retain(|c| c.name != "trait.iterator/a_reference_as_self");
    // And it finds the methods of a lock in a `Shared`.
    all.retain(|c| c.name != "task.share/shared");
    let answers = each(all.len(), |i| {
        let (text, uri) = (&all[i].source, ahom_lsp::to_uri(&f.0.join(format!("{i}.ah"))));
        let mut sent = String::new();
        let mut next = 0;
        let mut ask = |method: &str, mut params: Vec<(&str, Json)>| {
            let document = [("uri", uri.as_str().into()), ("text", text.as_str().into())];
            params.push(("textDocument", map(document)));
            let params = params.into_iter().map(|(k, v)| (k.to_string(), v)).collect();
            let mut m = vec![("method".to_string(), method.into())];
            m.push(("params".to_string(), Json::Map(params)));
            // A change is no question. Unlike when a file is opened, nothing is proved then.
            if method != "textDocument/didChange" && method != "exit" {
                next += 1;
                m.push(("id".to_string(), next.into()));
            }
            let m = Json::Map(m).to_string();
            sent += &format!("Content-Length: {}\r\n\r\n{m}", m.len());
        };
        let place = |at: usize| {
            let start = text[..at].rfind('\n').map_or(0, |i| i + 1);
            let column = text[start..at].encode_utf16().count();
            map([("line", text[..at].matches('\n').count().into()), ("character", column.into())])
        };
        let changes = Json::List(vec![map([("text", text.as_str().into())])]);
        ask("textDocument/didChange", vec![("contentChanges", changes)]);
        for what in ["formatting", "documentSymbol", "inlayHint", "semanticTokens/full"] {
            ask(&format!("textDocument/{what}"), Vec::new());
        }
        let whole = map([("start", place(0)), ("end", place(text.len()))]);
        ask("textDocument/codeAction", vec![("range", whole)]);
        // Different places in each program.
        let tokens = ahom_syntax::lexer::lex(ahom_syntax::FileId(0), text).tokens;
        let word = |t: &&ahom_syntax::lexer::Token| {
            matches!(&t.tok, ahom_syntax::lexer::Tok::Ident { name, .. }
                if !ahom_syntax::lexer::RESERVED.contains(&name.as_str()))
        };
        let words: Vec<usize> = tokens.iter().filter(word).map(|t| t.span.hi as usize).collect();
        let open = |t: &&ahom_syntax::lexer::Token| text[..t.span.hi as usize].ends_with('(');
        let calls: Vec<usize> = tokens.iter().filter(open).map(|t| t.span.hi as usize).collect();
        for k in 0..words.len().min(6) {
            let at = place(words[(i * 7 + k * 5) % words.len()]);
            for what in ["hover", "definition", "references", "documentHighlight", "prepareRename"]
            {
                ask(&format!("textDocument/{what}"), vec![("position", at.clone())]);
            }
            if k == 0 {
                ask("textDocument/completion", vec![("position", at.clone())]);
                let new = ("newName", "fresh".into());
                ask("textDocument/rename", vec![("position", at), new]);
            }
        }
        if !calls.is_empty() {
            let at = place(calls[i * 7 % calls.len()]);
            ask("textDocument/signatureHelp", vec![("position", at)]);
        }
        ask("shutdown", Vec::new());
        ask("exit", Vec::new());
        let mut out = Vec::new();
        let status = ahom_lsp::serve(sent.as_bytes(), &mut out);
        let agreed = std::panic::catch_unwind(|| also(sent.as_bytes(), status, &out));
        agreed.map(|()| next).map_err(|_| all[i].name.clone())
    });
    let wrong: Vec<_> = answers.iter().filter_map(|a| a.as_ref().err()).collect();
    assert!(wrong.is_empty(), "{} of {} differ: {wrong:?}", wrong.len(), all.len());
    let count: usize = answers.iter().flatten().sum();
    println!("{} programs and {count} questions have the same answers", all.len());
}

/// After a change, the server in Ahom only checks again what the change can have an effect on. That
/// has to lead to the same answers. `AHOM_ROUNDS` and `AHOM_SEED` try more changes, or others.
#[test]
fn changes_are_checked_like_whole_programs() {
    let f = Folder::new("changes");
    let only = std::env::var("AHOM_CASE").unwrap_or_default();
    let seed = std::env::var("AHOM_SEED").unwrap_or("1".to_string());
    let rounds = std::env::var("AHOM_ROUNDS").unwrap_or("12".to_string());
    let mut all: Vec<_> = all_cases().into_iter().chain(own_cases()).collect();
    all.retain(|c| c.name.contains(&only));
    let step = if only.is_empty() { 40 } else { 1 };
    let some: Vec<_> = all.iter().step_by(step).collect();
    let parts = each(some.len(), |i| {
        let name = format!("{i}.ah");
        f.write(&name, &some[i].source);
        let ran = Command::new(ahomc())
            .args(["dev", "follow", &seed, &rounds, &name])
            .env("AHOM_STD", root().canonicalize().unwrap().join("library"))
            .current_dir(&f.0)
            .output()
            .unwrap();
        let out = String::from_utf8_lossy(&ran.stdout).to_string();
        let parts = out.strip_prefix(&format!("{name}: ")).and_then(|o| o.split_once(" of "));
        let parts = parts.and_then(|p| p.0.parse::<usize>().ok());
        parts.ok_or_else(|| format!("{}: {out}{}", some[i].name, String::from_utf8_lossy(&ran.stderr)))
    });
    let wrong: Vec<_> = parts.iter().filter_map(|p| p.as_ref().err()).collect();
    assert!(wrong.is_empty(), "{} of {} differ\n{}", wrong.len(), some.len(), wrong[0]);
    let parts: usize = parts.iter().flatten().sum();
    println!("{} programs, and {parts} times only a part was checked again", some.len());
    assert!(!only.is_empty() || parts > some.len());
}

/// The compiler in Ahom has to understand every program like this one does.
#[test]
fn both_compilers_agree() {
    let exe = ahomc();
    let mut files = Vec::new();
    let places =
        ["compiler/src/format", "compiler/src", "examples", "tests/spec", "library", "library/std"];
    for place in places {
        let all = std::fs::read_dir(root().join(place)).unwrap().map(|e| e.unwrap().path());
        files.extend(all.filter(|p| p.extension().is_some_and(|e| e == "ah")));
    }
    // The other one cannot read `self: Box<Self>`.
    files.retain(|p| !p.ends_with("std/any.ah"));
    files.sort();
    assert!(files.len() > 100);
    let run = |what: &str, files: &[PathBuf]| {
        let out = Command::new(&exe).args(["dev", what]).args(files).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap()
    };
    for what in ["tokens", "tree", "format"] {
        let ours = |path: &PathBuf| {
            let (mut map, text) = (SourceMap::default(), std::fs::read_to_string(path).unwrap());
            let id = map.add(path.display().to_string(), text.clone());
            if what == "format" {
                return match ahom_fmt::format(id, &text) {
                    Ok(out) => out,
                    Err(ahom_fmt::Error::Syntax(all)) => {
                        all.iter().map(|d| d.render(&map)).collect()
                    }
                    Err(ahom_fmt::Error::Internal) => panic!("{path:?} would change its meaning"),
                };
            }
            let (mut out, diags) = if what == "tokens" {
                let l = ahom_syntax::lexer::lex(id, &text);
                (format!("{:?}\n{:?}\n", l.tokens, l.comments), l.diags)
            } else {
                let parsed = ahom_syntax::parser::parse(id, &text);
                (format!("{:?}\n", parsed.file), parsed.diags)
            };
            out.extend(diags.iter().map(|d| d.render(&map)));
            out
        };
        let tree = |text: String| if what == "format" { text } else { known_to_both(&text) };
        if tree(run(what, &files)) == tree(files.iter().map(ours).collect()) {
            continue;
        }
        let other = files.iter().find(|f| tree(run(what, &[f.to_path_buf()])) != tree(ours(f)));
        panic!("the two compilers do not agree on the {what} of {}", other.unwrap().display());
    }
}

#[test]
fn tests_are_measured() {
    let f = Folder::new("bench");
    let text = "#[bench]\ntest \"sum\" {\n    let mut n = 0u64;\n    for i in 0..1000u64 { n += i; }\n    \
                assert(n == 499500);\n}\n\ntest \"other\" {}\n\nfn main() {}\n";
    f.write("b.ah", text);
    let (status, out, err) = f.ahom(&["bench", "b.ah"]);
    assert!(status == 0 && err.is_empty() && out.lines().count() == 1, "{out}{err}");
    assert!(out.starts_with("sum ") && out.contains("s  (from "), "{out}");
    assert_eq!(f.ahom(&["bench", "b.ah", "--only", "x"]).1, "no test is marked `#[bench]`\n");
    f.write("b.ah", &text.replace("499500", "1"));
    let (status, out, _) = f.ahom(&["bench", "b.ah"]);
    assert!(status == 1 && out.contains("assertion failed"), "{out}");
}

#[test]
fn new_packages_work() {
    let f = Folder::new("new");
    assert_eq!(f.ahom(&["new", "my-app"]).0, 0);
    assert_eq!(f.ahom(&["new", "--lib", "my_lib"]).0, 0);
    assert_eq!(f.ahom(&["run", "my-app"]), (0, "Hello, world!\n".into(), String::new()));
    for (dir, count) in [("my-app", 2), ("my_lib", 2)] {
        assert_eq!(f.ahom(&["test", dir]).1, format!("{count} passed, 0 failed\n"));
    }
    assert_eq!(f.ahom(&["fmt", "--check", "my-app", "my_lib"]).0, 0);
    let (status, _, err) = f.ahom(&["new", "my-app"]);
    assert!(status == 1 && err.contains("cannot make"), "{err}");
    assert_eq!(f.ahom(&["new", "9"]).0, 1);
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

/// Numbers that look random. They are always the same, so that a failure repeats.
fn random(part: u64) -> impl FnMut(usize) -> usize {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64 + part;
    move |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    }
}

/// Changes a program. The kinds from 4 on often still make sense.
fn damage(source: &str, kind: usize, random: &mut impl FnMut(usize) -> usize) -> String {
    let pieces =
        ["{", "}", "(", ")", "\"", "let ", "::", "<", "..", "&", "match ", "0", "x", "'", "|"];
    let chars: Vec<char> = source.chars().collect();
    let (a, b) = (random(chars.len() + 1), random(12));
    let cut = |i: usize| chars[..i.min(chars.len())].iter().collect::<String>();
    let rest = |i: usize| chars[i.min(chars.len())..].iter().collect::<String>();
    let lines: Vec<&str> = source.lines().collect();
    match kind {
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
            let mut words = words(source);
            let names: Vec<usize> = (0..words.len())
                .filter(|&i| words[i].starts_with(|c: char| c.is_ascii_lowercase()))
                .collect();
            let (from, to) = (random(names.len()), random(names.len()));
            words[names[to]] = words[names[from]];
            words.concat()
        }
        // Slightly wrong numbers and comparisons.
        7 | 8 => {
            const SAME: [&str; 12] = [
                " < ", " <= ", " > ", " >= ", " == ", " != ", " + ", " - ", " * ", " / ", "0", "1",
            ];
            let found: Vec<(usize, &str)> =
                SAME.iter().flat_map(|s| source.match_indices(s).map(|(at, s)| (at, s))).collect();
            if found.is_empty() {
                return source.to_string();
            }
            let (at, old) = found[random(found.len())];
            let kind = SAME.iter().position(|s| *s == old).unwrap();
            let new = match kind {
                0..6 => SAME[random(6)],
                6..10 => SAME[6 + random(4)],
                _ => ["0", "1", "2", "9"][random(4)],
            };
            format!("{}{new}{}", &source[..at], &source[at + old.len()..])
        }
        0 => cut(a),
        1 => cut(a) + &rest(a + b),
        2 => cut(a) + pieces[random(pieces.len())] + &rest(a),
        _ => cut(a + b) + &rest(a),
    }
}

/// Damages every program in many ways. Whatever comes out, the tools must answer and not crash.
#[test]
fn broken_programs_are_survived() {
    const THREADS: usize = 6;
    let run = |part: usize| {
        let mut random = random(part as u64);
        let rounds = std::env::var("AHOM_ROUNDS").map_or(40, |n| n.parse().unwrap());
        for case in all_cases().into_iter().skip(part).step_by(THREADS) {
            for _ in 0..rounds {
                let kind = random(7);
                let text = damage(&case.source, kind, &mut random);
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
                            let end = ahom_interp::run_for(
                                &program,
                                &mut out,
                                &mut std::io::sink(),
                                STACK / 2,
                                Some(5000),
                            );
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

/// Tries to prove everything in a program. If that works, it must not fail in any run. Gives what
/// stood in the way of a proof, if anything did.
fn prove_and_run(source: &str, z3: &Path) -> Option<Vec<String>> {
    let mut map = SourceMap::default();
    let id = map.add("case.ah".into(), source.to_string());
    let parsed = parser::parse(id, source);
    if parsed.diags.iter().any(Diagnostic::is_error) {
        return None;
    }
    let program = ahom_check::check_to_prove_all(&mut map, &parsed.file).program?;
    let cache = ahom_verify::Cache::open(None);
    let outcomes = ahom_verify::prove(&program, Some(z3), &cache)
        .unwrap_or_else(|e| panic!("{e}, for\n{source}"));
    let mut problems = Vec::new();
    for (p, o) in program.proofs.iter().zip(outcomes) {
        match o {
            ahom_verify::Outcome::Proved => {}
            ahom_verify::Outcome::Failed(all) => {
                problems.extend(all.into_iter().map(|x| format!("{}: {}", p.name, x.message)));
            }
            ahom_verify::Outcome::Skipped(x) => {
                problems.push(format!("{}: SKIPPED {}", p.name, x.message));
            }
        }
    }
    if !problems.is_empty() || program.native {
        return Some(problems);
    }
    let fine = |m: &str| {
        // Proofs are not about how long something takes, or how much memory it needs.
        ["too long", "the stack is full"].iter().any(|t| m.contains(t))
    };
    let (_, status, message) = interpret(&program, &map, Some(20_000));
    assert!(status != 101 || fine(&message), "proved, but fails: {message}\n{source}");
    for s in &program.subjects {
        if let Some(t) = ahom_interp::try_function(&program, s, 0, STACK)
            && let Some((args, p)) = t.failure
        {
            assert!(fine(&p.message), "proved, but fails with {args}: {}\n{source}", p.message);
        }
    }
    Some(problems)
}

/// Whatever was proved holds in every run, also for programs that were changed.
#[test]
fn proofs_hold_when_programs_run() {
    let Some(z3) = ahom_verify::find() else { return };
    let rounds = std::env::var("AHOM_PROOF_ROUNDS").map_or(1, |n| n.parse().unwrap());
    let mut random = random(std::env::var("AHOM_SEED").map_or(0, |n| n.parse().unwrap()));
    let mut all = Vec::new();
    for case in programs(&["run", "status", "panic", "passes", "fails"]) {
        for round in 0..=rounds {
            let text = match round {
                0 => case.source.clone(),
                _ => damage(&case.source, 4 + random(5), &mut random),
            };
            all.push((case.name.clone(), round, text));
        }
    }
    let found = each(all.len(), |i| {
        std::panic::catch_unwind(|| prove_and_run(&all[i].2, &z3)).map_err(|_| i)
    });
    let (mut proved, mut tried) = (0, 0);
    let mut wrong = Vec::new();
    for ((name, round, _), f) in all.iter().zip(found) {
        match f {
            Ok(Some(problems)) => {
                tried += 1;
                proved += problems.is_empty() as usize;
                if *round == 0 && std::env::var("AHOM_PROOF_REPORT").is_ok() {
                    problems.iter().for_each(|p| println!("{name}: {p}"));
                }
            }
            Ok(None) => {}
            Err(_) => wrong.push(name),
        }
    }
    println!("{proved} of {tried} programs were proved");
    assert!(wrong.is_empty(), "{wrong:?}");
}

#[test]
fn the_library_is_correct() {
    let mut map = SourceMap::default();
    let found: Vec<String> =
        ahom_check::check_std(&mut map).iter().map(|d| d.render(&map)).collect();
    assert!(found.is_empty(), "{}", found.concat());
}

/// Needs a server, whose address is in `AHOM_TEST_DB`. Without one, this does nothing.
#[test]
fn the_database_client_works() {
    let Ok(address) = std::env::var("AHOM_TEST_DB") else { return };
    let folder = root().join("tests/server");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_ahom"))
        .arg("run")
        .arg(folder.join("postgres.ah"))
        .env("DB", address)
        .output()
        .unwrap();
    let wanted = std::fs::read_to_string(folder.join("postgres.out")).unwrap();
    assert_eq!(String::from_utf8_lossy(&out.stdout), wanted);
    assert!(out.status.success());
}

#[test]
fn the_tests_of_the_examples_pass() {
    let window = "examples/tasks/src/window.ah";
    for path in [
        "examples/notes.ah",
        "examples/tasks",
        window,
        "examples/counter.ah",
        "examples/contracts.ah",
    ] {
        let (status, out, err) = ahom(&["test", path]);
        assert_eq!(status, 0, "{path}: {out}{err}");
    }
}
