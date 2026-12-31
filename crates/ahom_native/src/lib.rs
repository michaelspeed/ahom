//! Makes a native program from a checked one. Cranelift writes the machine code, and the runtime
//! in `rt.rs` does what is easier to say in Rust.

mod builtins;
mod contract;
mod data;
mod debug;
mod expr;
mod frame;
mod layout;
mod pattern;
mod scan;

use ahom_check::tir::{BinOp, Body, Builtin, Expr, ExprKind, Fn, Library, Program, Stmt};
use ahom_check::ty::Ty;
use ahom_syntax::SourceMap;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static RUNTIME: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/libahom_rt.a"));

/// Gives the bytes of an object file, whose function `start` runs the program. The program is only
/// marked, not changed. With `debug` it is for a debugger.
pub fn object(
    program: &mut Program,
    map: &SourceMap,
    start: &str,
    debug: bool,
) -> Result<Vec<u8>, String> {
    object_for(program, map, start, &[], debug)
}

/// With `tests`, `start` runs the one of these functions that the runtime names.
fn object_for(
    program: &mut Program,
    map: &SourceMap,
    start: &str,
    tests: &[usize],
    debug: bool,
) -> Result<Vec<u8>, String> {
    let scan = scan::scan(program);
    let mut flags = settings::builder();
    let mut set = |name, value| flags.set(name, value).map_err(|e| e.to_string());
    set("opt_level", if debug { "none" } else { "speed" })?;
    // Object files of Windows have no table for addresses in other files, but can hold them.
    set("is_pic", if cfg!(windows) { "false" } else { "true" })?;
    set("preserve_frame_pointers", "true")?;
    // The stack is one large piece that nothing else uses, and calls look after its end. Windows
    // only hands it out piece by piece, in order.
    set("enable_probestack", if cfg!(windows) { "true" } else { "false" })?;
    set("probestack_strategy", "inline")?;
    if !cfg!(debug_assertions) {
        set("enable_verifier", "false")?;
    }
    let isa = cranelift_codegen::isa::lookup_by_name(env!("AHOM_TARGET"))
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())?;
    let names = cranelift_module::default_libcall_names();
    let mut builder = ObjectBuilder::new(isa.clone(), "ahom", names).map_err(|e| e.to_string())?;
    // Lets the linker leave out what nothing uses.
    builder.per_function_section(true);
    let module = ObjectModule::new(builder);
    let mut cx = data::Cx::new(program, map, module, isa, scan);
    cx.debug.on = debug;
    cx.program(start, tests)?;
    let mut made = cx.finish()?;
    if cfg!(target_os = "macos") {
        // The linker wants to know the oldest system that the program is for: macOS 11.
        let mut version = cranelift_object::object::write::MachOBuildVersion::default();
        version.platform = cranelift_object::object::macho::PLATFORM_MACOS;
        version.minos = 11 << 16;
        version.sdk = 11 << 16;
        made.object.set_macho_build_version(version);
    }
    made.emit().map_err(|e| e.to_string())
}

/// Writes a program that can run on its own to `out`. With `debug`, a debugger can show its source
/// and variables, and it is slower.
pub fn build(
    program: &mut Program,
    map: &SourceMap,
    out: &Path,
    debug: bool,
) -> Result<(), String> {
    if debug && cfg!(windows) {
        return Err("programs for debuggers cannot be made on Windows yet".into());
    }
    let object = object_for(program, map, "ahom_start", &[], debug)?;
    link(&[("program.o", &object)], &program.libraries, has_windows(program), out, debug)
}

/// The C code that starts one of many programs, for `bundle`. It works without headers, which are
/// missing for other systems.
pub fn chooser(objects: &[(usize, Vec<u8>)]) -> String {
    let mut c = String::from("int atoi(const char *);\nchar *getenv(const char *);\n");
    for (i, _) in objects {
        c += &format!("long long ahom_start_{i}(void);\n");
    }
    c += "long long ahom_start(void) {\n    switch (atoi(getenv(\"AHOM_PROGRAM\"))) {\n";
    for (i, _) in objects {
        c += &format!("    case {i}: return ahom_start_{i}();\n");
    }
    c + "    }\n    return 70;\n}\n"
}

/// Puts many programs into one file, for the tests. The environment variable `AHOM_PROGRAM` picks
/// one by its number, and `ahom_start_N` starts it. Systems look at every new file before it runs,
/// which takes longer than all the rest. Another runtime can take the place of the usual one.
pub fn bundle(
    objects: &[(usize, Vec<u8>)],
    runtime: Option<&[u8]>,
    out: &Path,
) -> Result<(), String> {
    let names: Vec<String> = objects.iter().map(|(i, _)| format!("{i}.o")).collect();
    let c = chooser(objects);
    let mut files: Vec<(&str, &[u8])> = vec![("choose.c", c.as_bytes())];
    files.extend(names.iter().zip(objects).map(|(n, o)| (n.as_str(), &o.1[..])));
    // This takes the place of the one in Rust.
    files.extend(runtime.map(|r| ("runtime.o", r)));
    link(&files, &[], false, out, false)
}

/// Makes a native program, and runs it at once. Gives the status that it ends with.
pub fn run(program: &mut Program, map: &SourceMap, args: &[String]) -> Result<i32, String> {
    let exe = temp_exe("run");
    build(program, map, &exe, false)?;
    let status = Command::new(&exe).args(args).status();
    let _ = std::fs::remove_file(&exe);
    let status = status.map_err(|e| format!("cannot start the program: {e}"))?;
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return Err(format!("the program was stopped by signal {signal}"));
    }
    Ok(status.code().unwrap_or(70))
}

/// How a test ended: what it printed, its status, and what it said about itself.
pub type Ending = (Vec<u8>, Option<i32>, String);

/// Runs all examples and tests without parameters, each in a process of its own. With `bench`, they
/// run one after the other and many times, and say last how many nanoseconds they took: the usual
/// time, the shortest and the longest.
pub fn test(program: &mut Program, map: &SourceMap, bench: bool) -> Result<Vec<Ending>, String> {
    let (mut tests, mut orders) = (Vec::new(), Vec::new());
    for x in program.examples.iter().filter(|x| x.params.is_empty()) {
        let expr = match (&x.clause, &x.body) {
            (Some(c), _) => {
                let span = c.expr.span;
                let mk = |kind, ty| Expr { kind, ty, span, moves: false };
                let text = format!("this example of `{}` is false: `{}`", x.name, c.text);
                let text = mk(ExprKind::Str(text), Ty::Ref(false, Box::new(Ty::Str)));
                let stop = mk(ExprKind::Builtin(Builtin::Panic, vec![text]), Ty::Never);
                let either = ExprKind::Binary(BinOp::Or, Box::new(c.expr.clone()), Box::new(stop));
                let either = Stmt::Expr(mk(either, Ty::Bool));
                mk(ExprKind::Block(vec![either], None), Ty::unit())
            }
            (_, Some(e)) => e.clone(),
            _ => continue,
        };
        orders.push(x.orders);
        tests.push(program.fns.len());
        program.fns.push(Fn {
            name: x.name.clone(),
            params: Vec::new(),
            body: Body { locals: x.locals, ty: Ty::unit(), expr },
            olds: Vec::new(),
            contracts: Vec::new(),
            own: None,
            keeps: Vec::new(),
            foreign: None,
            export: None,
            std: false,
            prelude: false,
            marks: Default::default(),
        });
    }
    if tests.is_empty() {
        return Ok(Vec::new());
    }
    let object = object_for(program, map, "ahom_start", &tests, false)?;
    let exe = temp_exe("test");
    link(&[("program.o", &object)], &program.libraries, has_windows(program), &exe, false)?;
    let next = AtomicUsize::new(0);
    let work = || {
        let mut out = Vec::new();
        loop {
            let i = next.fetch_add(1, Relaxed);
            if i >= tests.len() {
                return out;
            }
            let mut run = Command::new(&exe);
            run.env("AHOM_TEST", i.to_string());
            if orders[i] {
                run.env("AHOM_ORDERS", "1");
            }
            if bench {
                run.env("AHOM_BENCH", "1");
            }
            let ran = run.output();
            out.push((i, ran));
        }
    };
    let mut all: Vec<_> = std::thread::scope(|s| {
        let most = std::thread::available_parallelism().map_or(4, |n| n.get());
        let count = if bench { 1 } else { most.min(tests.len()) };
        let threads: Vec<_> = (0..count).map(|_| s.spawn(work)).collect();
        threads.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    let _ = std::fs::remove_file(&exe);
    all.sort_by_key(|x| x.0);
    let ending = |ran: std::io::Result<std::process::Output>| {
        let o = ran.map_err(|e| format!("cannot start the tests: {e}"))?;
        Ok((o.stdout, o.status.code(), String::from_utf8_lossy(&o.stderr).into_owned()))
    };
    all.into_iter().map(|(_, ran)| ending(ran)).collect()
}

fn temp_exe(what: &str) -> PathBuf {
    let end = std::env::consts::EXE_SUFFIX;
    let name = format!("ahom-{what}-{}-{}{end}", std::process::id(), unique());
    std::env::temp_dir().join(name)
}

fn unique() -> usize {
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    NEXT.fetch_add(1, Relaxed)
}

fn has_windows(p: &Program) -> bool {
    p.fns.iter().any(|f| f.foreign.as_ref().is_some_and(|n| n.starts_with("ahom_ui_")))
}

/// The library for windows, which is too large to be a part of `ahom`. It stands next to it, or in
/// `lib` next to its directory.
fn window_library() -> Result<PathBuf, String> {
    let name = if cfg!(windows) { "ahom_ui.lib" } else { "libahom_ui.a" };
    let exe = std::env::current_exe().map_err(|e| format!("cannot find `ahom` itself: {e}"))?;
    let exe = ahom_syntax::package::real(&exe).unwrap_or(exe);
    let mut places =
        exe.ancestors().skip(1).take(2).flat_map(|d| [d.join(name), d.join("lib").join(name)]);
    places
        .find(|p| p.exists())
        .ok_or(format!("programs with windows need `{name}`, which is not next to `ahom`"))
}

/// What the library for windows uses of the system.
const WINDOW_FLAGS: &[&str] = if cfg!(target_os = "macos") {
    &[
        "-framework",
        "AppKit",
        "-framework",
        "ApplicationServices",
        "-framework",
        "Carbon",
        "-framework",
        "CoreFoundation",
        "-framework",
        "CoreGraphics",
        "-framework",
        "CoreText",
        "-framework",
        "CoreVideo",
        "-framework",
        "Foundation",
        "-framework",
        "Metal",
        "-framework",
        "QuartzCore",
        "-lobjc",
        "-liconv",
    ]
} else if cfg!(windows) {
    &["user32.lib", "gdi32.lib", "imm32.lib", "dwmapi.lib", "uxtheme.lib", "ole32.lib"]
} else {
    &["-lgcc_s", "-lutil", "-lrt"]
};

/// Links files with the runtime. The library for `windows` has it, too.
fn link(
    files: &[(&str, &[u8])],
    libraries: &[Library],
    windows: bool,
    out: &Path,
    debug: bool,
) -> Result<(), String> {
    let runtime = if windows { Some(window_library()?) } else { None };
    let dir = std::env::temp_dir().join(format!("ahom-{}-{}", std::process::id(), unique()));
    let given = files.iter().any(|f| f.0 == "runtime.o");
    let own = if windows || given { None } else { Some(("libahom_rt.a", RUNTIME)) };
    let write = || {
        std::fs::create_dir(&dir)?;
        for (name, bytes) in files.iter().chain(&own) {
            std::fs::write(dir.join(name), bytes)?;
        }
        Ok(())
    };
    let done = write()
        .map_err(|e: std::io::Error| format!("cannot write to {}: {e}", dir.display()))
        .and_then(|()| {
            // The runtime comes last, because linkers look for names from left to right.
            let runtime = runtime.or(own.map(|own| dir.join(own.0)));
            let paths = files.iter().map(|f| dir.join(f.0)).chain(runtime);
            let more = if windows { WINDOW_FLAGS } else { &[] };
            run_linker(paths.collect(), libraries, more, out)?;
            if debug && cfg!(target_os = "macos") {
                // The program only names the files that it was made of, which are about to go.
                let to = PathBuf::from(format!("{}.dSYM", out.display()));
                let made = Command::new("dsymutil").arg(out).arg("-o").arg(&to).output();
                let made = made.map_err(|e| format!("cannot run `dsymutil`: {e}"))?;
                if !made.status.success() {
                    let text = String::from_utf8_lossy(&made.stderr);
                    return Err(format!("`dsymutil` failed:\n{text}"));
                }
            }
            Ok(())
        });
    let _ = std::fs::remove_dir_all(&dir);
    done
}

/// Links with the tools of Visual Studio, wherever they are.
#[cfg(windows)]
fn run_linker(
    files: Vec<PathBuf>,
    libraries: &[Library],
    more: &[&str],
    out: &Path,
) -> Result<(), String> {
    let target = env!("AHOM_TARGET");
    let tool = |name: &str| {
        let missing = "programs are linked with the C++ build tools of Visual Studio, and these \
                       are not found";
        let mut c = find_msvc_tools::find(target, name).ok_or(missing)?;
        c.arg("/nologo");
        Ok::<Command, String>(c)
    };
    let done = |mut c: Command| {
        let o = c.output().map_err(|e| format!("cannot run the linker: {e}"))?;
        if o.status.success() {
            return Ok(());
        }
        Err(format!("the linker failed:\n{}", String::from_utf8_lossy(&o.stdout)))
    };
    let mut objects = Vec::new();
    for f in files {
        if f.extension().is_none_or(|e| e != "c") {
            objects.push(f);
            continue;
        }
        let object = f.with_extension("c.obj");
        let mut c = tool("cl.exe")?;
        c.args(["/c", "/MD"]).arg(&f).arg(format!("/Fo{}", object.display()));
        done(c)?;
        objects.push(object);
    }
    let mut c = tool("link.exe")?;
    c.args(["/OPT:REF", "/DEFAULTLIB:msvcrt", "/SUBSYSTEM:CONSOLE"]);
    c.arg(format!("/OUT:{}", out.display())).args(objects).args(more);
    c.args([
        "kernel32.lib",
        "ntdll.lib",
        "synchronization.lib",
        "userenv.lib",
        "ws2_32.lib",
        "dbghelp.lib",
        "bcrypt.lib",
    ]);
    for l in libraries {
        if l.framework {
            return Err(format!("`{}` is a framework, which only macOS has", l.name));
        }
        c.arg(format!("{}.lib", l.name));
    }
    done(c)
}

#[cfg(not(windows))]
fn run_linker(
    files: Vec<PathBuf>,
    libraries: &[Library],
    more: &[&str],
    out: &Path,
) -> Result<(), String> {
    let mut cc = Command::new("cc");
    cc.args(files).arg("-o").arg(out).args(more);
    for l in libraries {
        if l.framework {
            cc.arg("-framework").arg(&l.name);
        } else {
            cc.arg(format!("-l{}", l.name));
        }
    }
    if cfg!(target_os = "macos") {
        // The first thread gets 512 MB of stack, which is the most that macOS allows.
        cc.args(["-Wl,-dead_strip", "-Wl,-stack_size,0x20000000"]);
        // An `ahom` for the other kind of Mac also runs here, and `cc` would not know.
        let arch = if cfg!(target_arch = "x86_64") { "x86_64" } else { "arm64" };
        cc.args(["-arch", arch]);
    } else {
        cc.args(["-Wl,--gc-sections", "-lpthread", "-ldl", "-lm"]);
    }
    let done = cc.output().map_err(|e| format!("cannot run the linker `cc`: {e}"))?;
    if done.status.success() {
        return Ok(());
    }
    Err(format!("the linker failed:\n{}", String::from_utf8_lossy(&done.stderr)))
}

/// Whether two types are the same once references are left out.
fn peeled(ty: &Ty) -> &Ty {
    match ty {
        Ty::Ref(_, to) => peeled(to),
        _ => ty,
    }
}
