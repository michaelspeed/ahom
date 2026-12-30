//! Makes a native program from a checked one. Cranelift writes the machine code, and the runtime
//! in `rt.rs` does what is easier to say in Rust.

mod builtins;
mod contract;
mod data;
mod expr;
mod frame;
mod layout;
mod pattern;
mod scan;

use ahom_check::tir::{Library, Program};
use ahom_check::ty::Ty;
use ahom_syntax::SourceMap;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::path::{Path, PathBuf};
use std::process::Command;

static RUNTIME: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/libahom_rt.a"));

/// Gives the bytes of an object file, whose function `start` runs the program. The program is only
/// marked, not changed.
pub fn object(program: &mut Program, map: &SourceMap, start: &str) -> Result<Vec<u8>, String> {
    let scan = scan::scan(program);
    let mut flags = settings::builder();
    let mut set = |name, value| flags.set(name, value).map_err(|e| e.to_string());
    set("opt_level", "speed")?;
    set("is_pic", "true")?;
    set("preserve_frame_pointers", "true")?;
    // The stack is one large piece that nothing else uses, and calls look after its end.
    set("enable_probestack", "false")?;
    if !cfg!(debug_assertions) {
        set("enable_verifier", "false")?;
    }
    let isa = cranelift_codegen::isa::lookup_by_name(env!("AHOM_TARGET"))
        .map_err(|e| e.to_string())?
        .finish(settings::Flags::new(flags))
        .map_err(|e| e.to_string())?;
    let names = cranelift_module::default_libcall_names();
    let mut builder = ObjectBuilder::new(isa, "ahom", names).map_err(|e| e.to_string())?;
    // Lets the linker leave out what nothing uses.
    builder.per_function_section(true);
    let module = ObjectModule::new(builder);
    let mut cx = data::Cx::new(program, map, module, scan);
    cx.program(start)?;
    let mut made = cx.module.finish();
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

/// Writes a program that can run on its own to `out`.
pub fn build(program: &mut Program, map: &SourceMap, out: &Path) -> Result<(), String> {
    let object = object(program, map, "ahom_start")?;
    link(&[("program.o", &object)], &program.libraries, out)
}

/// Puts many programs into one file, for the tests. The environment variable `AHOM_PROGRAM` picks
/// one by its number, and `ahom_start_N` starts it. Systems look at every new file before it runs,
/// which takes longer than all the rest.
pub fn bundle(objects: &[(usize, Vec<u8>)], out: &Path) -> Result<(), String> {
    let names: Vec<String> = objects.iter().map(|(i, _)| format!("{i}.o")).collect();
    let mut c = String::from("#include <stdlib.h>\n");
    for (i, _) in objects {
        c += &format!("long ahom_start_{i}(void);\n");
    }
    c += "long ahom_start(void) {\n    switch (atoi(getenv(\"AHOM_PROGRAM\"))) {\n";
    for (i, _) in objects {
        c += &format!("    case {i}: return ahom_start_{i}();\n");
    }
    c += "    }\n    return 70;\n}\n";
    let mut files: Vec<(&str, &[u8])> = vec![("choose.c", c.as_bytes())];
    files.extend(names.iter().zip(objects).map(|(n, o)| (n.as_str(), &o.1[..])));
    link(&files, &[], out)
}

/// Makes a native program, and runs it at once. Gives the status that it ends with.
pub fn run(program: &mut Program, map: &SourceMap) -> Result<i32, String> {
    let name = format!("ahom-run-{}-{}", std::process::id(), unique());
    let exe = std::env::temp_dir().join(name);
    build(program, map, &exe)?;
    let status = Command::new(&exe).status();
    let _ = std::fs::remove_file(&exe);
    let status = status.map_err(|e| format!("cannot start the program: {e}"))?;
    #[cfg(unix)]
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&status) {
        return Err(format!("the program was stopped by signal {signal}"));
    }
    Ok(status.code().unwrap_or(70))
}

fn unique() -> usize {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

/// Links files with the runtime.
fn link(files: &[(&str, &[u8])], libraries: &[Library], out: &Path) -> Result<(), String> {
    let dir = std::env::temp_dir().join(format!("ahom-{}-{}", std::process::id(), unique()));
    let write = || {
        std::fs::create_dir(&dir)?;
        // The runtime comes last, because linkers look for names from left to right.
        for (name, bytes) in files.iter().chain(&[("libahom_rt.a", RUNTIME)]) {
            std::fs::write(dir.join(name), bytes)?;
        }
        Ok(())
    };
    let done = write()
        .map_err(|e: std::io::Error| format!("cannot write to {}: {e}", dir.display()))
        .and_then(|()| {
            let paths = files.iter().map(|f| dir.join(f.0)).chain([dir.join("libahom_rt.a")]);
            run_linker(paths.collect(), libraries, out)
        });
    let _ = std::fs::remove_dir_all(&dir);
    done
}

fn run_linker(files: Vec<PathBuf>, libraries: &[Library], out: &Path) -> Result<(), String> {
    let mut cc = Command::new("cc");
    cc.args(files).arg("-o").arg(out);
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
