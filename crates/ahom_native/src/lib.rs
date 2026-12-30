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

use ahom_check::tir::Program;
use ahom_check::ty::Ty;
use ahom_syntax::SourceMap;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::path::Path;
use std::process::Command;

static RUNTIME: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/libahom_rt.a"));

/// Gives the text of an object file. The program is only marked, not changed.
pub fn object(program: &mut Program, map: &SourceMap) -> Result<Vec<u8>, String> {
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
    cx.program()?;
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
    let object = object(program, map)?;
    let dir = std::env::temp_dir().join(format!("ahom-{}-{}", std::process::id(), unique()));
    let write = |name: &str, bytes: &[u8]| {
        let path = dir.join(name);
        std::fs::write(&path, bytes).map(|()| path)
    };
    let made = std::fs::create_dir(&dir)
        .and_then(|()| Ok((write("program.o", &object)?, write("libahom_rt.a", RUNTIME)?)))
        .map_err(|e| format!("cannot write to {}: {e}", dir.display()));
    let done = made.and_then(|(object, runtime)| link(&object, &runtime, out));
    let _ = std::fs::remove_dir_all(&dir);
    done
}

fn unique() -> usize {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

fn link(object: &Path, runtime: &Path, out: &Path) -> Result<(), String> {
    let mut cc = Command::new("cc");
    cc.arg(object).arg(runtime).arg("-o").arg(out);
    if cfg!(target_os = "macos") {
        cc.arg("-Wl,-dead_strip");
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
