//! Compiles the runtime of native programs, so that `ahom` can carry it along.

use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=src/rt.rs");
    let out = std::env::var("OUT_DIR").unwrap() + "/libahom_rt.a";
    let rustc = std::env::var("RUSTC").unwrap_or("rustc".into());
    let target = std::env::var("TARGET").unwrap();
    println!("cargo:rustc-env=AHOM_TARGET={target}");
    println!("cargo:rustc-check-cfg=cfg(count)");
    // Debug builds of `ahom` make programs that can tell whether they lose memory.
    let count: &[&str] = if std::env::var("PROFILE").is_ok_and(|p| p == "debug") {
        &["--cfg", "count"]
    } else {
        &[]
    };
    let done = Command::new(rustc)
        .args(["--check-cfg", "cfg(count)"])
        .args(count)
        .args(["--crate-name", "ahom_rt", "--crate-type", "staticlib", "--edition", "2024"])
        .args(["-C", "opt-level=3", "-C", "panic=abort", "-C", "strip=symbols", "-C", "lto=fat"])
        .args(["--target", &target, "-o", &out, "src/rt.rs"])
        .status()
        .expect("rustc runs");
    assert!(done.success(), "the runtime compiles");
}
