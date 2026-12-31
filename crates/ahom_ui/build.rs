//! The runtime is a part of this library, and counts memory in debug builds, as in `ahom_native`.

fn main() {
    println!("cargo:rustc-check-cfg=cfg(count)");
    if std::env::var("PROFILE").is_ok_and(|p| p == "debug") {
        println!("cargo:rustc-cfg=count");
    }
}
