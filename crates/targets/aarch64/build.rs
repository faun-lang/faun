//! Decides whether the conformance tests can run what this target builds.
//!
//! On an Apple Silicon Mac they run it directly. Elsewhere they run it only
//! when `FAUN_AARCH64_RUNNER` names a command that runs an image, for
//! example by copying it to a Mac.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(runs_images)");
    println!("cargo::rerun-if-env-changed=FAUN_AARCH64_RUNNER");
    let native = std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos")
        && std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("aarch64");
    if native || std::env::var_os("FAUN_AARCH64_RUNNER").is_some() {
        println!("cargo::rustc-cfg=runs_images");
    }
}
