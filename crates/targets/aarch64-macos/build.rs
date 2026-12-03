//! Whether the shared conformance tests can run what this target builds:
//! on an Apple Silicon Mac they run it where they are, and elsewhere only
//! where `FAUN_AARCH64_RUNNER` names a command that runs an image there,
//! such as one copying it to a Mac.

fn main() {
    println!("cargo::rustc-check-cfg=cfg(runs_images)");
    println!("cargo::rerun-if-env-changed=FAUN_AARCH64_RUNNER");
    let native = std::env::var("CARGO_CFG_TARGET_OS").as_deref() == Ok("macos")
        && std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("aarch64");
    if native || std::env::var_os("FAUN_AARCH64_RUNNER").is_some() {
        println!("cargo::rustc-cfg=runs_images");
    }
}
