//! Encode the runtime helpers for each target, so that a program's build only
//! copies them.
use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for (name, table) in [
        ("x86_64-linux.rs", faun_tiny_x86_64::helpers()),
        ("aarch64-macos.rs", faun_tiny_aarch64::macos_helpers()),
        ("aarch64-linux.rs", faun_tiny_aarch64::linux_helpers()),
        ("wasm32-wasi.rs", faun_tiny_wasm32::helpers()),
    ] {
        fs::write(out.join(name), table).unwrap();
    }
}
