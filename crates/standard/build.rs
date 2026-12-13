//! Build the checked standard library from the sources embedded in faun-frontend.

use std::path::PathBuf;
use std::{env, fs};

const STACK: usize = 512 << 20;

fn main() {
    // Cargo already tracks the frontend build dependency and its embedded sources.
    println!("cargo::rerun-if-changed=build.rs");
    let snapshot = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(faun_frontend::standard_snapshot)
        .expect("the checking thread starts")
        .join()
        .expect("checking the standard library does not panic")
        .unwrap_or_else(|error| panic!("the standard library failed to compile: {error}"));
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    fs::write(out.join("standard.snapshot"), snapshot).expect("OUT_DIR is writable");
}
