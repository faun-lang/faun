//! Checks the built-in standard library once, as the compiler is built, and
//! writes the result to `OUT_DIR` as a snapshot, so the command need not
//! check the library in every compile.

use std::path::PathBuf;
use std::{env, fs};

#[path = "src/stack.rs"]
mod stack;

fn main() {
    let snapshot = stack::run(faun_frontend::standard_snapshot)
        .unwrap_or_else(|error| panic!("the standard library failed to compile: {error}"));
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    fs::write(out.join("standard.snapshot"), snapshot).expect("OUT_DIR is writable");
}
