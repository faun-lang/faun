//! Checks the built-in standard library once and writes the snapshot the
//! reference runs read, as the command's build does.

use std::path::PathBuf;
use std::{env, fs};

const STACK: usize = 512 << 20;

fn main() {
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
