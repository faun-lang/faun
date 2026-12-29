// Assemble the runtime once, while building the compiler.
#[path = "../assemble.rs"]
mod assemble;

use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-changed=runtime");
    println!("cargo:rerun-if-changed=../assemble.rs");
    // Big integers can use the heap without the rest of the runtime.
    let sources = ["host", "big", "heap"]
        .map(|name| fs::read_to_string(format!("runtime/{name}.s")).unwrap());
    let all = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("host.s");
    fs::write(&all, sources.concat()).unwrap();
    assemble::assemble("host", &["--target=x86_64-none-elf", all.to_str().unwrap()]);
}
