// Assemble the runtime once, while building the compiler.
#[path = "../assemble.rs"]
mod assemble;

use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-changed=runtime");
    println!("cargo:rerun-if-changed=../assemble.rs");
    // The heap comes last because some programs need only that part.
    let sources = ["host", "collect", "big", "heap"]
        .map(|name| fs::read_to_string(format!("runtime/{name}.s")).unwrap());
    let all = PathBuf::from(env::var_os("OUT_DIR").unwrap()).join("host.s");
    // Collect at every small allocation to find a pointer that the roots miss.
    println!("cargo:rerun-if-env-changed=TINY_STRESS");
    let stress = env::var_os("TINY_STRESS").map_or("", |_| ".set STRESS, 1\n");
    fs::write(&all, stress.to_owned() + &sources.concat()).unwrap();
    assemble::assemble("host", &["--target=x86_64-none-elf", all.to_str().unwrap()]);
}
