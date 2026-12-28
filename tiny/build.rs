// Assemble the position-independent runtime helpers once when building tiny-core.
// The resulting compiler still writes standalone executables without a linker.
use std::{env, path::PathBuf, process::Command};

fn main() {
    catalogue::generate();
    assemble("heap", &["heap"]);
    assemble("host", &["host", "big"]);
}

// Join the sources into one file of machine code.
fn assemble(name: &str, sources: &[&str]) {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let sources: Vec<_> = sources.iter().map(|s| format!("src/core/{s}.s")).collect();
    for source in &sources {
        println!("cargo:rerun-if-changed={source}");
    }
    let obj = out.join(format!("{name}.o"));
    assert!(
        Command::new("as")
            .arg("--64")
            .args(&sources)
            .arg("-o")
            .arg(&obj)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new("objcopy")
            .args(["-O", "binary", "-j", ".text"])
            .arg(obj)
            .arg(out.join(format!("{name}.bin")))
            .status()
            .unwrap()
            .success()
    );
}

mod catalogue;
#[allow(dead_code, reason = "Length facts are consumed by the compiler")]
#[path = "src/core/facts.rs"]
mod facts;
mod intrinsics;
