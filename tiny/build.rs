// Assemble the position-independent runtime helpers once when building tiny-core.
// The resulting compiler still writes standalone executables without a linker.
use std::{env, path::PathBuf, process::Command};

fn main() {
    catalogue::generate();
    for name in ["heap", "host"] {
        assemble(name);
    }
}

fn assemble(name: &str) {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let source = format!("src/core/{name}.s");
    println!("cargo:rerun-if-changed={source}");
    let obj = out.join(format!("{name}.o"));
    assert!(
        Command::new("as")
            .args(["--64", &source, "-o"])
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
#[allow(
    dead_code,
    reason = "Step operands are serialized by Debug for the compiler"
)]
#[path = "src/core/facts.rs"]
mod facts;
mod intrinsics;
#[path = "src/core/peano.rs"]
mod peano;
mod recipes;
#[path = "src/core/recognize.rs"]
mod recognize;
