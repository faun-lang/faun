// Assemble the position-independent heap helpers once when building tiny-core.
// The resulting compiler still writes standalone executables without a linker.
use std::{env, path::PathBuf, process::Command};

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let source = "src/core/heap.s";
    println!("cargo:rerun-if-changed={source}");
    let obj = out.join("heap.o");
    assert!(
        Command::new("as")
            .args(["--64", source, "-o"])
            .arg(&obj)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new("objcopy")
            .args(["-O", "binary", "-j", ".text"])
            .arg(obj)
            .arg(out.join("heap.bin"))
            .status()
            .unwrap()
            .success()
    );
}
