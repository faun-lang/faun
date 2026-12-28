// Assemble the position-independent runtime helpers once when building tiny-core.
// The resulting compiler still writes standalone executables without a linker.
use std::{env, path::PathBuf, process::Command};

fn main() {
    catalogue::generate();
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let sources = ["host", "collect", "big", "heap"].map(|s| format!("src/core/{s}.s"));
    for source in &sources {
        println!("cargo:rerun-if-changed={source}");
    }
    // Collect at every small allocation to find a pointer that the roots miss.
    println!("cargo:rerun-if-env-changed=TINY_STRESS");
    let stress = env::var_os("TINY_STRESS").map(|_| ["--defsym", "STRESS=1"]);
    let obj = out.join("host.o");
    assert!(
        Command::new("as")
            .arg("--64")
            .args(stress.iter().flatten())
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
            .arg(out.join("host.bin"))
            .status()
            .unwrap()
            .success()
    );
}

mod catalogue;
#[path = "src/core/hash.rs"]
mod hash;
