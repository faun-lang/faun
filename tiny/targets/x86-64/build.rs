// Assemble the runtime once, while building the compiler.
use std::{env, path::PathBuf, process::Command};

fn main() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    // The heap comes last because some programs need only that part.
    let sources = ["host", "collect", "big", "heap"].map(|s| format!("runtime/{s}.s"));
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
