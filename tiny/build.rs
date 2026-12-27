// Assemble the position-independent runtime helpers once when building tiny-core.
// The resulting compiler still writes standalone executables without a linker.
use std::{env, path::PathBuf, process::Command};

fn main() {
    catalogue::generate();
    for name in ["heap", "host"] {
        assemble(name);
    }
    runtime();
}

// Compile the runtime of `src/fast` to a flat image at a fixed address, and
// list where its routines are.
fn runtime() {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for name in ["runtime.c", "stubs.s", "runtime.ld"] {
        println!("cargo:rerun-if-changed=src/fast/{name}");
    }
    let run = |command: &mut Command| assert!(command.status().unwrap().success());
    let elf = out.join("runtime.elf");
    run(Command::new("cc")
        .args(["-O2", "-ffreestanding", "-fno-pic", "-no-pie", "-static"])
        .args([
            "-mgeneral-regs-only",
            "-mno-red-zone",
            "-fno-stack-protector",
        ])
        .args(["-fno-asynchronous-unwind-tables", "-fcf-protection=none"])
        .args(["-fno-tree-loop-distribute-patterns", "-nostdlib"])
        .args(["-Wl,--build-id=none", "-Wl,-T,src/fast/runtime.ld"])
        .args(["src/fast/stubs.s", "src/fast/runtime.c", "-o"])
        .arg(&elf));
    run(Command::new("objcopy")
        .args(["-O", "binary", "-j", ".text"])
        .arg(&elf)
        .arg(out.join("runtime.bin")));
    let symbols = Command::new("nm").arg(&elf).output().unwrap();
    let mut table = String::new();
    for line in String::from_utf8(symbols.stdout).unwrap().lines() {
        let mut parts = line.split(' ');
        let (address, name) = (parts.next().unwrap(), parts.next_back().unwrap());
        if let Some(name) = name
            .strip_prefix("at_")
            .or((name == "spill").then_some(name))
        {
            let name = name.to_uppercase();
            table += &format!("pub(crate) const {name}: u32 = 0x{address};\n");
        }
    }
    std::fs::write(out.join("runtime.rs"), table).unwrap();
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
#[allow(dead_code, reason = "Length facts are consumed by the compiler")]
#[path = "src/core/facts.rs"]
mod facts;
mod intrinsics;
#[path = "src/core/peano.rs"]
mod peano;
#[path = "src/core/recognize.rs"]
mod recognize;
