//! Compile the shared runtime once for each system while building the target.
use std::{env, fs, path::PathBuf, process::Command};

fn main() {
    println!("cargo:rerun-if-changed=../runtime");
    println!("cargo:rerun-if-changed=../assemble.rs");
    println!("cargo:rerun-if-env-changed=TINY_STRESS");
    if env!("CARGO_PKG_NAME") == "faun-tiny-x86-64" {
        // Faun calls can leave the stack aligned to just eight bytes.
        assemble(
            "linux",
            &["--target=x86_64-none-elf", "-mstack-alignment=8", "-Os"],
        );
    } else {
        // macOS keeps x18 for itself.
        let arm = [
            "--target=aarch64-none-elf",
            "-mcmodel=tiny",
            "-ffixed-x18",
            "-O2",
        ];
        assemble("linux", &arm);
        assemble("macos", &[arm.as_slice(), &["-DMACOS"]].concat());
    }
}

/// Compile a source file, and write `<name>.bin` to `OUT_DIR`. The code comes
/// from an ELF file, whichever system it's for, and has to stand alone.
fn assemble(name: &str, arguments: &[&str]) {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let object = out.join(format!("{name}.o"));
    let mut clang = Command::new("clang");
    clang.args(arguments).args([
        "-Wall",
        "-Werror",
        "-ffreestanding",
        "-fno-asynchronous-unwind-tables",
        "-fomit-frame-pointer",
        // Keep constants and tables out of other sections.
        "-fno-jump-tables",
        "-fno-vectorize",
        "-fno-slp-vectorize",
    ]);
    if env::var_os("TINY_STRESS").is_some() {
        clang.arg("-DSTRESS");
    }
    clang
        .args(["-c", "../runtime/runtime.c", "-o"])
        .arg(&object);
    let status = clang.status().expect("building the runtime needs clang");
    assert!(status.success(), "{clang:?} failed");
    fs::write(
        out.join(format!("{name}.bin")),
        code(&fs::read(object).unwrap()),
    )
    .unwrap();
}

/// The section with code. Everything it refers to must be inside it.
fn code(elf: &[u8]) -> &[u8] {
    let number = |at: usize, size: usize| {
        let bytes = elf[at..at + size].iter().rev();
        bytes.fold(0, |n, &byte| n << 8 | usize::from(byte))
    };
    let (table, size, count) = (number(40, 8), number(58, 2), number(60, 2));
    let sections = (0..count).map(|i| table + i * size);
    let mut found = None;
    for section in sections {
        let (kind, flags) = (number(section + 4, 4), number(section + 8, 8));
        assert!(kind != 4 && kind != 9, "the runtime has a relocation");
        let (start, len) = (number(section + 24, 8), number(section + 32, 8));
        // SHF_ALLOC and SHF_EXECINSTR
        if flags & 6 == 6 && len > 0 {
            assert!(found.is_none(), "the runtime has two sections of code");
            found = Some(&elf[start..start + len]);
        }
    }
    found.expect("the runtime has code")
}
