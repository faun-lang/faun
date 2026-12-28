//! Turns the runtime of a target into the bytes of its code, with clang. The
//! build script of each target includes this file.
use std::{env, fs, path::PathBuf, process::Command};

/// Compile a source file, and write `<name>.bin` to `OUT_DIR`. The code comes
/// from an ELF file, whichever system it's for, and has to stand alone.
pub(crate) fn assemble(name: &str, arguments: &[&str]) {
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let object = out.join(format!("{name}.o"));
    let mut clang = Command::new("clang");
    clang.args(arguments).arg("-c").arg("-o").arg(&object);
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
