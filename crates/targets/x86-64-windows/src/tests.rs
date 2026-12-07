//! Tests that need no Windows. `crates/cli/tests/windows.rs` runs programs.

use faun_core::ir::evaluate::{Config, RejectHost, evaluate};
use faun_core::ir::{Class, Program};
use faun_core::targets::Target;

use crate::X86_64Windows;

const ADDRESS_BYTES: usize = 8 * 64;

/// Splits `command` as a program's start does.
fn split(command: &str) -> Vec<String> {
    let units: Vec<u8> = command
        .encode_utf16()
        .chain([0])
        .flat_map(u16::to_le_bytes)
        .collect();
    let (mut program, main) = Program::new("main");
    let split = crate::arguments::define(&mut program);
    let run = program.declare("run", &[], &[Class::Word]);
    program.define(main, |b, _| b.ret(&[]));
    let addresses = program.global(&[0; ADDRESS_BYTES]);
    let text = program.global(&[0; 1024]);
    program.define(run, |b, _| {
        let command = b.data(&units);
        let pointers = [command, addresses, text].map(|data| b.address_of(data));
        let count = b.call_one(split, &pointers);
        b.ret(&[count]);
    });
    let done = evaluate(&program, run, &[], Config::default(), &mut RejectHost).unwrap();
    let count = usize::try_from(&done.returned().unwrap()[0]).unwrap();
    let address = |at: usize| {
        let bytes = &done.globals[at * 8..at * 8 + 8];
        usize::try_from(u64::from_le_bytes(bytes.try_into().unwrap())).unwrap()
    };
    (0..count)
        .map(|at| {
            // The first argument is at the start of the text.
            let start = ADDRESS_BYTES + address(at) - address(0);
            let bytes = done.globals[start..].split(|&byte| byte == 0);
            String::from_utf8(bytes.into_iter().next().unwrap().to_vec()).unwrap()
        })
        .collect()
}

/// The rules are Microsoft's, from "Parsing C command-line arguments".
#[test]
fn command_line_splits_as_c_does() {
    for (command, expected) in [
        (r"p", &["p"][..]),
        (r"p a  b\c", &["p", "a", r"b\c"]),
        ("p a\tb ", &["p", "a", "b"]),
        (r#"p "a b" c"#, &["p", "a b", "c"]),
        (r#"p "" x"#, &["p", "", "x"]),
        (r#"p "ab\"c" "\\" d"#, &["p", "ab\"c", r"\", "d"]),
        (r#"p a\\\b d"e f"g h"#, &["p", r"a\\\b", "de fg", "h"]),
        (r#"p a\\\"b c d"#, &["p", r#"a\"b"#, "c", "d"]),
        (r#"p a\\\\"b c" d e"#, &["p", r"a\\b c", "d", "e"]),
        (r#"p "a""b" c"#, &["p", "a\"b", "c"]),
        (r"p end\", &["p", r"end\"]),
        // The program's own name takes a backslash as it is.
        (r#""C:\my dir\" x"#, &[r"C:\my dir\", "x"]),
        (r"C:\dir\p.exe x", &[r"C:\dir\p.exe", "x"]),
        (
            "p \u{e9}\u{20ac}\u{1f600}",
            &["p", "\u{e9}\u{20ac}\u{1f600}"],
        ),
    ] {
        assert_eq!(split(command), expected, "{command}");
    }
}

#[test]
fn image_has_pe_headers_and_only_used_imports() {
    let image = X86_64Windows.emit(&faun_core::programs::hello_world());
    assert_eq!(&image[..2], b"MZ");
    assert_eq!(&image[64..70], b"PE\0\0\x64\x86");
    assert_eq!(image.len() % 0x200, 0);
    let holds = |name: &[u8]| image.windows(name.len()).any(|part| part == name);
    assert!(holds(b"WriteFile\0") && holds(b"ExitProcess\0"));
    assert!(!holds(b"NtCreateFile\0") && !holds(b"ProcessPrng\0"));
}

#[test]
fn build_repeats() {
    let build = || X86_64Windows.emit(&faun_core::programs::hello_world());
    assert_eq!(build(), build());
}
