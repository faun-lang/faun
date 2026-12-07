//! Tests that a program reads its arguments as text, and what becomes of one
//! that is not.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod support;

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::process::{Command, Output};

use support::Package;

/// Runs `program` with a first argument that is not UTF-8.
fn run_with_invalid(target: &str, program: &str) -> Output {
    let package = Package::new("invalid-argument", program);
    Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["run", "--target", target])
        .arg(package.entry())
        .arg("--")
        .arg(OsStr::from_bytes(b"b\xFFd"))
        .output()
        .unwrap()
}

/// The targets whose runner passes any bytes on, as WASI's does not.
const TARGETS: [&str; 2] = ["x86_64-linux", "mos6502-sim65"];

#[test]
fn program_ends_where_argument_is_not_text() {
    for target in TARGETS {
        let ended = run_with_invalid(
            target,
            r#"main!(host) -> (
              host.println!("${host.args.len()}")
              host.exit!(0)
            )"#,
        );
        assert_eq!(ended.status.code(), Some(1), "{target}");
        assert_eq!(ended.stdout, b"", "{target}");
        let said = b"error: this argument is not valid UTF-8: b\xFFd\n";
        assert_eq!(ended.stderr, said, "{target}");
    }
}

/// `run!` passes the app its arguments whether or not it reads them.
#[test]
fn unread_argument_need_not_be_text() {
    for target in TARGETS {
        let ran = run_with_invalid(
            target,
            "main!(host) -> host.run!(app)

             app : {args: List(Str)} -> Nat
             app(_) -> 7",
        );
        assert_eq!(ran.status.code(), Some(0), "{target}");
        assert_eq!(ran.stdout, b"7\n", "{target}");
    }
}

/// Only the host module can look inside what the system passed.
#[test]
fn program_cannot_read_unchecked_arguments() {
    for read in ["host.passed.get(0)", "host.passed is Passed(bytes)"] {
        let program = format!("main!(host) -> (\n  x = {read}\n  host.exit!(0)\n)");
        let refused = run_with_invalid("x86_64-linux", &program);
        assert_eq!(refused.status.code(), Some(1), "{read}");
        let said = String::from_utf8_lossy(&refused.stderr);
        assert!(said.starts_with("error: "), "{read}: {said}");
        assert!(!said.contains("compiler bug"), "{read}: {said}");
    }
}
