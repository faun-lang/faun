//! Arguments carry bytes through to the application.
#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::process::{Command, Output};

use crate::support::Package;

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

/// Checks the argument beside a rotation whose inferred range is wider than a byte.
#[test]
fn argument_preserves_non_utf8_bytes() {
    for target in TARGETS {
        let ran = run_with_invalid(
            target,
            r#"main!(host) -> (
              args = host.args!()
              turned = U8.wrap(65).rotate_left(args.size() * 8)
              _ = host.stdout.write_some!([turned])
              args = host.args!()
              argument = args.get(1).ok_or([])
              host.println!("${argument}")
              host.exit!(0)
            )"#,
        );
        assert_eq!(ran.status.code(), Some(0), "{target}");
        assert_eq!(ran.stdout, b"A[98, 255, 100]\n", "{target}");
        assert!(ran.stderr.is_empty(), "{target}: {ran:?}");
    }
}

#[test]
fn stdin_runner_passes_non_utf8_arguments() {
    for target in TARGETS {
        let ran = run_with_invalid(
            target,
            r"main!(host) -> host.run_stdin!(app)

            app : {args: List(List(U8)), stdin: List(U8)} -> Result(Str, [InvalidUtf8])
            app({args, stdin: _}) -> Str.from_utf8(args.get(1).ok_or([]))",
        );
        assert_eq!(ran.status.code(), Some(0), "{target}");
        assert_eq!(ran.stdout, b"Error(InvalidUtf8)\n", "{target}");
        assert!(ran.stderr.is_empty(), "{target}: {ran:?}");
    }
}

/// `run!` passes the app its arguments whether or not it reads them.
#[test]
fn unread_argument_need_not_be_text() {
    for target in TARGETS {
        let ran = run_with_invalid(
            target,
            "main!(host) -> host.run!(app)

             app : {args: List(List(U8))} -> Nat
             app(_) -> 7",
        );
        assert_eq!(ran.status.code(), Some(0), "{target}");
        assert_eq!(ran.stdout, b"7\n", "{target}");
    }
}

/// The arguments outlast whatever else a program asks of the system.
#[test]
fn arguments_stay_as_they_were() {
    let package = Package::new(
        "late-arguments",
        r#"main!(host) -> (
          args = host.args!()
          host.println!("${args.size()}")
          opened = host.files.open!("there is no such file", Read)
          none = opened is (
            Error(_) then "none"
            Ok(file) then held!(file)
          )
          args = host.args!()
          args = args.drop(1).map(|arg| Str.from_utf8(arg).ok_or(""))
          host.println!("${none} ${args}")
          host.exit!(0)
        )

        import std.host {File, Mode.*}

        held! : File => Str
        held!(file) -> (
          _ = file.close!()
          "some"
        )"#,
    );
    for target in ["x86_64-linux", "wasm32-wasi", "mos6502-sim65"] {
        let ran = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["run", "--target", target])
            .arg(package.entry())
            .args(["--", "first", "", "é x", "last"])
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&ran.stdout);
        let expected = "5\nnone [\"first\", \"\", \"é x\", \"last\"]\n";
        assert_eq!(said, expected, "{target}: {ran:?}");
    }
}
