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

/// The bytes reported are an argument's, though another list of bytes in the
/// program holds a rotation, which Barb's ranges bound wider than a byte.
#[test]
fn program_ends_where_argument_is_not_text_beside_rotated_bytes() {
    for target in TARGETS {
        let ended = run_with_invalid(
            target,
            r#"main!(host) -> (
              turned = U8.wrap(65).rotate_left(host.argument_count * 8)
              _ = host.stdout.write!([turned])
              host.println!("${host.args.len()}")
              host.exit!(0)
            )"#,
        );
        assert_eq!(ended.status.code(), Some(1), "{target}");
        assert_eq!(ended.stdout, b"A", "{target}");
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

/// The arguments outlast whatever else a program asks of the system.
#[test]
fn arguments_stay_as_they_were() {
    let package = Package::new(
        "late-arguments",
        r#"main!(host) -> (
          host.println!("${host.argument_count}")
          opened = host.files.open!("there is no such file", Read)
          none = opened is (
            Err(_) then "none"
            Ok(file) then held!(file)
          )
          host.println!("${none} ${host.args.drop(1)}")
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
