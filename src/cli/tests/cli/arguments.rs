//! Tests that a program receives the bytes of its arguments unchanged.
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

/// The targets whose runner passes on any bytes. The runner for WASI doesn't.
const TARGETS: [&str; 2] = ["x86_64-linux", "mos6502-sim65"];

/// The program also computes a rotation whose inferred range is wider than a
/// byte.
#[test]
fn argument_preserves_non_utf8_bytes() {
    for target in TARGETS {
        let ran = run_with_invalid(
            target,
            r#"main!(host) -> (
              turned = U8.wrap(65).rotate_left(host.args!().size() * 8)
              _ = host.stdout.write_some!([turned])
              argument = host.args!().get(1).ok_or([])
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

            app : {args: List(List(U8)), stdin: List(U8)} -> Result(Str, [NotUtf8])
            app({args, stdin: _}) -> Str.from_utf8(args.get(1).ok_or([]))",
        );
        assert_eq!(ran.status.code(), Some(0), "{target}");
        assert_eq!(ran.stdout, b"Error(NotUtf8)\n", "{target}");
        assert!(ran.stderr.is_empty(), "{target}: {ran:?}");
    }
}

/// `run!` passes the arguments to the app even if the app doesn't read them.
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

/// The arguments must stay the same whatever else the program asks of the
/// system.
#[test]
fn arguments_stay_as_they_were() {
    let package = Package::new(
        "late-arguments",
        r#"main!(host) -> (
          host.println!("${host.args!().size()}")
          opened = host.files.open!("there is no such file")
          none = opened is (
            Error(_) then "none"
            Ok(file) then held!(file)
          )
          args = host.args!().drop(1).map(|arg| Str.from_utf8(arg).ok_or(""))
          host.println!("${none} ${args}")
          host.exit!(0)
        )

        import faun.host {InputFile}

        held! : InputFile => Str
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

#[test]
fn options_after_the_file_are_the_programs() {
    let package = Package::new(
        "own-options",
        r#"main!(host) -> (
          host.println!(host.args!().drop(1).map(|arg| "${arg}").inspect())
          host.exit!(0)
        )"#,
    );
    let entry = package.entry();
    let entry = entry.to_str().unwrap();
    let run = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(args)
            .output()
            .unwrap();
        String::from_utf8(output.stdout).unwrap()
    };
    let plain = run(&["run", entry, "--", "--name", "bob", "--help"]);
    assert_eq!(plain, run(&["run", entry, "--name", "bob", "--help"]));
    assert_eq!(
        plain,
        run(&[
            "run",
            "--target",
            "x86_64-linux",
            entry,
            "--name",
            "bob",
            "--help"
        ])
    );
    assert!(plain.contains("[45, 45, 110"), "{plain}");
}
