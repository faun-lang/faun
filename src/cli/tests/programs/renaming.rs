//! Tests renaming and removing files on Linux. The macOS and Windows tests have
//! their own versions.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;

use crate::support;

/// Carries out its arguments: `remove` and one name, or `rename` and two.
const PROGRAM: &str = r#"import faun.host {Host}

    main!(host) -> (
      act!(host, host.args!().drop(1).map(|arg| Str.from_utf8(arg).ok_or("?")))
      host.exit!(0)
    )

    act! : (Host, List(Str)) => {}
    act!(host, ["rename", from, to, *rest]) -> (
      said = host.files.rename!(from, to)
      host.println!("${said}")
      act!(host, rest)
    )
    act!(host, ["remove", name, *rest]) -> (
      said = host.files.remove!(name)
      host.println!("${said}")
      act!(host, rest)
    )
    act!(_, _) -> {}
    "#;

/// Creates the program, and beside it a directory with files, directories and
/// links.
fn package(target: &str) -> support::Package {
    let package = support::Package::new(&format!("renaming-{target}"), PROGRAM);
    let inside = package.entry().with_file_name("inside");
    for directory in ["sub", "empty", "full"] {
        fs::create_dir_all(inside.join(directory)).unwrap();
    }
    for file in ["a", "b", "sub/c", "full/d", "../outside"] {
        fs::write(inside.join(file), file).unwrap();
    }
    symlink("..", inside.join("up")).unwrap();
    symlink("sub", inside.join("down")).unwrap();
    symlink("../outside", inside.join("link")).unwrap();
    package
}

/// Runs each step within `inside` and compares what it prints. The WASI runtime
/// reports a path that leaves the directory as one that may not be opened.
fn check(target: &str, inside: &Path, cases: &[(&str, &str)]) {
    let mut command = std::process::Command::new(env!("CARGO_BIN_EXE_faun"));
    command
        .args(["run", "--target", target, "../main.fn", "--"])
        .args(cases.iter().flat_map(|(step, _)| step.split(' ')))
        .current_dir(inside);
    let output = command.output().unwrap();
    let said = String::from_utf8(output.stdout).unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(said.lines().count(), cases.len(), "{target}: {stderr}");
    for ((step, expected), said) in cases.iter().zip(said.lines()) {
        if target == "wasm32-wasi" && *expected == "Error(Escapes)" && said == "Error(Denied)" {
            continue;
        }
        assert_eq!(said, *expected, "{target}: {step}");
    }
}

#[test]
fn files_are_renamed_and_removed() {
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let package = package(target);
        let inside = package.entry().with_file_name("inside");
        let cases = [
            ("rename a b", "Ok({})"),
            ("rename b sub/b", "Ok({})"),
            ("rename down/b sub/c", "Ok({})"),
            ("rename none x", "Error(Missing)"),
            ("rename sub/c none/c", "Error(Missing)"),
            ("rename sub/c full", "Error(IsADirectory)"),
            ("rename full sub/c", "Error(NotADirectory)"),
            ("rename sub full", "Error(AlreadyExists)"),
            ("rename empty moved", "Ok({})"),
            ("rename link moved/link", "Ok({})"),
            ("remove moved/link", "Ok({})"),
            ("remove full/d", "Ok({})"),
            ("remove full/d", "Error(Missing)"),
            ("remove full", "Error(IsADirectory)"),
        ];
        check(target, &inside, &cases);
        assert_eq!(fs::read_to_string(inside.join("sub/c")).unwrap(), "a");
        assert!(!inside.join("a").exists() && !inside.join("b").exists());
        assert!(inside.join("moved").is_dir() && inside.join("full").is_dir());
        let outside = inside.with_file_name("outside");
        assert_eq!(fs::read_to_string(outside).unwrap(), "../outside");
    }
}

/// The paths leave through `..`, from the root and through a link, as either
/// name of a rename.
#[test]
fn paths_that_leave_are_rejected() {
    for target in ["x86_64-linux", "wasm32-wasi"] {
        let package = package(target);
        let inside = package.entry().with_file_name("inside");
        let steps = [
            "rename ../outside x",
            "rename a ../x",
            "rename a /x",
            "rename up/outside x",
            "rename a up/x",
            "rename sub/../../outside x",
            "remove ../outside",
            "remove /outside",
            "remove up/outside",
        ];
        let cases = steps.map(|step| (step, "Error(Escapes)"));
        check(target, &inside, &cases);
        assert!(inside.join("a").exists());
        assert!(inside.with_file_name("outside").exists());
        assert!(!inside.with_file_name("x").exists());
    }
}
