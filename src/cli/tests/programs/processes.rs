//! The environment a program is started with.

#![cfg(all(target_arch = "x86_64", target_os = "linux"))]

use crate::support;
use crate::support::Package;

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn program(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/processes")
        .join(name)
}

/// A program built to run in a directory of its own.
struct Built(Package);

impl Built {
    fn new(name: &str) -> Self {
        Self::for_target(name, "x86_64-linux")
    }

    fn for_target(name: &str, target: &str) -> Self {
        let directory = Package::empty(name);
        let status = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["build", "--target", target])
            .arg(format!(
                "--output={}",
                directory.root().join("program").display()
            ))
            .arg(program(name))
            .status()
            .unwrap();
        assert!(status.success(), "{name} builds");
        Self(directory)
    }

    /// Runs a script in the program's directory, with the program's path in
    /// place of each `{}`, and returns what it wrote.
    fn run_with(&self, script: &str) -> String {
        let output = Command::new("/bin/sh")
            .arg("-c")
            .arg(script.replace("{}", "./program"))
            .current_dir(self.0.root())
            .env("HOME", "/home/person")
            .stdin(Stdio::null())
            .output()
            .unwrap();
        let written = String::from_utf8(output.stdout).unwrap();
        assert!(output.status.success(), "{written}");
        written
    }
}

#[test]
fn environment_is_what_was_passed() {
    let expected = " [Ok([111, 110, 101]), Ok([]), Error(Missing), Error(Missing), Ok([49])]\n\
                    0 [Error(Missing), Error(Missing), Error(Missing), Error(Missing), Error(Missing)]\n";
    let native = Built::new("environment.fn");
    let written = native.run_with("env -i A=one EMPTY= TWICE=1 {}; env -i {}");
    assert_eq!(written, format!("3{expected}"));
    let portable = Built::for_target("environment.fn", "wasm32-wasi");
    let written = portable.run_with(
        "wasmtime run --env A=one --env EMPTY= --env TWICE=1 {}.wasm; wasmtime run {}.wasm",
    );
    assert_eq!(written, format!("3{expected}"));
}
