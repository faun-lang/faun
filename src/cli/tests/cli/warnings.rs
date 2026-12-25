//! Tests what `faun` does with a program that has warnings. The warnings
//! themselves are tested in `tests/warned/`.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Mutex;

use crate::support;
use crate::support::{Package, Ran};

const WARNED: &str = "main!(host) -> (\n  unread = 3\n  host.println!(\"ran\")\n  host.exit!(0)\n)\n\nexpect 1 + 1 == 2\n";

fn faun(name: &str, options: &[&str]) -> Ran {
    let package = Package::new(name, WARNED);
    support::faun(options, &package.entry(), &[], b"")
}

#[test]
fn warned_program_runs() {
    let ran = faun("warned-run", &["run"]);
    assert_eq!(ran.status, Some(0));
    assert_eq!(ran.stdout, "ran\n");
    assert!(
        ran.stderr
            .starts_with("warning: this binding of `unread` is unused\n")
    );
}

#[test]
fn warned_package_is_tested() {
    let ran = faun("warned-test", &["test"]);
    assert_eq!(ran.status, Some(0));
    assert_eq!(ran.stdout, "1 expectation passes\n");
    assert_eq!(ran.stderr.matches("warning: ").count(), 1);
}

#[test]
fn denied_warnings_fail() {
    for command in ["check", "run", "test"] {
        let ran = faun("warned-denied", &[command, "--deny-warnings"]);
        assert_eq!(ran.status, Some(1), "{command}");
        assert_eq!(ran.stdout, "", "{command}");
        let (warning, error) = ran.stderr.split_once("error: ").expect("an error");
        assert!(warning.starts_with("warning: "), "{command}");
        assert_eq!(
            error,
            "the package has warnings\n  = note: `--deny-warnings` makes a warning a failure\n"
        );
    }
}

#[test]
fn warning_is_yellow() {
    let package = Package::new("warned-color", WARNED);
    let output = Command::new(env!("CARGO_BIN_EXE_faun"))
        .arg("check")
        .arg(package.entry())
        .env("FORCE_COLOR", "1")
        .output()
        .unwrap();
    assert!(output.stderr.starts_with(b"\x1b[1;33mwarning\x1b[0m"));
}

/// A module that isn't a program by itself fails with an error, which this test
/// ignores. The module is checked as part of the program that imports it.
#[test]
fn repository_has_no_warnings() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut programs = Vec::new();
    for directory in [
        "examples",
        "src/frontend/tests",
        "src/machine/tests",
        "src/cli/tests/probes",
        "src/cli/tests/workloads",
    ] {
        collect_programs(&root.join(directory), &mut programs);
    }
    assert!(programs.len() >= 300, "{}", programs.len());
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let warned = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for some in programs.chunks(programs.len().div_ceil(threads)) {
            scope.spawn(|| {
                for said in some.iter().filter_map(|program| warnings_of(program)) {
                    warned.lock().unwrap().push(said);
                }
            });
        }
    });
    let warned = warned.into_inner().unwrap();
    assert!(warned.is_empty(), "{}", warned.join("\n"));
}

fn collect_programs(directory: &Path, programs: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            collect_programs(&path, programs);
        } else if path.extension() == Some(OsStr::new("fn")) {
            programs.push(path);
        }
    }
}

fn warnings_of(program: &Path) -> Option<String> {
    let is_in = |name: &str| program.iter().any(|part| part == name);
    let target = if is_in("nes") {
        "mos6502-nes"
    } else if is_in("mkr1010") {
        "armv6m-mkr1010"
    } else {
        "x86_64-linux"
    };
    let checked = support::faun(&["check", "--target", target], program, &[], b"");
    checked
        .stderr
        .contains("warning: ")
        .then_some(checked.stderr)
}

#[test]
fn standard_library_and_hosts_have_no_warnings() {
    let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../library");
    let mut roots = vec![("x86_64-linux".to_owned(), library.join("faun.fn"))];
    for target in std::fs::read_dir(library.join("targets")).unwrap() {
        let target = target.unwrap();
        let host = target.path().join("host.fn");
        if host.exists() {
            roots.push((target.file_name().into_string().unwrap(), host));
        }
    }
    assert!(roots.len() > 1, "each target has a host");
    for (target, root) in roots {
        let output = Command::new(env!("CARGO_BIN_EXE_faun"))
            .args(["check", "--deny-warnings", "--target", &target])
            .arg(root)
            .env("FAUN_LIBRARY", &library)
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&output.stderr);
        assert!(output.status.success(), "{target}: {said}");
    }
}
