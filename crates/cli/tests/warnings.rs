//! Tests what `faun` does with a program that has warnings. `tests/warned/`
//! tests the warnings themselves.
mod support;

use support::{Package, Ran};

const WARNED: &str = "import std.host {Host}\n\nmain! : Host -> []\nmain!(host) -> (\n  unread = 3\n  host.println!(\"ran\")\n  host.exit!(0)\n)\n\nexpect 1 + 1 == 2\n";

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
    let ran = faun("warned-color", &["check", "--color=always"]);
    assert!(ran.stderr.starts_with("\x1b[1;33mwarning\x1b[0m"));
}
