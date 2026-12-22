//! `debug(value)` returns `value`. In a build with `--debug` it also writes
//! the value to standard error after where the `debug` is written, on every
//! target that runs here; in a build without, it writes nothing.

use crate::support::{Package, Ran, faun};

const WALK: &str = r"square : Nat -> Nat
square(n) -> debug(n) * n

total : (List(Nat), Nat) -> Nat
total([], sum) -> sum
total([n, *rest], sum) -> total(rest, sum + square(n))

main!(host) -> (
  host.println!(debug(total([1, 2, 3], 0)).inspect())
  host.exit!(0)
)

expect debug(square(3)) == 9
";

const WRITTEN: &str = "[main.fn:4] n = 1\n\
    [main.fn:4] n = 2\n\
    [main.fn:4] n = 3\n\
    [main.fn:11] total([1, 2, 3], 0) = 14\n";

#[test]
fn debug_writes_location_and_value() {
    let package = Package::new("debug-shown", WALK);
    for target in ["x86_64-linux", "wasm32-wasi", "mos6502-sim65"] {
        let Ran {
            status,
            stdout: out,
            stderr: said,
        } = faun(
            &["run", "--debug", "--target", target],
            &package.entry(),
            &[],
            b"",
        );
        assert_eq!(status, Some(0), "{target}: {said}");
        assert_eq!(out, "14\n", "{target}");
        assert_eq!(said, WRITTEN, "{target}");
    }
}

fn assert_only_warns(said: &str) {
    assert!(said.starts_with("warning: this `debug` writes nothing without `--debug`\n"));
    assert!(!said.contains("[main.fn:"), "{said}");
}

#[test]
fn debug_warns_when_disabled() {
    let package = Package::new("debug-hidden", WALK);
    let Ran {
        status,
        stdout: out,
        stderr: said,
    } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!((status, out.as_str()), (Some(0), "14\n"));
    assert_only_warns(&said);
}

#[test]
fn test_writes_expectation_debug() {
    let package = Package::new("debug-tested", WALK);
    let Ran {
        status,
        stderr: said,
        ..
    } = faun(&["test", "--debug"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{said}");
    assert_eq!(said, "[main.fn:4] n = 3\n[main.fn:15] square(3) = 9\n");
    let Ran {
        status,
        stderr: said,
        ..
    } = faun(&["test"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0));
    assert_only_warns(&said);
}

#[test]
fn debug_stands_on_own_line() {
    let package = Package::new(
        "debug-alone",
        r"total : List(Nat) -> Nat
        total(xs) -> (
          debug(xs)
          xs.sum()
        )
        main!(host) -> (
          host.println!(total([1, 2]).inspect())
          host.exit!(0)
        )",
    );
    let Ran {
        status,
        stdout: out,
        stderr: said,
    } = faun(&["run", "--debug"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{said}");
    assert_eq!(
        (out.as_str(), said.as_str()),
        ("3\n", "[main.fn:5] xs = [1, 2]\n")
    );
    let Ran {
        status,
        stdout: out,
        stderr: said,
    } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!((status, out.as_str()), (Some(0), "3\n"));
    assert_only_warns(&said);
}
