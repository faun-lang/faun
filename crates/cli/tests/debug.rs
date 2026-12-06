//! `dbg(value)` returns `value`. In a build with `--debug` it also writes
//! the value to standard error after where the `dbg` is written, on every
//! target that runs here; in a build without, it writes nothing.
mod support;

use support::{Package, Ran, faun};

const WALK: &str = r"square : Nat -> Nat
square(n) -> dbg(n) * n

total : (List(Nat), Nat) -> Nat
total([], sum) -> sum
total([n, *rest], sum) -> total(rest, sum + square(n))

main!(host) -> (
  host.println!(dbg(total([1, 2, 3], 0)).to_str())
  host.exit!(0)
)

expect dbg(square(3)) == 9
";

const WRITTEN: &str = "[main.fn:4] n = 1\n\
    [main.fn:4] n = 2\n\
    [main.fn:4] n = 3\n\
    [main.fn:11] total([1, 2, 3], 0) = 14\n";

#[test]
fn with_debug_each_dbg_writes_where_it_is_and_what_it_was_handed() {
    let package = Package::new("dbg-shown", WALK);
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

#[test]
fn without_debug_a_dbg_is_what_it_was_handed_and_writes_nothing() {
    let package = Package::new("dbg-hidden", WALK);
    let Ran {
        status,
        stdout: out,
        stderr: said,
    } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!((status, out.as_str(), said.as_str()), (Some(0), "14\n", ""));
}

#[test]
fn a_test_with_debug_writes_what_its_expectations_dbg() {
    let package = Package::new("dbg-tested", WALK);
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
    assert_eq!((status, said.as_str()), (Some(0), ""));
}

#[test]
fn a_dbg_may_stand_on_a_line_of_its_own() {
    let package = Package::new(
        "dbg-alone",
        r"total : List(Nat) -> Nat
        total(xs) -> (
          dbg(xs)
          xs.sum()
        )
        main!(host) -> (
          host.println!(total([1, 2]).to_str())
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
    assert_eq!((status, out.as_str(), said.as_str()), (Some(0), "3\n", ""));
}
