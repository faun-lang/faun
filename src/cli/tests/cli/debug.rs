//! Tests `dbg(value)`, which returns `value`. With `faun run` and `faun test`
//! it also prints its location and the value to standard error, on every target
//! that runs here.
//!
//! A program from `faun build` prints nothing.

use std::process::Command;

use crate::support::{Package, Ran, faun};

const WALK: &str = r"square : Nat -> Nat
square(n) -> dbg(n) * n

total : (List(Nat), Nat) -> Nat
total([], sum) -> sum
total([n, *rest], sum) -> total(rest, sum + square(n))

main!(host) -> (
  host.println!(dbg(total([1, 2, 3], 0)).inspect())
  host.exit!(0)
)

expect dbg(square(3)) == 9
";

const WRITTEN: &str = "[main.fn:4] n = 1\n\
    [main.fn:4] n = 2\n\
    [main.fn:4] n = 3\n\
    [main.fn:11] total([1, 2, 3], 0) = 14\n";

/// Returns what `dbg` printed, after the compiler's warnings about each `dbg`.
fn written(said: &str) -> &str {
    assert!(
        said.starts_with("warning: this `dbg` is left in\n"),
        "{said}"
    );
    let start = said.find("\n[main.fn:").expect("a `dbg` writes");
    &said[start + 1..]
}

#[test]
fn dbg_writes_location_and_value() {
    let package = Package::new("dbg-shown", WALK);
    for target in ["x86_64-linux", "wasm32-wasi", "mos6502-sim65"] {
        let Ran {
            status,
            stdout: out,
            stderr: said,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {said}");
        assert_eq!(out, "14\n", "{target}");
        assert_eq!(written(&said), WRITTEN, "{target}");
    }
}

#[test]
fn built_program_writes_no_dbg() {
    let package = Package::new("dbg-hidden", WALK);
    let program = package.root().join("program");
    let output = format!("--output={}", program.display());
    let Ran {
        status,
        stderr: said,
        ..
    } = faun(&["build", &output], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{said}");
    assert!(said.starts_with("warning: this `dbg` is left in\n"));
    let ran = Command::new(program).output().unwrap();
    assert_eq!((&ran.stdout[..], &ran.stderr[..]), (&b"14\n"[..], &b""[..]));
}

#[test]
fn test_writes_expectation_dbg() {
    let package = Package::new("dbg-tested", WALK);
    let Ran {
        status,
        stderr: said,
        ..
    } = faun(&["test"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{said}");
    assert_eq!(
        written(&said),
        "[main.fn:4] n = 3\n[main.fn:15] square(3) = 9\n"
    );
    let denied = faun(&["test", "--deny-warnings"], &package.entry(), &[], b"");
    assert_eq!(denied.status, Some(1), "{}", denied.stderr);
}

#[test]
fn dbg_stands_on_own_line() {
    let package = Package::new(
        "dbg-alone",
        r"total : List(Nat) -> Nat
        total(xs) -> (
          dbg(xs)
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
    } = faun(&["run"], &package.entry(), &[], b"");
    assert_eq!(status, Some(0), "{said}");
    assert_eq!(
        (out.as_str(), written(&said)),
        ("3\n", "[main.fn:5] xs = [1, 2]\n")
    );
}

const LOCALS: &str = r#"Suit : [Clubs, Hearts].(
  inspect : Suit -> Str
)

total : List(Nat) -> Nat
total(xs) -> xs.fold(0, |sum, x| dbg(sum + x * 2))

shown : (Str, Suit, List(Nat), Result(Nat, [Lost]), a) -> Nat where Printable(a)
shown(text, suit, xs, found, any) -> (
  dbg(text.size())
  dbg((suit, "${any}", xs))
  dbg(xs.map(|x| x + text.size()))
  dbg(found is Ok(n) & n > text.size())
  dbg(dbg(text.size() + 1) + xs.size())
)

main!(host) -> (
  host.println!(total([1, 2, 3]).inspect())
  host.println!(shown("abc", Hearts, [1], Ok(4), 7).inspect())
  host.println!(shown("a".repeat(39), Clubs, [], Error(Lost), 7).inspect())
  host.exit!(0)
)
"#;

const LOCALS_WRITTEN: &str = r#"[main.fn:8] sum + x * 2 = 2  (sum = 0, x = 1)
[main.fn:8] sum + x * 2 = 6  (sum = 2, x = 2)
[main.fn:8] sum + x * 2 = 12  (sum = 6, x = 3)
[main.fn:12] text.size() = 3  (text = "abc")
[main.fn:13] (suit, "${any}", xs) = (Hearts, "7", [1])  (suit = Hearts)
[main.fn:14] xs.map(|x| x + text.size()) = [4]  (text = "abc")
[main.fn:15] found is Ok(n) & n > text.size() = True  (text = "abc")
[main.fn:16] text.size() + 1 = 4  (text = "abc")
[main.fn:16] dbg(text.size() + 1) + xs.size() = 5  (text = "abc")
[main.fn:12] text.size() = 39
[main.fn:13] (suit, "${any}", xs) = (Clubs, "7", [])  (suit = Clubs)
[main.fn:14] xs.map(|x| x + text.size()) = []
[main.fn:15] found is Ok(n) & n > text.size() = False
[main.fn:16] text.size() + 1 = 40
[main.fn:16] dbg(text.size() + 1) + xs.size() = 40
"#;

/// `dbg` also prints the variables that its expression reads, if they hold a
/// number, a short string or a constructor without fields. It leaves out names
/// that the expression binds itself.
#[test]
fn dbg_writes_the_small_locals_it_reads() {
    let package = Package::new("dbg-locals", LOCALS);
    for target in ["x86_64-linux", "wasm32-wasi", "mos6502-sim65"] {
        let Ran {
            status,
            stderr: said,
            ..
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(status, Some(0), "{target}: {said}");
        assert_eq!(written(&said), LOCALS_WRITTEN, "{target}");
    }
}

/// The compiler passes `dbg` more than its value, such as the location. The
/// drawing of a failed expectation must leave that out.
#[test]
fn failure_with_dbg_shows_only_what_is_written() {
    let package = Package::new(
        "dbg-drawn",
        "expect (
          n = [1, 2].size()
          dbg(n + 1) == 4
        )",
    );
    let Ran { stderr: said, .. } = faun(&["test"], &package.entry(), &[], b"");
    let (shown, drawn) = written(&said).split_once("── ✗ fail").expect("a failure");
    assert_eq!(shown, "[main.fn:5] n + 1 = 3  (n = 2)\n");
    let (_, drawn) = drawn.split_once("\n\n").expect("a header");
    assert_eq!(
        drawn,
        "\
expect (
  n = [1, 2].size()
  dbg(n + 1) == 4
  |   | |    |
  3   2 3    False

)

error: 1 of 1 expectation fails
"
    );
}
