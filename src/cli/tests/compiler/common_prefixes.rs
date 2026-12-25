//! Tests functions of two sequences that skip the equal elements at the front,
//! as string order and equality do. One block comparison drops the common
//! prefix before the body of the function runs.

use std::cmp::Ordering;

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, Ran, faun};

/// Compares every pair of the words on standard input, for order and for
/// equality.
const ORDERED: &str = r#"
sign : (Str, Str) -> Str
sign(a, b) if a < b then "<"
sign(a, b) if a == b then "="
sign(_, _) -> ">"

app : {stdin: List(U8), *} -> Str
app(input) -> (
  words = Str.from_utf8(input.stdin).ok_or("").split(" ")
  words.flat_map(|a| words.map(|b| sign(a, b))).join("")
)

main!(host) -> host.run_stdin!(app)
"#;

#[test]
fn orders_strings_alike_on_every_target() {
    let words = [
        "",
        "a",
        "ab",
        "abc",
        "abd",
        "abcdefghijklmnopq",
        "abcdefghijklmnopr",
        "b",
        "ba",
    ];
    let expected: String = words
        .iter()
        .flat_map(|a| {
            words.iter().map(move |b| match a.cmp(b) {
                Ordering::Less => '<',
                Ordering::Equal => '=',
                Ordering::Greater => '>',
            })
        })
        .collect();
    let package = Package::new("ordered-words", ORDERED);
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(
            &["run", "--target", target],
            &package.entry(),
            &[],
            words.join(" ").as_bytes(),
        );
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), &*expected),
            "{target}: {stderr}"
        );
    }
}

#[test]
fn compares_strings_by_one_block_comparison() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          text = Str.from_utf8(input.stdin).ok_or("")
          first = text.split(" ").get(0).ok_or("")
          if first < text & first != "abc" then "<" else ">"
        )

        main!(host) -> host.run_stdin!(app)
        "#,
    );
    assert_eq!(
        emitted
            .function("compare_bytes")
            .count(Pattern::BufferDifference),
        1
    );
}

/// This function counts the equal elements at the front, and each one adds to
/// the result. So they can't be skipped.
#[test]
fn counts_common_prefix_element_by_element() {
    let emitted = Emitted::of(
        Stage::Claims,
        r#"
        common : (List(U8), List(U8)) -> Nat
        common([x, *left], [y, *right]) if x == y then 1 + common(left, right)
        common(_, _) -> 0

        app : {stdin: List(U8), *} -> Str
        app(input) -> "${common(input.stdin.keep(3), input.stdin.drop(3))}"

        main!(host) -> host.run_stdin!(app)
        "#,
    );
    assert_eq!(
        emitted.function("common").count(Pattern::BufferDifference),
        0
    );
}
