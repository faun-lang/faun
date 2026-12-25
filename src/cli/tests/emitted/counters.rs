//! Tests that a number counted up in small steps is held in a word, and that
//! one that can grow faster is not.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, faun};

/// A walk that no list bounds, so only its steps say how far `at` goes. It
/// starts at `from`, goes on at `next`, and gives where it ends.
fn walking(from: &str, next: &str) -> String {
    format!(
        "
        walk : (List(U8), Nat, Nat, Nat) -> Nat
        walk(_, at, _, 0) -> at
        walk(bytes, at, seen, left) -> (
          byte = bytes.get(at % 7).ok_or(1).to_nat()
          walk(bytes, {next}, seen + byte % 2, left - 1)
        )

        number : (List(List(U8)), Nat) -> Nat
        number(args, at) -> args.get(at).try_map(Nat.from_utf8).ok_or(0)

        main!(host) -> (
          args = host.args!()
          given = number(args, 1)
          steps = number(args, 2)
          bytes = List.range(args.size() + 4).map(|i| U8.wrap(i))
          host.println!(\"${{walk(bytes, {from}, 0, steps)}}\")
          host.println!(\"${{walk(bytes, {from} + 1, 0, steps + 1)}}\")
          host.exit!(0)
        )
        "
    )
}

fn has_long_sums(target: &str, from: &str, next: &str) -> bool {
    let emitted = Emitted::of_target(Stage::Target, target, &walking(from, next));
    let walk = emitted.function("walk");
    ["nat.add", "nat.take_sum"]
        .iter()
        .any(|name| walk.count(Pattern::Call(name)) > 0)
}

/// Steps up to eight, from a number of at most 2^62.
const COUNTED: [(&str, &str); 4] = [
    ("0", "at + 1"),
    ("0", "at + 8"),
    ("args.size()", "if byte > 3 then at + 3 else at"),
    ("given % 4611686018427387904", "at + byte % 9"),
];

/// Longer steps, a sum of two counters, a doubling, and a start past 2^62.
const LONG: [(&str, &str); 4] = [
    ("0", "at + 9"),
    ("0", "at + seen + 1"),
    ("1", "at + at"),
    ("given % 18446744073709551616", "at + 1"),
];

#[test]
fn counts_in_a_word_by_small_steps() {
    for (from, next) in COUNTED {
        assert!(
            !has_long_sums("x86_64-linux", from, next),
            "{from}, then {next}"
        );
    }
}

#[test]
fn leaves_a_number_that_can_grow_faster_unbounded() {
    for (from, next) in LONG {
        assert!(
            has_long_sums("x86_64-linux", from, next),
            "{from}, then {next}"
        );
    }
}

#[test]
fn leaves_a_count_unbounded_where_words_are_short() {
    assert!(has_long_sums("wasm32-wasi", "0", "at + 1"));
}

#[test]
fn a_number_past_a_word_is_exact() {
    let args = ["18446744073709551600", "100"];
    for (from, next, printed) in [
        (
            "given % 18446744073709551616",
            "at + 1",
            "18446744073709551700\n18446744073709551702\n",
        ),
        (
            "1",
            "at + at",
            "1267650600228229401496703205376\n5070602400912917605986812821504\n",
        ),
    ] {
        let package = Package::new("counters", &walking(from, next));
        for target in MACHINES {
            let ran = faun(&["run", "--target", target], &package.entry(), &args, b"");
            assert_eq!(ran.stdout, printed, "{target}, {next}");
        }
    }
}
