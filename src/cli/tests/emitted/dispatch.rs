//! Tests how a match finds the arm for a tag, using the output of
//! `faun emit claims`. When a type has many constructors with an arm each, the
//! code halves the range of tags at each comparison.
//!
//! Smaller unions whose constructors share a payload type do the same.
//!
//! Each test compiles a small program whose `score` matches the first element
//! of a list, and checks the comparisons in `score`.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::{MACHINES, Package, faun};
use faun_machine::ir::{Relation, Width};

/// Compiles `score` for a list of `Way`, a type with the constructors in
/// `ways`. `arms` match each element.
fn score(ways: &str, arms: &str) -> Emitted {
    let count = ways.split(',').count();
    let numbered: Vec<String> = ways
        .split(',')
        .enumerate()
        .map(|(tag, way)| format!("        way({tag}) -> {}", way.trim()))
        .collect();
    let numbered = numbered.join("\n");
    Emitted::of(
        Stage::Claims,
        &format!(
            "
        Way = [{ways}]

        way : Nat -> Way
{numbered}
        way(n) -> way(n % {count})

        score : (List(Way), Nat) -> Nat
        score([], n) -> n
        score([way, *rest], n) -> way is (
{arms}
        )

        main!(host) -> (
          args = host.args!()
          ways = List.range(args.size() + 20).map(|i| way(i * 5))
          host.exit!(U8.wrap(score(ways, 1) + score(ways, 2)))
        )
        "
        ),
    )
}

const EIGHT: &str = "North, South, East, West, Up, Down, In, Out";

#[test]
fn eight_arms_are_searched_in_three_tests() {
    let emitted = score(
        EIGHT,
        "
          North then 1 + score(rest, n + 1)
          South then 2 + score(rest, n * 3)
          East then 3 + score(rest, n / 2)
          West then 4 + score(rest, n + 7)
          Up then 5 + score(rest, n * 5)
          Down then 6 + score(rest, n / 3)
          In then 7 + score(rest, n + 9)
          Out then 8 + score(rest, n * 7)
        ",
    );
    let score = emitted.function("score");
    assert_eq!(
        score.count(Pattern::Compare(Relation::Less)),
        7,
        "{score:?}"
    );
    assert_eq!(
        score.count(Pattern::Compare(Relation::Equal)),
        1,
        "{score:?}"
    );
}

#[test]
fn four_arms_are_tested_in_turn() {
    let emitted = score(
        "North, South, East, West",
        "
          North then 1 + score(rest, n + 1)
          South then 2 + score(rest, n * 3)
          East then 3 + score(rest, n / 2)
          West then 4 + score(rest, n + 7)
        ",
    );
    let score = emitted.function("score");
    assert_eq!(
        score.count(Pattern::Compare(Relation::Less)),
        0,
        "{score:?}"
    );
    assert_eq!(
        score.count(Pattern::Compare(Relation::Equal)),
        4,
        "{score:?}"
    );
}

/// Five constructors share the last arm.
#[test]
fn arm_of_several_tags_is_tested_last() {
    let emitted = score(
        EIGHT,
        "
          North then 1 + score(rest, n + 1)
          South then 2 + score(rest, n * 3)
          East then 3 + score(rest, n / 2)
          _ then 4 + score(rest, n + 7)
        ",
    );
    let score = emitted.function("score");
    assert_eq!(
        score.count(Pattern::Compare(Relation::Less)),
        0,
        "{score:?}"
    );
    assert_eq!(
        score.count(Pattern::Compare(Relation::Equal)),
        4,
        "{score:?}"
    );
}

#[test]
fn disjoint_ranges_share_sorted_bounds() {
    let emitted = Emitted::of(
        Stage::Claims,
        "
        score : (List(U8), Nat) -> Nat
        score([], n) -> n
        score([byte, *rest], n) -> byte is (
          50..59 then 5 + score(rest, n)
          20..29 then 1 + score(rest, n)
          30..39 then 2 + score(rest, n)
          10..19 then 1 + score(rest, n)
          40..49 then 4 + score(rest, n)
          70..79 then 7 + score(rest, n)
          _ then n
        )

        main!(host) -> (
          args = host.args!()
          bytes = List.range(args.size() + 120).map(|i| U8.wrap(i % 90))
          host.exit!(U8.wrap(score(bytes, 1) + score(bytes, 2)))
        )
        ",
    );
    let score = emitted.function("score");
    assert_eq!(
        score.count(Pattern::Compare(Relation::Less)),
        7,
        "{score:?}"
    );
    assert_eq!(
        score.count(Pattern::Compare(Relation::Equal)),
        1,
        "{score:?}"
    );
}

#[test]
fn overlapping_ranges_keep_guard_order() {
    let package = Package::new(
        "guarded-ranges",
        "
        ready : Nat -> Bool
        ready(0) -> True
        ready(n) -> ready(n)

        pick : (U8, Nat) -> Nat
        pick(20..49, gate) if gate == 1 then 1
        pick(30..59, gate) if ready(gate) then 2
        pick(40..69, _) -> 3
        pick(_, _) -> 4

        main!(host) -> (
          args = host.args!()
          byte = U8.wrap(args.size() + 40)
          host.exit!(U8.wrap(pick(byte, 1) + pick(byte, 0) * 10))
        )
        ",
    );
    for target in MACHINES {
        let target = format!("--target={target}");
        let ran = faun(&["run", &target], &package.entry(), &[], b"");
        assert_eq!(ran.status, Some(21), "{target} {}", ran.stderr);
    }
}

#[test]
fn a_table_selects_between_arms_of_a_byte_predicate() {
    let source = "
        score : (List(U8), Nat) -> Nat
        score([], n) -> n
        score([x, *xs], n) -> (
          ok = (x >= 10 & x < 20) | (x >= 50 & x < 70) | x >= 240
          if ok then score(xs, n + 1) else n
        )
        main!(host) -> (
          args = host.args!()
          xs = args.get(1).ok_or([])
          host.exit!(U8.wrap(score(xs, 1) + score(xs, 2)))
        )
    ";
    for (test, loads) in [
        (source.to_owned(), 1),
        (source.replace(" | (x >= 50 & x < 70) | x >= 240", ""), 0),
    ] {
        let emitted = Emitted::of(Stage::Claims, &test);
        let score = emitted.function("score");
        assert_eq!(score.count(Pattern::Load(Width::Byte)), loads, "{score:?}");
    }
    let package = Package::new("classified", source);
    for (text, status) in [("2F", 5), ("2E1", 7), ("1", 3)] {
        let result = faun(&["run"], &package.entry(), &[text], b"");
        assert_eq!(result.status, Some(status), "{}", result.stderr);
    }
}

/// In the arm for `'n'` the compiler already knows the predicate is false, so
/// `far` is never needed. Only the arm that the predicate selects is lowered.
///
/// Looking the predicate up in a table would lower both.
#[test]
fn a_byte_predicate_the_facts_settle_lowers_only_its_arm() {
    let package = Package::new(
        "settled",
        "
        classify : U8 -> Nat
        classify(b is 'n') -> if b == '-' | b.is_ascii_digit() then far(b.to_nat()) else 0
        classify(_) -> 1

        far : Nat -> Nat
        far(n) -> if n == 0 then 0 else far(n / 2) + n % 3

        main!(host) -> (
          args = host.args!()
          bytes = args.get(1).ok_or([])
          host.exit!(U8.wrap(bytes.map(classify).sum()))
        )
        ",
    );
    for (text, status) in [("n-5x", 3), ("nn", 0), ("7", 1)] {
        let result = faun(&["run"], &package.entry(), &[text], b"");
        assert_eq!(result.status, Some(status), "{}", result.stderr);
    }
}

#[test]
fn four_arms_with_a_common_payload_split_in_half() {
    // The marks are reversed so that the list is built. Without that, the fold
    // would fuse with the map that makes the marks, and no match on a mark
    // would remain.
    let emitted = Emitted::of(
        Stage::Claims,
        "
        Mark = [Red(U64), Blue(U64), Green(U64), Clear(U64)]
        main!(host) -> (
          args = host.args!()
          marks = args.map(|text| (
            n = U64.wrap(text.size())
            text.size() % 4 is (
              0 then Red(n)
              1 then Blue(n)
              2 then Green(n)
              _ then Clear(n)
            )
          )).reverse()
          total = marks.fold(7, |t, mark| mark is (
            Red(x) then t + x
            Blue(x) then t - x
            Green(x) then t ^ x
            Clear(x) then x
          ))
          host.exit!(U8.wrap(total))
        )
    ",
    );
    let main = emitted.function("main!");
    assert!(
        main.count_in_loops(Pattern::Compare(Relation::Less)) >= 3,
        "{main:?}"
    );
}
