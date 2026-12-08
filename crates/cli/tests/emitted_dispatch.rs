//! Tests of how a match finds the arm of a tag, read from `faun emit
//! claims`: a type with many constructors, each with an arm of its own, is
//! searched by halving, and any other match tests its arms in turn.
//!
//! A case is one test: a small program whose `score` matches the head of a
//! list, and the comparisons `score` must contain.

mod support;

use support::emitted::{Emitted, Stage};

/// `score` over a list of `ways`, a type declared as `ways`, with `arms`
/// matching each element.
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
          ways = List.range(host.args.len() + 20).map(|i| way(i * 5))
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
    assert_eq!(score.count("= Less "), 7, "{score:?}");
    assert_eq!(score.count("= Equal "), 1, "{score:?}");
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
    assert_eq!(score.count("= Less "), 0, "{score:?}");
    assert_eq!(score.count("= Equal "), 4, "{score:?}");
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
    assert_eq!(score.count("= Less "), 0, "{score:?}");
    assert_eq!(score.count("= Equal "), 4, "{score:?}");
}
