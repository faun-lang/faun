//! Tests of how a block is found: one of a size given up before is taken
//! back from its size's list, and a heap that grows passes out the front
//! of the free block the search would start at, both by `nat.allocate`
//! alone, with no search and no claiming routine.
//!
//! A case is one test, measuring what 100 more steps of a small program
//! cost through `StepCost`.

mod support;

use support::step_cost::{STEPS, StepCost};

/// `Wide` holds four lists, so it is a cell, built and given up every step.
const WIDE: &str = "
    Fourths : [Short(Nat), Wide(List(U8), List(U8), List(U8), List(U8))]

    fourths : (List(U8), Nat, Nat) -> Fourths
    fourths(all, at, 0) ->
      if at > all.len() then Short(all.len())
      else Wide(all.take(at), all.drop(at), all, all.drop(1))
    fourths(all, at, depth) -> fourths(all, at + 1, depth - 1) is (
      Wide(front, back, whole, rest) then Wide(back, front, rest, whole)
      Short(by) then Short(by + depth)
    )
";

#[test]
fn block_given_up_is_taken_back_from_its_list() {
    let cost = StepCost::of(&format!(
        "{WIDE}
        walk : (List(U8), Nat, Nat) -> Nat
        walk(_, 0, sum) -> sum
        walk(all, left, sum) -> fourths(all, left % 7, 2) is (
          Wide(front, back, whole, rest) then walk(all, left - 1, sum + front.len() * 3 + back.len() + whole.len() + rest.len())
          Short(by) then walk(all, left - 1, sum + by)
        )

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> walk([1, 2, 3, 4, 5, 6], input.stdin.len(), 0).to_str()
        "
    ));
    assert!(cost.calls_to("nat.cell") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("nat.claim"), 0, "{cost:?}");
}

/// Every cell is kept, so no list has a block, and each is split from the
/// heap's free end.
#[test]
fn block_of_a_growing_heap_is_taken_without_a_search() {
    let cost = StepCost::of(&format!(
        "{WIDE}
        kept : (List(U8), Nat, List(Fourths)) -> List(Fourths)
        kept(_, 0, all) -> all
        kept(bytes, left, all) -> kept(bytes, left - 1, [fourths(bytes, left % 7, 0), *all])

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> kept([1, 2, 3, 4, 5, 6], input.stdin.len(), []).len().to_str()
        "
    ));
    assert!(cost.calls_to("nat.cell") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("nat.claim"), 0, "{cost:?}");
}

/// `simplify` returns a subtree it was given, so the nodes are counted.
/// Their tags are in their addresses, and a block is asked of `nat.cell`
/// by its size alone, which takes the heap's free end. Every tree is kept,
/// so no list has a block.
#[test]
fn cell_is_taken_without_a_search() {
    let cost = StepCost::of(&kept_trees("Number(U64), Add(Expr, Expr), Other(U64)"));
    assert!(cost.calls_to("nat.cell") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
}

/// Nine cases are more than the three low bits of an address hold, so a
/// cell shares its size's word with its tag: its block is asked of
/// `nat.cell`, which takes the heap's free end too.
#[test]
fn cell_sharing_its_size_word_is_taken_without_a_search() {
    let cost = StepCost::of(&kept_trees(
        "Number(U64), C1(U64), C2(U64), C3(U64), C4(U64), C5(U64), C6(U64), C7(U64), Add(Expr, Expr)",
    ));
    assert!(cost.calls_to("nat.cell") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
}

/// Trees of `Expr`, whose cases are `cases`, built, simplified and kept.
fn kept_trees(cases: &str) -> String {
    format!(
        "
        Expr : [{cases}]

        build : (Nat, U64) -> Expr
        build(0, value) -> Number(value % 3)
        build(depth, value) -> Add(build(depth - 1, value * 3), build(depth - 1, value + 1))

        simplify : Expr -> Expr
        simplify(Add(left, right)) -> (simplify(left), simplify(right)) is (
          (Number(0), b) then b
          (a, b) then Add(a, b)
        )
        simplify(other) -> other

        evaluate : Expr -> U64
        evaluate(Number(value)) -> value
        evaluate(Add(left, right)) -> evaluate(left) + evaluate(right)
        evaluate(_) -> U64.of_nat(0)

        kept : (Nat, List(Expr)) -> List(Expr)
        kept(0, all) -> all
        kept(left, all) -> kept(left - 1, [simplify(build(2, U64.of_nat(left))), *all])

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> kept(input.stdin.len(), []).map(evaluate).fold(U64.of_nat(0), |sum, value| sum + value).to_str()
        "
    )
}
