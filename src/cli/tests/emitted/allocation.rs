//! Tests how memory for a block is found. A released block goes on a list for
//! its size and is reused from there.
//!
//! When the heap grows, a new block is cut from the front of the free block
//! where a search would start. `nat.allocate` handles both cases without a
//! search or a call to the claiming routine.
//!
//! Each test uses `StepCost` to measure what 100 more steps of a small program
//! cost.

use crate::support;
use crate::support::step_cost::{STEPS, StepCost};

/// `Wide` holds four lists, too many to hold by value, so each step builds and
/// releases a cell.
const WIDE: &str = "
    Fourths : [Short(Nat), Wide(List(U8), List(U8), List(U8), List(U8))]

    fourths : (List(U8), Nat, Nat) -> Fourths
    fourths(all, at, 0) ->
      if at > all.size() then Short(all.size())
      else Wide(all.keep(at), all.drop(at), all, all.drop(1))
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
          Wide(front, back, whole, rest) then walk(all, left - 1, sum + front.size() * 3 + back.size() + whole.size() + rest.size())
          Short(by) then walk(all, left - 1, sum + by)
        )

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> walk([1, 2, 3, 4, 5, 6], input.stdin.size(), 0).inspect()
        "
    ));
    assert!(cost.calls_to("cell.take") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("nat.claim"), 0, "{cost:?}");
}

/// Every cell is kept, so the lists of released blocks stay empty. Each new
/// block is cut from the free end of the heap.
#[test]
fn block_of_a_growing_heap_is_taken_without_a_search() {
    let cost = StepCost::of(&format!(
        "{WIDE}
        kept : (List(U8), Nat, List(Fourths)) -> List(Fourths)
        kept(_, 0, all) -> all
        kept(bytes, left, all) -> kept(bytes, left - 1, [fourths(bytes, left % 7, 0), *all])

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> kept([1, 2, 3, 4, 5, 6], input.stdin.size(), []).size().inspect()
        "
    ));
    assert!(cost.calls_to("cell.take") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("nat.claim"), 0, "{cost:?}");
}

/// `simplify` returns subtrees of its argument, so the nodes are counted. A
/// node's tag is in its address, which leaves only its count and fields to
/// store.
///
/// Nodes come from a run of cells of the same size. The heap is asked only for
/// an occasional new run, and is never searched.
#[test]
fn cell_is_taken_without_a_search() {
    let cost = StepCost::of(&kept_trees("Number(U64), Add(Expr, Expr), Other(U64)"));
    assert!(cost.calls_to("cell.take") >= STEPS, "{cost:?}");
    assert!(cost.calls_to("nat.allocate") < STEPS / 10, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
}

/// Nine cases need more tags than the three low bits of an address can hold, so
/// the tag shares a word with the cell's size. These cells come from
/// `nat.cell`, which can also take the free end of the heap.
#[test]
fn cell_sharing_its_size_word_is_taken_without_a_search() {
    let cost = StepCost::of(&kept_trees(
        "Number(U64), C1(U64), C2(U64), C3(U64), C4(U64), C5(U64), C6(U64), C7(U64), Add(Expr, Expr)",
    ));
    assert!(cost.calls_to("nat.cell") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("nat.search"), 0, "{cost:?}");
}

/// A program that builds, simplifies and keeps trees of `Expr`, a type with the
/// constructors in `cases`.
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
        evaluate(_) -> U64.wrap(0)

        kept : (Nat, List(Expr)) -> List(Expr)
        kept(0, all) -> all
        kept(left, all) -> kept(left - 1, [simplify(build(2, U64.wrap(left))), *all])

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> kept(input.stdin.size(), []).map(evaluate).fold(U64.wrap(0), |sum, value| sum + value).inspect()
        "
    )
}

/// Every `Two` is released before the first `Wide` is built, and a `Wide` is
/// twice as large.
///
/// The runs of `Two` cells must return to the heap before it grows, so building
/// both needs no more growth than building the `Wide`s alone.
#[test]
fn runs_given_up_serve_cells_of_another_size() {
    let both = phases("count_two(swap_two(two(15))) + count_wide(swap_wide(wide(14)))");
    let wide = phases("count_wide(swap_wide(wide(14)))");
    assert_eq!(both.status, 0, "{}", both.written);
    assert!(both.calls_to("cell.sweep") > 0);
    assert!(
        both.calls_to("grow") <= wide.calls_to("grow"),
        "{} grown, {} for the wide cells alone",
        both.calls_to("grow"),
        wide.calls_to("grow")
    );
}

/// A program that prints `sum`, an expression over trees it can build, swap and
/// count.
fn phases(sum: &str) -> support::Called {
    let package = support::Package::new(
        "phases",
        &format!(
            "
            Two : [Leaf, Node(Two, Two)]
            Wide : [Stop, Wide(U64, U64, U64, Wide, Wide)]

            two : Nat -> Two
            two(0) -> Leaf
            two(depth) -> Node(two(depth - 1), two(depth - 1))

            swap_two : Two -> Two
            swap_two(Leaf) -> Leaf
            swap_two(Node(left, right)) -> Node(swap_two(right), swap_two(left))

            count_two : Two -> Nat
            count_two(Leaf) -> 0
            count_two(Node(left, right)) -> 1 + count_two(left) + count_two(right)

            wide : Nat -> Wide
            wide(0) -> Stop
            wide(depth) -> Wide(U64.wrap(depth), U64.wrap(1), U64.wrap(2), wide(depth - 1), wide(depth - 1))

            swap_wide : Wide -> Wide
            swap_wide(Stop) -> Stop
            swap_wide(Wide(a, b, c, left, right)) -> Wide(a, b, c, swap_wide(right), swap_wide(left))

            count_wide : Wide -> Nat
            count_wide(Stop) -> 0
            count_wide(Wide(_, _, _, left, right)) -> 1 + count_wide(left) + count_wide(right)

            main!(host) -> (
              host.println!(\"${{{sum}}}\")
              host.exit!(0)
            )
            "
        ),
    );
    support::run_counting_calls(&package.entry(), b"")
}
