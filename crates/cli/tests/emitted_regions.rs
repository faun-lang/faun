//! Tests that a tree nothing else can reach is built in a region: its
//! nodes are reserved from a chunk and freed together when the root is
//! released. A tree a node of which can be reached another way keeps a
//! counted cell for each node.
//!
//! A case is one test. Each measures what 100 more steps of a small
//! program cost, through `StepCost`.

mod support;

use support::step_cost::{STEPS, StepCost};

/// A tree of 15 nodes built from a seed, and `total`, which reads one.
const TREE: &str = "
    Tree : [Leaf, Node(Tree, U32, Tree)]

    build : (Nat, U32) -> Tree
    build(0, _) -> Leaf
    build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

    total : (Tree, U32) -> U32
    total(Leaf, _) -> 0
    total(Node(left, key, right), pass) -> total(left, pass) + (key ^ pass) + total(right, pass)

    seed : U8 -> U32
    seed(byte) -> U32.wrap(byte.to_nat()) + 1

    app : {stdin: List(U8), *} -> Str
    app(input) -> input.stdin.fold(0, |sum, byte| sum + step(byte)).to_str()
";
const NODES: u64 = 15;

fn tree_program(step: &str) -> StepCost {
    StepCost::of(&format!("{TREE}{step}"))
}

fn assert_in_a_region(cost: &StepCost) {
    assert_eq!(cost.calls_to("region.bump"), NODES * STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("region.release"), STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), STEPS, "{cost:?}");
}

fn assert_in_cells(cost: &StepCost) {
    assert_eq!(cost.calls_to("region.bump"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("region.release"), 0, "{cost:?}");
    assert!(cost.allocations() >= NODES * STEPS, "{cost:?}");
}

#[test]
fn tree_read_once_is_built_in_a_region() {
    let cost = tree_program(
        "
        step : U8 -> U32
        step(byte) -> total(build(4, seed(byte)), 0)
        ",
    );
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "24000");
}

/// The loop over the passes carries the tree unchanged.
#[test]
fn tree_read_in_a_loop_is_built_in_a_region() {
    let cost = tree_program(
        "
        step : U8 -> U32
        step(byte) -> (
          tree = build(4, seed(byte))
          List.range(8).map(|pass| total(tree, U32.wrap(pass))).sum()
        )
        ",
    );
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "186400");
}

/// `left` returns a node of the tree, which is read after the tree's last
/// use.
#[test]
fn tree_whose_subtree_is_kept_is_built_in_cells() {
    let cost = tree_program(
        "
        left : Tree -> Tree
        left(Leaf) -> Leaf
        left(Node(left, _, _)) -> left

        step : U8 -> U32
        step(byte) -> (
          tree = build(4, seed(byte))
          kept = left(tree)
          total(tree, 0) + total(kept, 1)
        )
        ",
    );
    assert_in_cells(&cost);
    assert_eq!(cost.printed(), "34000");
}

#[test]
fn tree_stored_in_a_list_is_built_in_cells() {
    let cost = tree_program(
        "
        step : U8 -> U32
        step(byte) -> (
          trees = [build(4, seed(byte)), build(4, 2)]
          trees.map(|tree| total(tree, 0)).sum()
        )
        ",
    );
    assert_in_cells(&cost);
    assert_eq!(cost.printed(), "65000");
}

/// `grown` builds a tree that shares every node of the one it is given.
#[test]
fn tree_updated_while_it_is_read_is_built_in_cells() {
    let cost = tree_program(
        "
        grown : (Tree, U32) -> Tree
        grown(tree, key) -> Node(tree, key, Leaf)

        step : U8 -> U32
        step(byte) -> (
          tree = build(4, seed(byte))
          taller = grown(tree, 7)
          total(tree, 0) + total(taller, 1)
        )
        ",
    );
    assert_in_cells(&cost);
    assert_eq!(cost.printed(), "49000");
}

/// The loop continues with a different tree each time, so its parameter
/// is no one tree's root.
#[test]
fn tree_replaced_in_a_loop_is_built_in_cells() {
    let cost = tree_program(
        "
        grown : (Tree, U32) -> Tree
        grown(tree, key) -> Node(tree, key, Leaf)

        step : U8 -> U32
        step(byte) -> (
          tree = List.range(3).fold(build(4, seed(byte)), |tree, key| grown(tree, U32.wrap(key)))
          total(tree, 0)
        )
        ",
    );
    assert_in_cells(&cost);
    assert_eq!(cost.printed(), "24600");
}
