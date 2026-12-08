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

";

/// An expression of 15 nodes built from a seed by `build`, which the
/// test defines, and `value`, which reads one.
const EXPRESSION: &str = "
    Expr : [Number(U32), Add(Expr, Expr), Multiply(Expr, Expr)]

    value : Expr -> U32
    value(Number(n)) -> n % 7 + 1
    value(Add(a, b)) -> (value(a) + value(b)) % 1009
    value(Multiply(a, b)) -> value(a) * value(b) % 1009

    step : U8 -> U32
    step(byte) -> value(build(3, seed(byte)))
";

/// `step` is taken once for each byte read.
const APP: &str = "
    seed : U8 -> U32
    seed(byte) -> U32.wrap(byte.to_nat()) + 1

    app : {stdin: List(U8), *} -> Str
    app(input) -> input.stdin.fold(0, |sum, byte| sum + step(byte)).to_str()
";
const NODES: u64 = 15;

/// As `TREE`, but each of the 16 places under the 15 nodes built is one
/// node of key 7 laid out before the program runs.
const TREE_OVER_KNOWN_NODES: &str = "
    Tree : [Leaf, Node(Tree, U32, Tree)]

    build : (Nat, U32) -> Tree
    build(0, _) -> Node(Leaf, 7, Leaf)
    build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

    total : Tree -> U32
    total(Leaf) -> 0
    total(Node(left, key, right)) -> total(left) + key + total(right)

    step : U8 -> U32
    step(byte) -> total(build(4, seed(byte)))
";

fn tree_program(step: &str) -> StepCost {
    StepCost::of(&format!("{TREE}{APP}{step}"))
}

fn expression_program(build: &str) -> StepCost {
    StepCost::of(&format!("{EXPRESSION}{APP}{build}"))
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

/// `build` chooses a node's constructor after building its children, so
/// each arm stores the two cells built before the branch.
#[test]
fn tree_whose_constructor_is_chosen_in_a_branch_is_built_in_a_region() {
    let cost = expression_program(
        "
        build : (Nat, U32) -> Expr
        build(0, key) -> Number(key)
        build(depth, key) -> (
          left = build(depth - 1, key * 2)
          right = build(depth - 1, key * 2 + 1)
          if key % 2 == 0 then Add(left, right) else Multiply(left, right)
        )
        ",
    );
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "130000");
}

/// The known node is read where it lies and freed with nothing.
#[test]
fn tree_over_known_nodes_is_built_in_a_region() {
    let cost = StepCost::of(&format!("{TREE_OVER_KNOWN_NODES}{APP}"));
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "46400");
}
