//! Tests that a tree is built in a region if nothing else can reach its nodes.
//! The nodes are reserved from a chunk, and are freed together when the root is
//! released.
//!
//! If a node of the tree can be reached in another way, every node is a counted
//! cell. The trees are built by one function from numbers, or by a parser's
//! functions from a text.
//!
//! Each test measures what 100 more steps of a small program cost, through
//! `StepCost`.

use crate::support::step_cost::{STEPS, StepCost};

/// A tree of 15 nodes built from a seed, and `total`, which reads the tree.
const TREE: &str = "
    Tree : [Leaf, Node(Tree, U32, Tree)]

    build : (Nat, U32) -> Tree
    build(0, _) -> Leaf
    build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

    total : (Tree, U32) -> U32
    total(Leaf, _) -> 0
    total(Node(left, key, right), pass) -> total(left, pass) + (key ^ pass) + total(right, pass)

";

/// An expression of 15 nodes built from a seed, and `value`, which reads it.
/// Each test defines its own `build`.
const EXPRESSION: &str = "
    Expr : [Number(U32), Add(Expr, Expr), Multiply(Expr, Expr)]

    value : Expr -> U32
    value(Number(n)) -> n % 7 + 1
    value(Add(a, b)) -> (value(a) + value(b)) % 1009
    value(Multiply(a, b)) -> value(a) * value(b) % 1009

    step : U8 -> U32
    step(byte) -> value(build(3, seed(byte)))
";

/// `step` runs once for each byte of the input.
const APP: &str = "
    seed : U8 -> U32
    seed(byte) -> U32.wrap(byte.to_nat()) + 1

    app : {stdin: List(U8), *} -> Str
    app(input) -> input.stdin.fold(0, |sum, byte| sum + step(byte)).inspect()
";
const NODES: u64 = 15;

/// Like `TREE`, but the 16 places below the 15 built nodes all hold the same
/// node, whose key is 7. That node is laid out before the program runs.
const TREE_OVER_KNOWN_NODES: &str = "
    Tree : [Leaf, Node(Tree, U32, Tree)]

    build : (Nat, U32) -> Tree
    build(0, _) -> Node(Leaf, 7, Leaf)
    build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

    total : (Tree, U32) -> U32
    total(Leaf, _) -> 0
    total(Node(left, key, right), pass) -> total(left, pass) + (key ^ pass) + total(right, pass)

    step : U8 -> U32
    step(byte) -> total(build(4, seed(byte)), U32.wrap(byte.to_nat()))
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
    assert_eq!(cost.calls_to("region.grow"), 0, "{cost:?}");
    // Each tree is built in the chunk that the tree before it gave up.
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

fn assert_in_cells(cost: &StepCost) {
    assert_eq!(cost.calls_to("region.bump"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("region.release"), 0, "{cost:?}");
    assert!(cost.allocations() >= NODES * STEPS, "{cost:?}");
}

#[test]
fn a_constant_pass_fuses_through_scalar_destructuring() {
    let cost = tree_program(
        "
        step : U8 -> U32
        step(byte) -> total(build(4, seed(byte)), 0)
        ",
    );
    assert_eq!(cost.calls_to("region.bump"), 0, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.printed(), "24000");
}

// The pass is known only when the program runs, so the tree is built before it
// is read. With a constant pass, Barb computes the sum without building the
// tree.
#[test]
fn tree_read_once_is_built_in_a_region() {
    let cost = tree_program(
        "
        step : U8 -> U32
        step(byte) -> total(build(4, seed(byte)), U32.wrap(byte.to_nat()))
        ",
    );
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "24000");
}

#[test]
fn tree_that_fills_a_chunk_gets_another() {
    let cost = tree_program(
        "
        step : U8 -> U32
        step(byte) -> total(build(9, seed(byte)), U32.wrap(byte.to_nat()))
        ",
    );
    assert_eq!(cost.calls_to("region.bump"), 511 * STEPS, "{cost:?}");
    assert!(cost.calls_to("region.grow") >= STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("region.release"), STEPS, "{cost:?}");
    assert_eq!(cost.printed(), "26163200");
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

/// `left` returns a node of the tree. That node is read after the last use of
/// the tree.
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

/// `step` is inlined into the loop. The list of trees is read and dropped
/// within the step, before the step's region is reset.
#[test]
fn tree_stored_in_a_list_read_within_the_step_is_built_in_a_region() {
    let cost = tree_program(
        "
        step : U8 -> U32
        step(byte) -> (
          trees = [build(4, seed(byte)), build(4, 2)]
          trees.map(|tree| total(tree, 0)).sum()
        )
        ",
    );
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "65000");
}

/// `grown` builds a tree that shares every node of the tree it is given. `step`
/// is inlined into the loop, and both trees are read before the step's region
/// is reset.
#[test]
fn tree_updated_while_it_is_read_within_the_step_is_built_in_a_region() {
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
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "49000");
}

/// The loop continues with a different tree each time, so its parameter isn't
/// the root of any single tree.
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

#[test]
fn choosing_the_constructor_after_the_children_needs_no_region() {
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
    // Three levels are inlined into one call. Each of the eight nodes below
    // them takes a call of its own.
    assert_eq!(cost.calls_to("build+value"), 9 * STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("region.bump"), 0, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.printed(), "130000");
}

/// The node with key 7 is read where it was laid out, and is never freed.
#[test]
fn tree_over_known_nodes_is_built_in_a_region() {
    let cost = StepCost::of(&format!("{TREE_OVER_KNOWN_NODES}{APP}"));
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "46400");
}

/// A parser of digits, sums, negations and groups. `value` and `weighted` read
/// the tree that it returns, and `value` loops over the inside of a group.
const PARSER: &str = "
    Expr : [Number(U32), Negate(Expr), Group(Expr), Add(Expr, Expr)]

    Problem = [Stopped]

    Parsed = Result((Expr, List(U8)), Problem)

    sum : List(U8) -> Parsed
    sum(text) -> (
      (first, rest) = factor(text)?
      more(first, rest)
    )

    more : (Expr, List(U8)) -> Parsed
    more(left, ['+', *rest]) -> factor(rest) is (
      Ok((right, after)) then more(Add(left, right), after)
      Error(_) then Error(Stopped)
    )
    more(left, rest) -> Ok((left, rest))

    factor : List(U8) -> Parsed
    factor(['-', *rest]) -> (
      (inner, rest) = factor(rest)?
      Ok((Negate(inner), rest))
    )
    factor(['(', *rest]) -> sum(rest)? is (
      (inner, [')', *after]) then Ok((Group(inner), after))
      _ then Error(Stopped)
    )
    factor([digit, *rest]) if digit.is_ascii_digit() then Ok((Number(U32.of_u8(digit - '0')), rest))
    factor(_) -> Error(Stopped)

    value : Expr -> U32
    value(Number(n)) -> n
    value(Negate(inner)) -> 100 - value(inner)
    value(Group(inner)) -> value(inner)
    value(Add(a, b)) -> value(a) + value(b)

    # The weight depends on the path from the root, so the parser must
    # return a tree before this reader can evaluate it.
    weighted : (Expr, U32) -> U32
    weighted(Number(n), by) -> n * by
    weighted(Negate(inner), by) -> 100 - weighted(inner, by + 1)
    weighted(Group(inner), by) -> weighted(inner, by)
    weighted(Add(a, b), by) -> weighted(a, by) + weighted(b, by)

    app : {stdin: List(U8), *} -> Str
    app(input) -> input.stdin.fold(0, |sum, byte| sum + step(byte)).inspect()
";

/// `1+-(2+3)+4` is nine nodes.
const WHOLE: &str = "[byte + '1', '+', '-', '(', '2', '+', '3', ')', '+', '4']";

fn parser_program(step: &str) -> StepCost {
    StepCost::of(&format!("{PARSER}{step}"))
}

#[test]
fn parsed_tree_is_built_in_a_region() {
    let cost = parser_program(&format!(
        "
        step : U8 -> U32
        step(byte) -> sum({WHOLE}) is (
          Ok((expr, [])) then weighted(expr, 1)
          _ then 0
        )
        "
    ));
    assert_eq!(cost.calls_to("region.bump"), 9 * STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("region.release"), STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("cell.release"), 0, "{cost:?}");
    assert_eq!(cost.printed(), "19000");
}

/// The fold is the only reader of the parsed tree, so the two are fused. Even a
/// failed parse, which would leave a partial tree, needs no region.
#[test]
fn single_reader_fuses_the_parse_and_fold() {
    for (text, expected) in [
        (WHOLE, "20000"),
        ("[byte + '1', '+', '-', '(', '2', '+', '3']", "200"),
    ] {
        let cost = parser_program(&format!(
            "
            step : U8 -> U32
            step(byte) -> sum({text}) is (
              Ok((expr, [])) then value(expr)
              _ then 1
            )
            "
        ));
        assert_eq!(cost.printed(), expected);
        assert_eq!(cost.calls_to("region.bump"), 0, "{cost:?}");
        assert_eq!(cost.calls_to("cell.release"), 0, "{cost:?}");
        assert!(cost.calls_to("factor.fold") >= STEPS, "{cost:?}");
    }
}

/// The text ends inside the group, after four nodes are built. The caller
/// drops the failed result, which frees them.
#[test]
fn failed_parse_frees_its_partial_tree() {
    let cost = parser_program(
        "
        step : U8 -> U32
        step(byte) -> sum([byte + '1', '+', '-', '(', '2', '+', '3']) is (
          Ok((expr, _)) then weighted(expr, 1)
          Error(_) then 1
        )
        ",
    );
    assert_eq!(cost.calls_to("region.bump"), 4 * STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("region.release"), STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("cell.release"), 0, "{cost:?}");
    assert_eq!(cost.printed(), "200");
}

fn assert_parsed_into_cells(cost: &StepCost) {
    assert_eq!(cost.calls_to("region.bump"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("region.release"), 0, "{cost:?}");
}

/// If `more` fails, it returns the tree it was given inside the error, and the
/// caller reads that tree.
#[test]
fn parsed_tree_returned_beside_an_error_is_built_in_cells() {
    let parser = PARSER
        .replace("Problem = [Stopped]", "Problem = [Stopped, Kept(Expr)]")
        .replace(
            "Error(_) then Error(Stopped)",
            "Error(_) then Error(Kept(left))",
        );
    let cost = StepCost::of(&format!(
        "{parser}
        step : U8 -> U32
        step(byte) -> sum([byte + '1', '+', '-', '(', '2', '+', '3']) is (
          Ok((expr, _)) then value(expr)
          Error(Kept(partial)) then value(partial)
          Error(Stopped) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "200");
}

/// `more` takes the parsed tree and builds a longer one on top of it. Both
/// trees are read afterwards.
#[test]
fn parsed_tree_updated_while_it_is_read_is_built_in_cells() {
    let cost = parser_program(&format!(
        "
        step : U8 -> U32
        step(byte) -> sum({WHOLE}) is (
          Ok((expr, _)) then more(expr, ['+', byte + '5']) is (
            Ok((longer, _)) then value(expr) + value(longer)
            Error(_) then 0
          )
          Error(_) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "41000");
}

/// `inside` returns a node of the tree. That node is read after the last use of
/// the tree.
#[test]
fn parsed_tree_whose_subtree_is_kept_is_built_in_cells() {
    let cost = parser_program(&format!(
        "
        inside : Expr -> Expr
        inside(Add(_, right)) -> right
        inside(other) -> other

        step : U8 -> U32
        step(byte) -> sum({WHOLE}) is (
          Ok((expr, _)) then value(inside(expr))
          Error(_) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "800");
}

/// `value` loops over the inside of a group, so it counts the nodes it is
/// given. It is also called on the counted cells of a list, so the parsed tree
/// has to use counted cells too.
#[test]
fn parsed_tree_read_by_a_reader_of_counted_cells_is_built_in_cells() {
    let cost = parser_program(&format!(
        "
        step : U8 -> U32
        step(byte) -> sum({WHOLE}) is (
          Ok((expr, _)) then value(expr) + [Number(U32.of_u8(byte)), Number(7)].map(value).sum()
          Error(_) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "21400");
}
