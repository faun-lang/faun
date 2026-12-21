//! Tests that a tree nothing else can reach is built in a region: its
//! nodes are reserved from a chunk and freed together when the root is
//! released. A tree a node of which can be reached another way keeps a
//! counted cell for each node. The tree is built by one function from
//! numbers, or by a parser's functions from a text.
//!
//! A case is one test. Each measures what 100 more steps of a small
//! program cost, through `StepCost`.

use crate::support;
use crate::support::step_cost::{STEPS, StepCost};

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
    app(input) -> input.stdin.fold(0, |sum, byte| sum + step(byte)).inspect()
";
const NODES: u64 = 15;

/// As `TREE`, but each of the 16 places under the 15 nodes built is one
/// node of key 7 laid out before the program runs.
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
    // Each tree is built in the chunk the one before it gave up.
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

// A dynamic pass keeps the reader separate from construction. With a
// constant pass Barb computes the sum without building the tree.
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

/// The list of trees is read and dropped within the step, once the loop
/// takes the step in, before the step's region is reset.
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

/// `grown` builds a tree that shares every node of the one it is given.
/// Both are read within the step, once the loop takes the step in, before
/// the step's region is reset.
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
    assert_eq!(cost.calls_to("build+value"), NODES * STEPS, "{cost:?}");
    assert_eq!(cost.calls_to("region.bump"), 0, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.printed(), "130000");
}

/// The known node is read where it lies and freed with nothing.
#[test]
fn tree_over_known_nodes_is_built_in_a_region() {
    let cost = StepCost::of(&format!("{TREE_OVER_KNOWN_NODES}{APP}"));
    assert_in_a_region(&cost);
    assert_eq!(cost.printed(), "46400");
}

/// A parser of sums of digits, negations and groups, and `value`, which
/// reads what it parsed and loops over a group's inside.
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
      Ok((right, rest)) then more(Add(left, right), rest)
      Err(_) then Err(Stopped)
    )
    more(left, rest) -> Ok((left, rest))

    factor : List(U8) -> Parsed
    factor(['-', *rest]) -> (
      (inner, rest) = factor(rest)?
      Ok((Negate(inner), rest))
    )
    factor(['(', *rest]) -> sum(rest)? is (
      (inner, [')', *rest]) then Ok((Group(inner), rest))
      _ then Err(Stopped)
    )
    factor([digit, *rest]) if digit.is_digit() then Ok((Number(U32.of_u8(digit - '0')), rest))
    factor(_) -> Err(Stopped)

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

/// With only the fold reading the result, even a failed parse
/// needs no region for a partial tree.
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
          Err(_) then 1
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

/// A failed `more` returns the tree it was given beside the error, and
/// the caller reads it.
#[test]
fn parsed_tree_returned_beside_an_error_is_built_in_cells() {
    let parser = PARSER
        .replace("Problem = [Stopped]", "Problem = [Stopped, Kept(Expr)]")
        .replace("Err(_) then Err(Stopped)", "Err(_) then Err(Kept(left))");
    let cost = StepCost::of(&format!(
        "{parser}
        step : U8 -> U32
        step(byte) -> sum([byte + '1', '+', '-', '(', '2', '+', '3']) is (
          Ok((expr, _)) then value(expr)
          Err(Kept(partial)) then value(partial)
          Err(Stopped) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "200");
}

/// `more` takes the tree over and builds on it, and the tree is read
/// afterwards.
#[test]
fn parsed_tree_updated_while_it_is_read_is_built_in_cells() {
    let cost = parser_program(&format!(
        "
        step : U8 -> U32
        step(byte) -> sum({WHOLE}) is (
          Ok((expr, _)) then more(expr, ['+', byte + '5']) is (
            Ok((longer, _)) then value(expr) + value(longer)
            Err(_) then 0
          )
          Err(_) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "41000");
}

/// `inside` returns a node of the tree, which is read after the tree's
/// last use.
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
          Err(_) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "800");
}

/// `value` loops over a group's inside, so it counts the nodes it is
/// given, and it is given the counted cells of a list too.
#[test]
fn parsed_tree_read_by_a_reader_of_counted_cells_is_built_in_cells() {
    let cost = parser_program(&format!(
        "
        step : U8 -> U32
        step(byte) -> sum({WHOLE}) is (
          Ok((expr, _)) then value(expr) + [Number(U32.of_u8(byte)), Number(7)].map(value).sum()
          Err(_) then 0
        )
        "
    ));
    assert_parsed_into_cells(&cost);
    assert_eq!(cost.printed(), "21400");
}

/// The list being built is fresh, and the parser returns a separate slice
/// of the input. Nested forms own lists of their own.
const FOREST: &str = "
    Form : [Number(Nat), Nested(List(Form))]
    Parsed = Result((Form, List(U8)), [Stopped])

    form : List(U8) -> Parsed
    form([]) -> Err(Stopped)
    form(['(', *rest]) -> inside(rest, [])
    form([byte, *rest]) -> Ok((Number(byte.to_nat()), rest))

    inside : (List(U8), List(Form)) -> Parsed
    inside([], _) -> Err(Stopped)
    inside([')', *rest], found) -> Ok((Nested(found), rest))
    inside(text, found) -> (
      (next, rest) = form(text)?
      inside(rest, found.append(next))
    )

    forest : (List(U8), List(Form)) -> Result(List(Form), [Stopped])
    forest([], found) -> Ok(found)
    forest(text, found) -> (
      (next, rest) = form(text)?
      forest(rest, found.append(next))
    )

    weight : Form -> Nat
    weight(Number(n)) -> n
    weight(Nested(children)) -> children.map(weight).sum() + 1
";

const FOREST_MAIN: &str = "
    read = host.stdin.read_to_end!()
    text = read.ok_or([])
    forest(text, []) is Ok(forms) else return host.exit!(1)
    host.println!(forms.map(weight).sum().inspect())
    host.exit!(0)
";

fn forest_program(body: &str) -> support::Package {
    support::Package::new("forest", &format!("{FOREST}\nmain!(host) -> ({body})"))
}

fn run_forest(body: &str, input: &[u8]) -> support::Called {
    support::run_counting_calls(&forest_program(body).entry(), input)
}

#[test]
fn forest_shares_only_unchanged_prefixes() {
    use support::emitted::{Emitted, Pattern, Stage};

    // Consume a delimiter so Barb leaves the prefix for the forest pass.
    let text = FOREST
        .replace("Number(Nat)", "Text(List(U8))")
        .replace(
            "form([byte, *rest]) -> Ok((Number(byte.to_nat()), rest))",
            "form([' ', *rest]) -> form(rest)
             form(text) -> (
               name = text.take_while(|byte| byte != ' ' & byte != '(' & byte != ')')
               Ok((Text(name), text.drop(name.len() + 1)))
             )",
        )
        .replace(
            "weight(Number(n)) -> n",
            "weight(Text(text)) -> text.len() + text.first().ok_or(0).to_nat()",
        );
    let source = format!("{text}\nmain!(host) -> ({FOREST_MAIN})");
    let appends = |s: &str| {
        Emitted::of(Stage::Claims, s)
            .function("form")
            .count(Pattern::BufferAppend)
    };
    let changed = source.replace("Text(name)", "Text(name.map(|byte| byte + 1))");
    assert_eq!(appends(&source), 1);
    assert!(appends(&changed) > 1);
    for (program, expected) in [(&source, "1036"), (&changed, "1046")] {
        let package = support::Package::new("prefix", program);
        let run =
            support::run_counting_calls(&package.entry(), b"(aa bb cc dd ee ff gg hh ii jj )");
        assert_eq!(run.status, 0);
        assert_eq!(run.written.trim(), expected);
    }
}

/// Text and Nested have the same shape. Only Text owns a counted buffer.
#[test]
fn forest_releases_counted_buffers_inside_nodes() {
    use support::emitted::{Emitted, Stage};

    let source = FOREST
        .replace("Number(Nat)", "Text(List(U8))")
        .replace("Number(byte.to_nat())", "Text([byte, byte])")
        .replace("weight(Number(n)) -> n", "weight(Text(text)) -> text.len()");
    let source = format!("{source}\nmain!(host) -> ({FOREST_MAIN})");
    let emitted = Emitted::of(Stage::Target, &source);
    let drop = emitted.function("destination.drop");
    assert_eq!(drop.calls("nat.release"), 1, "{drop:?}");

    let package = support::Package::new("texts", &source);
    let called = support::run_counting_calls(&package.entry(), b"(abcdefghij)");
    assert_eq!(called.status, 0);
    assert_eq!(called.written.trim(), "21");
    assert_eq!(called.calls_to("destination.reset"), 1);
}

#[test]
fn forest_resets_after_its_last_read() {
    let called = run_forest(FOREST_MAIN, b"(a(b))c");
    assert_eq!(called.status, 0);
    assert_eq!(called.written.trim(), "296");
    assert_eq!(called.calls_to("destination.bump"), 5, "{called:?}");
    assert_eq!(called.calls_to("destination.reset"), 1, "{called:?}");
}

#[test]
fn forest_grows_its_buffer_without_counting_its_elements() {
    let called = run_forest(FOREST_MAIN, &[b'a'; 600]);
    assert_eq!(called.status, 0);
    assert_eq!(called.written.trim(), "58200");
    assert_eq!(called.calls_to("destination.bump"), 600);
    assert_eq!(called.calls_to("destination.reset"), 1);
    assert_eq!(called.calls_to("seq.claim"), 0);
    assert_eq!(called.calls_to("seq.give"), 0);
}

#[test]
fn failed_forest_resets_after_its_partial_result_is_dropped() {
    let called = run_forest(FOREST_MAIN, b"a(b");
    assert_eq!(called.status, 1);
    assert_eq!(called.calls_to("destination.bump"), 2, "{called:?}");
    assert_eq!(called.calls_to("destination.reset"), 1, "{called:?}");
}

#[test]
fn forest_with_an_existing_accumulator_remains_counted() {
    let body = FOREST_MAIN.replace("forest(text, [])", "forest(text, [Number(5)])");
    let called = run_forest(&body, b"(a(b))c");
    assert_eq!(called.status, 0);
    assert_eq!(called.written.trim(), "301");
    assert_eq!(called.calls_to("destination.bump"), 0, "{called:?}");
}

#[test]
fn only_a_fresh_forest_builds_into_the_callers_destination() {
    use faun_machine::ir::StorageSite;
    let existing = FOREST_MAIN.replace("forest(text, [])", "forest(text, [Number(5)])");
    for (body, expected) in [(FOREST_MAIN, true), (existing.as_str(), false)] {
        let package = forest_program(body);
        let report = support::storage_report(&package.entry());
        let inside = report.function("inside").unwrap();
        assert_eq!(inside.site_count(StorageSite::Destination) > 0, expected);
    }
}

#[test]
fn report_marks_the_allocated_forest_and_its_layout() {
    let package = forest_program(FOREST_MAIN);
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_faun"))
        .args(["emit", "storage"])
        .arg(package.entry())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report = String::from_utf8(output.stdout).unwrap();
    assert!(
        report.contains("parameter destination: frame address"),
        "{report}"
    );
    assert!(
        report.contains("build cell in supplied destination"),
        "{report}"
    );
    assert!(
        report.contains("built in a region owned here, reset at"),
        "{report}"
    );
    assert!(
        report.contains("extent and address tag for boundary cleanup"),
        "{report}"
    );
}

#[test]
fn forest_with_a_member_read_after_the_root_remains_counted() {
    let called = run_forest(
        "
        read = host.stdin.read_to_end!()
        text = read.ok_or([])
        forest(text, []) is Ok(forms) else return host.exit!(1)
        kept = forms.first().ok_or(Number(0))
        host.println!(forms.map(weight).sum().inspect())
        host.println!(weight(kept).inspect())
        host.exit!(0)
        ",
        b"(a(b))c",
    );
    assert_eq!(called.status, 0);
    assert_eq!(called.written.trim(), "296\n197");
    assert_eq!(called.calls_to("destination.bump"), 0, "{called:?}");
}

#[test]
fn regional_append_preserves_two_views_of_the_same_prefix() {
    let text = FOREST.replace(
        "inside([')', *rest], found) -> Ok((Nested(found), rest))",
        "inside([')', *rest], found) -> (
          left = Nested(found.append(Number(40)))
          right = Nested(found.append(Number(60)))
          Ok((Nested(found.append(left).append(right)), rest))
        )",
    );
    let package = support::Package::new(
        "forked-forest",
        &format!("{text}\nmain!(host) -> ({FOREST_MAIN})"),
    );
    let called = support::run_counting_calls(&package.entry(), b"(a)");
    assert_eq!(called.status, 0);
    assert_eq!(called.written.trim(), "394");
    assert!(called.calls_to("destination.buffer.grow") > 0, "{called:?}");
}

const DIGIT_FORM: &str = "
    form(text is [first, *_]) if first.is_digit() then (
      digits = text.take_while(.is_digit())
      value = digits.fold(0, |n, digit| n * 10 + (digit - '0').to_nat())
      Ok((Number(value), text.drop(digits.len() + 1)))
    )
    form([_, *rest]) -> form(rest)
";

fn run_digit_forest(form: &str, input: &[u8]) -> support::Called {
    let text = FOREST.replace(
        "form([byte, *rest]) -> Ok((Number(byte.to_nat()), rest))",
        form,
    );
    let package = support::Package::new(
        "digit-forest",
        &format!("{text}\nmain!(host) -> ({FOREST_MAIN})"),
    );
    support::run_counting_calls(&package.entry(), input)
}

#[test]
fn digit_scans_reuse_a_workspace_and_can_outgrow_it() {
    let input = b"1  1111111111111111111111111111111111111111  2";
    // Seed the fold from the length so the two reads cannot fuse.
    // Independent reads now eliminate the digit buffer altogether.
    let dependent = DIGIT_FORM.replace("digits.fold(0,", "digits.fold(digits.len() % 2,");
    // Skipping one separator shares the input. Skip two to exercise scratch.
    let pair = dependent.replace("digits.len() + 1", "digits.len() + 2");
    let called = run_digit_forest(&pair, input);
    assert_eq!(called.status, 0);
    assert_eq!(
        called.written.trim(),
        "1111111111111111111111111111111111111134"
    );
    assert_eq!(called.calls_to("destination.scratch"), 3, "{called:?}");

    let shared = run_digit_forest(&dependent, input);
    assert_eq!(shared.status, 0);
    assert_eq!(shared.written, called.written);
    assert_eq!(shared.calls_to("destination.scratch"), 0, "{shared:?}");
}

#[test]
fn digit_scan_read_twice_keeps_ordinary_storage() {
    let form = DIGIT_FORM.replace(
        "Number(value)",
        "Number(value + digits.map(.to_nat()).sum())",
    );
    let called = run_digit_forest(&form, b"12 3");
    assert_eq!(called.status, 0);
    assert_eq!(called.written.trim(), "165");
    assert_eq!(called.calls_to("destination.scratch"), 0, "{called:?}");
}

fn two_folds() -> String {
    format!(
        r"{FOREST}
        size : Form -> Nat
        size(Number(_)) -> 1
        size(Nested(xs)) -> 1 + xs.map(size).sum()

        main!(host) -> (
          read = host.stdin.read_to_end!()
          text = read.ok_or([])
          forest(text, []) is Ok(forms) else return host.exit!(1)
          host.println!(forms.map(size).sum().inspect())
          host.println!(forms.len().inspect())
          host.println!(forms.map(weight).sum().inspect())
          host.exit!(0)
        )
        "
    )
}

#[test]
fn private_forest_computes_both_sums_and_the_top_level_length() {
    let program = support::Package::new("forest-sums", &two_folds());
    let compiled = program.compile();
    for (text, expected) in [
        ("", "0\n0\n0\n"),
        ("()", "1\n1\n1\n"),
        ("(a(b))c", "5\n2\n296\n"),
        ("a()b", "3\n3\n196\n"),
    ] {
        let called = compiled.count_calls(text.as_bytes());
        assert_eq!(called.status, 0);
        assert_eq!(called.written, expected);
        assert_eq!(called.calls_to("destination.bump"), 0, "{called:?}");
        assert_eq!(called.calls_to("cell.take"), 0, "{called:?}");
    }
    let failed = compiled.count_calls(b"a(b");
    assert_eq!(failed.status, 1);
    assert_eq!(failed.written, "");
    assert_eq!(failed.calls_to("destination.bump"), 0);
}

#[test]
fn extra_forest_observations_still_see_the_original_items() {
    let source = two_folds();
    let first = source.replace(
        "host.exit!(0)",
        r"
          first = forms.first() is (
            Ok(Number(n)) then n
            _ then 0
          )
          host.println!(first.inspect())
          host.exit!(0)",
    );
    let lengths = source.replace("1 + xs.map(size).sum()", "xs.len() + xs.map(size).sum()");
    for (program, expected) in [(first, "5\n2\n296\n97\n"), (lengths, "6\n2\n296\n")] {
        let package = support::Package::new("observed-forest", &program);
        let called = support::run_counting_calls(&package.entry(), b"a(b(c))");
        assert_eq!(called.status, 0);
        assert_eq!(called.written, expected);
    }
}
