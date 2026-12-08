//! Tests of what a counted cell costs: the words before its fields, and
//! the code that gives it up, read from `faun emit target` for x86-64.
//!
//! A test named `gap_` checks a behaviour the compiler lacks, through
//! `assert_gap`.

mod support;

use support::assert_gap;
use support::emitted::{Emitted, Stage};

/// `simplify` returns a subtree it was given, so the tree is counted, not
/// built in a region, and its cells are given up one by one.
const SHARED_TREE: &str = "
    Expr : [Number(U64), Add(Expr, Expr)]

    build : (Nat, U64) -> Expr
    build(0, value) -> Number(value % 3)
    build(depth, value) -> Add(build(depth - 1, value * 3), build(depth - 1, value + 1))

    simplify : Expr -> Expr
    simplify(Number(value)) -> Number(value)
    simplify(Add(left, right)) -> (simplify(left), simplify(right)) is (
      (Number(0), b) then b
      (a, b) then Add(a, b)
    )

    evaluate : Expr -> U64
    evaluate(Number(value)) -> value
    evaluate(Add(left, right)) -> evaluate(left) + evaluate(right)

    main!(host) -> (
      tree = simplify(build(host.args.len() + 3, U64.of_nat(host.args.len())))
      host.exit!(U8.wrap(evaluate(tree)))
    )
";

/// A cell's fields follow its size, its count, and a word holding its tag
/// and where its descriptor lies. A header of the count alone would put
/// the first field one word in.
#[test]
fn gap_cell_fields_follow_one_header_word() {
    let emitted = Emitted::of(Stage::Target, SHARED_TREE);
    let build = emitted.function("build");
    assert!(build.count(", Bytes(24), ") > 0, "{build:?}");
    assert_gap(build.count(", Bytes(8), ") > 0, build);
}

/// One routine gives up every cell, finding its fields through a table of
/// descriptors and walking them in a loop, though `Number` holds nothing
/// counted and `Add` holds two cells at known places.
#[test]
fn gap_cell_release_walks_no_descriptor() {
    let emitted = Emitted::of(Stage::Target, SHARED_TREE);
    let release = emitted.function("cell.release");
    assert_gap(release.count("loop ") == 0, release);
}
