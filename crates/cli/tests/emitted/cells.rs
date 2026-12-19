//! Tests of what a counted cell costs: the words before its fields, and
//! the code that gives it up, read from `faun emit target` for x86-64.

use crate::support;
use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::faun;
use crate::support::step_cost::StepCost;
use faun_machine::ir::{Binary, Offset, Width};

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
      args = host.args!()
      tree = simplify(build(args.len() + 3, U64.wrap(args.len())))
      host.exit!(U8.wrap(evaluate(tree)))
    )
";

/// A cell's fields follow its count alone: an `Add` of two links takes
/// three words from its size's run. The address the program holds is a
/// word before the count, so its fields lie where they always have.
#[test]
fn cell_fields_follow_one_header_word() {
    let emitted = Emitted::of(Stage::Target, SHARED_TREE);
    let build = emitted.function("build");
    assert!(build.calls("cell.take") > 0, "{build:?}");
    assert!(build.count(Pattern::LastArgument(24)) > 0, "{build:?}");
    assert_eq!(build.count(Pattern::LastArgument(32)), 0, "{build:?}");
}

/// A cell's tag is the low bits of its address: a match reads no memory
/// for it, and where it has tested the tag, reads each field at the
/// address past the tag, with nothing to clear.
#[test]
fn cell_tag_is_read_from_its_address() {
    let emitted = Emitted::of(Stage::Target, SHARED_TREE);
    let evaluate = emitted.function("evaluate");
    assert_eq!(
        evaluate.count(Pattern::Load(Width::Bits16)),
        0,
        "{evaluate:?}"
    );
    assert_eq!(
        evaluate.count(Pattern::Load(Width::Bits32)),
        0,
        "{evaluate:?}"
    );
    assert_eq!(
        evaluate.count(Pattern::Binary(Binary::And)),
        0,
        "{evaluate:?}"
    );
    assert!(
        evaluate.count(Pattern::At(Offset::Bytes(15))) > 0,
        "{evaluate:?}"
    );
}

/// `Circle` is the only case built with fields as the program runs, but
/// a `Square` laid out in the image joins the same lists: a cell is not
/// taken to lie at its address for the cases built alone.
#[test]
fn cell_laid_out_in_the_image_keeps_its_tag_in_its_address() {
    let package = support::Package::new(
        "shapes",
        "
        Shape : [Dot, Circle(U64), Square(U64, U64)]

        area : Shape -> U64
        area(Dot) -> U64.wrap(0)
        area(Circle(r)) -> r * U64.wrap(3)
        area(Square(a, b)) -> a * b

        main! : Host => []
        main!(host) -> (
          args = host.args!()
          n = U64.wrap(args.len())
          fixed = [Square(U64.wrap(5), U64.wrap(7)), Dot, Circle(U64.wrap(2))]
          all = fixed.append(Circle(n))
          host.exit!(U8.wrap(all.fold(U64.wrap(0), |sum, shape| sum + area(shape))))
        )
        ",
    );
    let ran = faun(&["run"], &package.entry(), &["x", "y"], b"");
    assert_eq!(ran.status, Some(35 + 6 + 9), "{}", ran.stderr);
}

/// `Expr`'s release routine knows where `Add` holds its two cells, and
/// that `Number` holds nothing counted: it walks no descriptor. It gives up
/// the first cell with a call and the last with a tail call.
#[test]
fn cell_release_walks_no_descriptor() {
    let emitted = Emitted::of(Stage::Target, SHARED_TREE);
    let release = emitted.function("cell.release");
    assert_eq!(release.count(Pattern::Loop), 0, "{release:?}");
    assert_eq!(release.calls("cell.release"), 1, "{release:?}");
    let shown = format!("{release:?}");
    assert_eq!(shown.matches("TailCall cell.release").count(), 1, "{shown}");
}

/// Each step builds a tree, shares it, reads it and gives it up whole.
/// Every cell built goes back to its size's run, so twice the steps take
/// no more runs from the heap and grow it no further.
#[test]
fn shared_trees_given_up_free_every_cell() {
    let cost = StepCost::of(&format!(
        "{}
        rooted : Expr -> U64
        rooted(Number(value)) -> value
        rooted(Add(_, _)) -> 1

        weigh : (Nat, U64) -> U64
        weigh(0, sum) -> sum
        weigh(left, sum) -> (
          tree = simplify(build(4, U64.wrap(left)))
          weigh(left - 1, sum + evaluate(tree) + rooted(tree))
        )

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> weigh(input.stdin.len(), 0).inspect()
        ",
        SHARED_TREE.split("main!").next().unwrap()
    ));
    assert_eq!(cost.printed(), "2000", "{cost:?}");
    assert!(cost.calls_to("cell.release") > 0, "{cost:?}");
    assert_eq!(cost.calls_to("cell.run"), 0, "{cost:?}");
    assert_eq!(cost.calls_to("grow"), 0, "{cost:?}");
}

/// A million `B0` nodes, each holding the next as its last cell field, are
/// given up with the release jumping to the next node's: a frame a level
/// would overflow eight megabytes of stack.
#[test]
fn deep_chain_is_given_up_in_no_stack() {
    let package = support::Package::new(
        "deep",
        "
        T0 : [A0, B0(Nat, T0), C0(T0, T0)]

        main! : Host => []
        main!(host) -> (
          args = host.args!()
          n = Nat.from_utf8(args.get(1).ok_or([])).ok_or(7)
          t = List.range(n).fold(A0, |a, x| B0(x, a))
          top = (t is (
            B0(k, _) then k
            _ then 0
          ))
          host.println!(\"${top}\")
          host.exit!(0)
        )
        ",
    );
    let ran = faun(&["run"], &package.entry(), &["1000000"], b"");
    assert_eq!(ran.status, Some(0), "{}", ran.stderr);
    assert_eq!(ran.stdout.trim(), "999999");
}

/// A list of strings is given up by a routine that knows an element is
/// three words holding one buffer: it loops over the elements and over
/// nothing else, where a descriptor's claims were a loop inside it.
#[test]
fn buffer_release_walks_no_descriptor() {
    let emitted = Emitted::of(
        Stage::Target,
        "
        built : Nat -> List(Str)
        built(n) -> List.range(n).fold([], |words, i| words.append(i.inspect()))

        main!(host) -> (
          args = host.args!()
          words = built(args.len() + 3)
          host.exit!(U8.wrap(words.len()))
        )
        ",
    );
    let give = emitted.function("seq.give.0");
    assert_eq!(give.count(Pattern::Loop), 1, "{give:?}");
    assert_eq!(give.count(Pattern::Binary(Binary::Mul)), 1, "{give:?}");
}
