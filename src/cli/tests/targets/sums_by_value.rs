//! Tests sums that are held without a cell and contain two lists or a tree. The
//! programs pass them across calls and store them in a list and a static table,
//! on every machine.
//!
//! `emitted/placement.rs` checks that no cell is built.

use crate::support::{MACHINES, Package, Ran, faun};

const SOURCE: &str = r#"
        Tree : [Leaf, Node(Tree, Nat, Tree)]

        Cut : [Short(Nat), Cut(List(Nat), List(Nat))]

        Lookup : [Missing, Found(Tree, Nat)]

        Wide : [Narrow(Nat), Wide(List(Nat), List(Nat), List(Nat))]

        cut : (List(Nat), Nat) -> Cut
        cut(list, at) if at > list.size() then Short(list.size())
        cut(list, at) -> Cut(list.keep(at), list.drop(at))

        inserted : (Tree, Nat) -> Tree
        inserted(Leaf, key) -> Node(Leaf, key, Leaf)
        inserted(Node(left, at, right), key) if key < at then Node(inserted(left, key), at, right)
        inserted(Node(left, at, right), key) -> Node(left, at, inserted(right, key))

        lookup : (Tree, Nat, Nat) -> Lookup
        lookup(Leaf, _, _) -> Missing
        lookup(Node(left, at, right), key, depth) if key < at then lookup(left, key, depth + 1)
        lookup(Node(left, at, right), key, depth) if key > at then lookup(right, key, depth + 1)
        lookup(tree, _, depth) -> Found(tree, depth)

        size : Tree -> Nat
        size(Leaf) -> 0
        size(Node(left, _, right)) -> 1 + size(left) + size(right)

        wide : (List(Nat), Nat) -> Wide
        wide(list, 0) -> Narrow(list.size())
        wide(list, n) -> Wide(list.keep(n), list.drop(n), list)

        total : List(Nat) -> Nat
        total(list) -> list.fold(0, |sum, each| sum + each)

        score : Cut -> Nat
        score(Short(len)) -> len
        score(Cut(front, back)) -> total(front) * 100 + total(back)

        table : List(Lookup)
        table = [Missing, Found(Node(Leaf, 1, Leaf), 2), Missing, Found(Leaf, 5)]

        depth : Lookup -> Nat
        depth(Missing) -> 1
        depth(Found(tree, depth)) -> size(tree) * 10 + depth

        main!(host) -> (
          args = host.args!()
          n = args.size()
          list = List.range(n + 5)
          tree = [4, 2, 6, 1, 3].fold(Leaf, |tree, key| inserted(tree, key + n))
          cuts = [cut(list, n + 1), cut(list, n + 9), Short(7), Cut([n], [n + 1])]
          found = lookup(tree, n + 2, 0) is (
            Found(under, depth) then size(under) * 10 + depth
            Missing then 99
          )
          missing = lookup(tree, n + 9, 0) is (
            Found(under, depth) then size(under) * 10 + depth
            Missing then 99
          )
          wider = [wide(list, n), wide(list, n + 2)].map(|each| each is (
            Narrow(len) then len
            Wide(front, back, all) then total(front) + back.size() + all.size()
          ))
          tabled = table.drop(n - 1).map(depth).fold(0, |sum, each| sum * 100 + each)
          scores = cuts.map(score).map(|each| each.inspect()).join(",")
          widths = wider.map(|each| each.inspect()).join(",")
          host.println!("${tabled} ${scores} ${found} ${missing} ${widths}")
          host.exit!(0)
        )
        "#;

#[test]
fn sums_of_lists_and_trees_run_everywhere() {
    let package = Package::new("sums-by-value", SOURCE);
    for target in MACHINES {
        let Ran {
            status,
            stdout,
            stderr,
        } = faun(&["run", "--target", target], &package.entry(), &[], b"");
        assert_eq!(
            (status, stdout.trim()),
            (Some(0), "1120105 114,6,7,102 31 99 11,12"),
            "{target}: {stderr}"
        );
    }
}
