//! Tests that a value is changed in place if nothing else holds it.
//!
//! A new cell uses the block of the one that was just destructured, and a list,
//! map or set is updated without a copy. A loop reads a buffer's count once.
//!
//! Most tests measure what 100 more steps of a small program cost, through
//! `StepCost`. The rest read a function from `faun emit target`. A test named
//! `gap_` checks for something that the compiler can't do yet, through
//! `assert_gap`.

use crate::support::emitted::{Emitted, Pattern, Stage};
use crate::support::step_cost::{STEPS, StepCost};
use crate::support::{self, assert_gap};
use faun_machine::ir::Offset;

/// A tree of 15 nodes, and `rounds`, which applies `bump` to the tree on each
/// step.
const TREE: &str = "
    Tree : [Leaf, Node(Tree, U32, Tree)]

    build : (Nat, U32) -> Tree
    build(0, _) -> Leaf
    build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

    total : Tree -> U32
    total(Leaf) -> 0
    total(Node(left, key, right)) -> total(left) + key + total(right)

    rounds : (Tree, Nat) -> Tree
    rounds(tree, 0) -> tree
    rounds(tree, left) -> rounds(bump(tree), left - 1)

    app : {stdin: List(U8), *} -> Str
    app(input) -> total(rounds(build(4, 1), input.stdin.size())).inspect()
";
const NODES: u64 = 15;

#[test]
fn rebuilt_node_reuses_its_block() {
    let cost = StepCost::of(&format!(
        "{TREE}
        bump : Tree -> Tree
        bump(Leaf) -> Leaf
        bump(Node(left, key, right)) -> Node(bump(left), key + 1, bump(right))
        "
    ));
    assert_eq!(cost.printed(), "3120");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

/// The next round still reads the tree that `bump` was given, so `bump` can't
/// reuse the tree's nodes.
#[test]
fn shared_node_is_copied() {
    let cost = StepCost::of(
        "
        Tree : [Leaf, Node(Tree, U32, Tree)]

        build : (Nat, U32) -> Tree
        build(0, _) -> Leaf
        build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

        total : Tree -> U32
        total(Leaf) -> 0
        total(Node(left, key, right)) -> total(left) + key + total(right)

        bump : Tree -> Tree
        bump(Leaf) -> Leaf
        bump(Node(left, key, right)) -> Node(bump(left), key + 1, bump(right))

        rounds : (Tree, Tree, Nat, U32) -> U32
        rounds(tree, _, 0, sum) -> sum + total(tree)
        rounds(tree, older, left, sum) -> rounds(bump(tree), tree, left - 1, sum + total(older))

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          tree = build(4, 1)
          rounds(tree, tree, input.stdin.size(), 0).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "322635");
    assert_eq!(cost.allocations(), NODES * STEPS, "{cost:?}");
}

/// `node` runs a loop before it builds its node. Once `node` is inlined, the
/// node is built inside that loop.
#[test]
fn node_built_in_a_loop_reuses_its_block() {
    let cost = StepCost::of(&format!(
        "{TREE}
        node : (Tree, U32, Tree, Nat) -> Tree
        node(left, key, right, 0) -> Node(left, key, right)
        node(left, key, right, wait) -> node(left, key + 1, right, wait - 1)

        bump : Tree -> Tree
        bump(Leaf) -> Leaf
        bump(Node(left, key, right)) -> node(bump(left), key, bump(right), 1)
        "
    ));
    assert_eq!(cost.printed(), "3120");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

#[test]
fn node_of_another_size_is_allocated() {
    let cost = StepCost::of(
        "
        Chain : [End, One(U32, Chain), Two(U32, U32, Chain)]

        chain : (Nat, Chain) -> Chain
        chain(0, rest) -> rest
        chain(left, rest) -> chain(left - 1, One(U32.wrap(left), Two(1, 2, rest)))

        flip : Chain -> Chain
        flip(End) -> End
        flip(One(x, rest)) -> Two(x, x + 1, flip(rest))
        flip(Two(x, _, rest)) -> One(x + 1, flip(rest))

        weigh : (Chain, U32) -> U32
        weigh(End, sum) -> sum
        weigh(One(x, rest), sum) -> weigh(rest, sum + x)
        weigh(Two(x, y, rest), sum) -> weigh(rest, sum + x + y)

        rounds : (Chain, Nat) -> Chain
        rounds(links, 0) -> links
        rounds(links, left) -> rounds(flip(links), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> weigh(rounds(chain(8, End), input.stdin.size()), 0).inspect()
        ",
    );
    assert_eq!(cost.printed(), "2460");
    assert_eq!(cost.allocations(), 16 * STEPS, "{cost:?}");
}

/// Changing a node's count stores only the count, 4 bytes. It doesn't store the
/// links or the key again, or the tag, which is part of the node's address.
#[test]
fn changed_field_of_node_is_the_only_one_stored() {
    let cost = StepCost::of(
        "
        Tree : [Leaf, Node(Tree, U32, U32, Tree)]

        seen : Tree -> Tree
        seen(Leaf) -> Leaf
        seen(Node(left, key, count, right)) -> Node(left, key, count + 1, right)

        count : Tree -> U32
        count(Leaf) -> 0
        count(Node(_, _, count, _)) -> count

        rounds : (Tree, Nat) -> Tree
        rounds(tree, 0) -> tree
        rounds(tree, left) -> rounds(seen(tree), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          steps = input.stdin.size()
          count(rounds(Node(Leaf, U32.wrap(steps), 0, Leaf), steps)).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "200");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.stored_bytes(), 4 * STEPS, "{cost:?}");
}

/// A body is stored as its four numbers, 16 bytes. Changing `x` stores 4.
#[test]
fn changed_field_of_list_element_is_the_only_one_stored() {
    let cost = StepCost::of(
        "
        Body = {x: U32, y: U32, vx: U32, vy: U32}

        drift : (List(Body), Nat) -> List(Body)
        drift(bodies, 0) -> bodies
        drift(bodies, left) -> (
          at = left % 8
          if bodies.get(at) is Ok(body) then drift(bodies.set(at, {x: body.x + body.vx, *body}), left - 1) else bodies
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          n = U32.wrap(input.stdin.size())
          bodies = List.range(8).map(|i| {x: n, y: n + 1, vx: U32.wrap(i) + n, vy: n * 3})
          drift(bodies, input.stdin.size()).fold(0, |sum, body| sum + body.x + body.y + body.vy).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "48708");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
    assert_eq!(cost.stored_bytes(), 4 * STEPS, "{cost:?}");
}

/// Returns a program in which `tally` replaces one of 1000 counts on each step.
///
/// `signature` and `step` are the type and the clauses of `tally`, which say
/// what else it is passed. `start` is the first call.
fn tally(signature: &str, step: &str, start: &str) -> String {
    format!(
        "
        tally : {signature}
        {step}

        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          zeros = List.repeat(0, 1000)
          {start}.inspect()
        )
        "
    )
}

#[test]
fn unshared_list_is_replaced_in_place() {
    for update in [
        "counts.set(key, counts.get(key).ok_or(0) + 1)",
        "((old, cleared) = counts.replace(key, 0)\n cleared.set(key, old + 1))",
    ] {
        let cost = StepCost::of(&tally(
            "(List(U32), Nat) -> U32",
            &format!(
                "tally(counts, 0) -> counts.sum()
            tally(counts, left) -> (
              key = left * left % 1000
              tally({update}, left - 1)
            )"
            ),
            "tally(zeros, input.stdin.size())",
        ));
        assert_eq!(cost.printed(), "200");
        assert_eq!(cost.calls_to("seq.own"), 0, "{cost:?}");
        assert_eq!(cost.stored_bytes(), 4 * STEPS, "{cost:?}");
    }
}

#[test]
fn previous_list_never_read_is_dropped() {
    let cost = StepCost::of(&tally(
        "(List(U32), List(U32), Nat) -> U32",
        "tally(counts, _, 0) -> counts.sum()
        tally(counts, before, left) -> (
          key = left * left % 1000
          tally(counts.set(key, counts.get(key).ok_or(0) + 1), counts, left - 1)
        )",
        "tally(zeros, zeros, input.stdin.size())",
    ));
    assert_eq!(cost.printed(), "200");
    assert_eq!(cost.calls_to("seq.own"), 0, "{cost:?}");
}

/// The next step reads one element of the list from before this step's change.
/// If the compiler read that element before it writes to the list, it wouldn't
/// need a copy.
#[test]
fn gap_previous_list_read_next_step_is_not_copied() {
    let cost = StepCost::of(&tally(
        "(List(U32), List(U32), Nat, U32) -> U32",
        "tally(counts, _, 0, drift) -> counts.sum() + drift
        tally(counts, before, left, drift) -> (
          key = left * left % 1000
          tally(counts.set(key, counts.get(key).ok_or(0) + 1), counts, left - 1, drift + before.get(key).ok_or(0))
        )",
        "tally(zeros, zeros, input.stdin.size(), 0)",
    ));
    assert_eq!(cost.printed(), "318");
    assert_gap(cost.calls_to("seq.own") == 0, &cost);
}

#[test]
fn unshared_map_is_updated_in_place() {
    let cost = StepCost::of(
        "
        fill : (Map(U32, U32), Nat) -> Map(U32, U32)
        fill(map, 0) -> map
        fill(map, left) -> fill(map.insert(U32.wrap(left % 8), U32.wrap(left)), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          start = List.range(8).fold(Map.empty, |map, key| map.insert(U32.wrap(key), 0))
          fill(start, input.stdin.size()).fold(0, |sum, _, value| sum + value).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "36");
    assert_eq!(
        cost.calls_to("seq.own") + cost.calls_to("seq.grow"),
        0,
        "{cost:?}"
    );
}

#[test]
fn previous_map_read_next_step_is_not_copied() {
    let cost = StepCost::of(
        "
        fill : (Map(U32, U32), Map(U32, U32), Nat, Nat) -> Nat
        fill(map, before, 0, sum) -> sum + map.size() + before.size()
        fill(map, before, left, sum) ->
          fill(map.insert(U32.wrap(left % 8), U32.wrap(left)), map, left - 1, sum + before.size())

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          start = List.range(8).fold(Map.empty, |map, key| map.insert(U32.wrap(key), 0))
          fill(start, start, input.stdin.size(), 0).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "1616");
    assert_eq!(cost.calls_to("seq.own"), 0, "{cost:?}");
}

/// As the set fills up, it is copied now and then to compact the entries that
/// were removed. It must not be copied on every step.
#[test]
fn unshared_set_is_updated_in_place() {
    let cost = StepCost::of(
        "
        churn : (Set(U32), Nat) -> Set(U32)
        churn(set, 0) -> set
        churn(set, left) ->
          churn(set.insert(U32.wrap(left % 8)).remove(U32.wrap((left + 4) % 8)), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> churn(Set.empty, input.stdin.size()).size().inspect()
        ",
    );
    assert_eq!(cost.printed(), "4");
    assert_eq!(cost.calls_to("seq.own"), 0, "{cost:?}");
    assert!(cost.calls_to("seq.grow") < STEPS / 2, "{cost:?}");
}

#[test]
fn unshared_sorted_map_is_updated_in_place() {
    let cost = StepCost::of(
        "
        fill : (SortedMap(U32, U32), Nat) -> SortedMap(U32, U32)
        fill(map, 0) -> map
        fill(map, left) -> fill(map.insert(U32.wrap(left % 8), U32.wrap(left)), left - 1)

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          start = List.range(8).fold(SortedMap.empty, |map, key| map.insert(U32.wrap(key), 0))
          fill(start, input.stdin.size()).to_list().fold(0, |sum, (_, value)| sum + value).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "36");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

#[test]
fn unshared_sorted_map_updates_its_values_in_place() {
    for update in [
        "map.update(left % 8, .append(left))",
        "map.update_or(left % 8, [], .append(left))",
    ] {
        let cost = StepCost::of(&format!(
            "
            fill : (SortedMap(Nat, List(Nat)), Nat) -> SortedMap(Nat, List(Nat))
            fill(map, 0) -> map
            fill(map, left) -> fill({update}, left - 1)

            app : {{stdin: List(U8), *}} -> Str
            app(input) -> (
              start = List.range(8).fold(SortedMap.empty, |map, key| map.insert(key, []))
              fill(start, input.stdin.size()).fold(0, |total, _, values| total + values.size()).inspect()
            )
            "
        ));
        assert!(cost.allocations() < STEPS / 2, "{update}: {cost:?}");
    }
}

/// The reference count is the second word of a buffer.
const COUNT: Pattern = Pattern::At(Offset::Words(1));

/// `walk` is called twice so that it stays a function. Both calls pass the same
/// list, so `walk` can't assume that nothing else holds it.
fn emitted_loop(step: &str) -> Emitted {
    Emitted::of(
        Stage::Target,
        &format!(
            "
            {step}

            main!(host) -> (
              args = host.args!()
              n = args.size()
              marks = List.repeat(U32.wrap(n), n + 40)
              host.exit!(U8.wrap(walk(marks, 0, 1).sum() + walk(marks, 1, 2).sum()))
            )
            "
        ),
    )
}

#[test]
fn loop_replacing_elements_reads_the_count_once() {
    let emitted = emitted_loop(
        "walk : (List(U32), Nat, U32) -> List(U32)
        walk(marks, at, value) ->
          if at >= marks.size() then marks
          else walk(marks.set(at, value + marks.get(at).ok_or(0)), at + 3, value * 5)",
    );
    let walk = emitted.function("walk");
    assert!(walk.count(COUNT) > 0, "{walk:?}");
    // If the list is shared, it is copied right after the test at the entry.
    // Calling `seq.own` would test the same count again and double the
    // capacity.
    assert_eq!(walk.count(Pattern::CallPrefix("seq.own")), 0, "{walk:?}");
    assert_eq!(walk.count_in_loops(COUNT), 0, "{walk:?}");
}

#[test]
fn loop_appending_reads_the_count_once() {
    let emitted = emitted_loop(
        "walk : (List(U32), Nat, U32) -> List(U32)
        walk(marks, at, value) ->
          if value % 1000 == 999 then marks
          else walk(marks.append(value + marks.get(at).ok_or(0)), at + 3, value * 5 + 1)",
    );
    let walk = emitted.function("walk");
    assert!(walk.count(COUNT) > 0, "{walk:?}");
    assert_eq!(walk.count_in_loops(COUNT), 0, "{walk:?}");
}

/// The list is passed to `keep` before each append. Something else may then
/// hold it, so its count has to be read on every step.
#[test]
fn loop_appending_to_a_list_it_hands_on_reads_the_count_each_time() {
    let emitted = emitted_loop(
        "walk : (List(U32), Nat, U32) -> List(U32)
        walk(marks, at, value) ->
          if value % 1000 == 999 then marks
          else walk(keep(marks).append(value + marks.get(at).ok_or(0)), at + 3, value * 5 + 1)

        keep : List(U32) -> List(U32)
        keep(marks) -> if marks.size() > 1000000 then [] else marks",
    );
    let walk = emitted.function("walk");
    assert!(walk.count_in_loops(COUNT) > 0, "{walk:?}");
}

/// `stamp` calls itself twice so that it stays a function. Every caller passes
/// it a list that nothing else holds.
#[test]
fn function_every_caller_passes_an_unshared_list_reads_no_count() {
    let emitted = Emitted::of(
        Stage::Target,
        "
        stamp : (List(U32), Nat, Nat) -> List(U32)
        stamp(marks, at, 0) -> marks.set(at, U32.wrap(at))
        stamp(marks, at, depth) -> stamp(stamp(marks, at, depth - 1), at + depth, depth - 1)

        main!(host) -> (
          args = host.args!()
          n = args.size()
          host.exit!(U8.wrap(stamp(List.repeat(U32.wrap(n), n + 40), 0, 4).sum()))
        )
        ",
    );
    let stamp = emitted.function("stamp");
    assert_eq!(stamp.count(COUNT), 0, "{stamp:?}");
}

/// Every caller starts `walk` with the empty list, which has no room. So the
/// first append allocates a buffer that nothing else holds, and the count never
/// has to be read.
#[test]
fn loop_every_caller_starts_empty_reads_no_count() {
    let emitted = Emitted::of(
        Stage::Target,
        "
        walk : (List(U32), U32) -> List(U32)
        walk(marks, value) ->
          if value % 1000 == 999 then marks
          else walk(marks.append(value), value * 5 + 1)

        main!(host) -> (
          args = host.args!()
          n = U32.wrap(args.size())
          host.exit!(U8.wrap(walk([], n).sum() + walk([], n + 1).sum()))
        )
        ",
    );
    let walk = emitted.function("walk");
    assert_eq!(walk.count(COUNT), 0, "{walk:?}");
}

const LIST_TREE: &str = "
    Branch : {children: List(Branch), fixed: U32, key: U32}

    build : (Nat, U32) -> Branch
    build(0, key) -> Branch({children: [], fixed: key * 5, key})
    build(depth, key) -> Branch({
      children: [build(depth - 1, key * 2), build(depth - 1, key * 2 + 1)],
      fixed: key * 5,
      key
    })

    weigh : Branch -> U32
    weigh(Branch({children, fixed, key})) -> fixed + key + children.map(weigh).sum()

    bump : Branch -> Branch
    bump(Branch({children, fixed, key})) -> Branch({children: children.map(bump), fixed, key: key + 1})
";

// Keep a scalar call in the loop even when the mapper is inlined.
fn list_tree_with_helper() -> String {
    let tree = LIST_TREE.replace("key: key + 1", "key: advance(key, key % 3)");
    format!(
        "{tree}
        advance : (U32, U32) -> U32
        advance(key, 0) -> key + 1
        advance(key, left) -> advance(key, left - 1)
        "
    )
}

#[test]
fn recursive_list_map_reuses_slots() {
    for tree in [
        LIST_TREE.to_owned(),
        list_tree_with_helper(),
        LIST_TREE
            .replace("fixed: U32", "fixed: Nat")
            .replace(
                "fixed: key * 5",
                "fixed: 1208925819614629174706176 + key.to_nat() * 5",
            )
            .replace("fixed + key", "U32.wrap(fixed) + key"),
    ] {
        check_recursive_list_map_reuse(&tree);
    }
}

fn check_recursive_list_map_reuse(tree: &str) {
    let cost = StepCost::of(&format!(
        "{tree}
        rounds : (Branch, Nat) -> Branch
        rounds(tree, 0) -> tree
        rounds(tree, left) -> rounds(bump(tree), left - 1)
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> weigh(rounds(build(3, 1), input.stdin.size())).inspect()
        "
    ));
    assert_eq!(cost.printed(), "3720");
    assert_eq!(cost.calls_to("seq.release"), 0, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

#[test]
fn recursive_list_map_copies_when_the_caller_keeps_the_tree() {
    for tree in [LIST_TREE.to_owned(), list_tree_with_helper()] {
        check_recursive_list_map_copy(&tree);
    }
}

fn check_recursive_list_map_copy(tree: &str) {
    let cost = StepCost::of(&format!(
        "{tree}
        rounds : (Branch, Nat, U32) -> U32
        rounds(tree, 0, sum) -> sum + weigh(tree)
        rounds(tree, left, sum) ->
          rounds(bump(tree), left - 1, sum + weigh(tree))
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> rounds(build(3, 1), input.stdin.size(), 0).inspect()
        "
    ));
    assert_eq!(cost.printed(), "446220");
    assert!(cost.allocations() > 0, "{cost:?}");
}

#[test]
fn recursive_list_map_keeps_a_shared_descendant() {
    let cost = StepCost::of(&format!(
        "{LIST_TREE}
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          child = build(2, U32.wrap(input.stdin.size()))
          left = Branch({{children: [child], fixed: 0, key: 1}})
          right = Branch({{children: [child], fixed: 0, key: 2}})
          updated = bump(left)
          (weigh(updated) + weigh(right)).inspect()
        )
        "
    ));
    assert_eq!(cost.printed(), "50495");
}

#[test]
fn recursive_list_map_can_change_the_child_count() {
    let cost = StepCost::of(&format!(
        "{LIST_TREE}
        prune : Branch -> Branch
        prune(Branch({{children, fixed, key}})) ->
          Branch({{children: children.keep(1).map(prune), fixed, key}})
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          old = build(3, U32.wrap(input.stdin.size()))
          trimmed = prune(old)
          (weigh(trimmed) + weigh(old)).inspect()
        )
        "
    ));
    assert_eq!(cost.printed(), "120210");
}

#[test]
fn recursive_list_map_preserves_a_tree_when_a_node_returns_early() {
    let cost = StepCost::of(&format!(
        "{LIST_TREE}
        cut : Branch -> Branch
        cut(Branch({{children, fixed, key}})) -> (
          (key == 2) is False else return Branch({{children: [], fixed, key: key + 1}})
          Branch({{children: children.map(cut), fixed, key: key + 1}})
        )
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          old = build(3, U32.wrap(input.stdin.size() / 200))
          updated = cut(old)
          (weigh(updated) + weigh(old)).inspect()
        )
        "
    ));
    assert_eq!(cost.printed(), "1167");
}

#[test]
fn recursive_list_map_can_change_a_constructor() {
    let cost = StepCost::of(
        "
        Tree : [Old(List(Tree), U32), New(List(Tree), U32)]

        build : (Nat, U32) -> Tree
        build(0, key) -> Old([], key)
        build(depth, key) -> Old([build(depth - 1, key + 1)], key)

        change : Tree -> Tree
        change(Old(children, key)) -> New(children.map(change), key)
        change(New(children, key)) -> New(children.map(change), key)

        weigh : Tree -> U32
        weigh(Old(children, key)) -> key + children.map(weigh).sum()
        weigh(New(children, key)) -> 2 * key + children.map(weigh).sum()

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          old = build(3, U32.wrap(input.stdin.size()))
          changed = change(old)
          (weigh(changed) + weigh(old)).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "2418");
}

#[test]
fn composed_recursive_maps_reuse_the_child_slots() {
    let cost = StepCost::of(&format!(
        "{LIST_TREE}
        rounds : (Branch, Nat) -> Branch
        rounds(tree, 0) -> tree
        rounds(tree, left) -> rounds(bump(bump(tree)), left - 1)
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> weigh(rounds(build(3, 1), input.stdin.size())).inspect()
        "
    ));
    assert_eq!(cost.printed(), "6720");
    // Only the seven internal nodes have children to visit.
    assert_eq!(cost.calls_to("List.map.forward"), 2 * 7 * STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

#[test]
fn recursive_map_and_fold_reuse_only_private_slots() {
    for (extra, expected, copy) in [("0", "449220", false), ("weigh(tree)", "891720", true)] {
        let cost = StepCost::of(&format!(
            "{LIST_TREE}
            rounds : (Branch, Nat, U32) -> U32
            rounds(tree, 0, sum) -> sum + weigh(tree)
            rounds(tree, left, sum) -> (
              next = bump(tree)
              weight = weigh(next)
              rounds(next, left - 1, sum + weight + {extra})
            )
            app : {{stdin: List(U8), *}} -> Str
            app(input) -> rounds(build(3, 1), input.stdin.size(), 0).inspect()
            "
        ));
        assert_eq!(cost.printed(), expected);
        assert_eq!(cost.allocations() > 0, copy, "{cost:?}");
    }
}

#[test]
fn counted_tree_builders_allocate_once_per_nonempty_list() {
    let cost = StepCost::of(
        "
        Tree : {children: List(Tree), n: Nat}
        build : (Nat, Nat) -> (Nat, Tree)
        build(depth, n) -> (
          width = if depth == 0 then 0 else 10
          (after, children) = List.range(width).map_with_state(n + 1, |i, _| build(depth - 1, i))
          (after, Tree({children, n}))
        )
        score : Tree -> Nat
        score(Tree({children, n})) -> n + children.map(score).sum()
        app : {stdin: List(U8), *} -> Str
        app(input) -> List.range(input.stdin.size()).fold(0, |sum, i| (
          (after, tree) = build(1, i)
          sum + after + score(tree)
        )).inspect()
        ",
    );
    assert_eq!(cost.printed(), "252000");
    assert_eq!(cost.allocations(), STEPS, "{cost:?}");
}

/// Each record is three bytes packed into a word. Updating one field must write
/// only that field's bits and leave the others as they were, whether the list
/// is shared or not.
#[test]
fn update_writes_only_the_changed_packed_field() {
    let package = support::Package::new(
        "packed-update",
        "
        Rec = {a: U8, b: U8, c: U8}

        total : List(Rec) -> Nat
        total(rs) -> rs.fold(0, |sum, r| sum + r.a.to_nat() * 100 + r.b.to_nat() * 10 + r.c.to_nat())

        main!(host) -> (
          read = host.stdin.read_all!()
          n = read.ok_or([]).size()
          k = U8.wrap(n)
          rs = [{a: k, b: 2, c: 3}, {a: 4, b: k, c: 6}]
          changed = rs.update(n % 2, |r| {b: k + 1, *r})
          host.println!(\"${total(changed)} ${total(rs)}\")
          alone = [{a: 7, b: k, c: 9}].update(n / 4, |r| {c: k, *r})
          host.println!(\"${total(alone)}\")
          host.exit!(0)
        )
        ",
    );
    for (input, expected) in [
        (&b"abc"[..], "769 759\n733"),
        (b"abcd", "899 869\n749"),
        (b"abcdefgh", "1379 1309\n789"),
    ] {
        let called = support::run_counting_calls(&package.entry(), input);
        assert_eq!(called.status, 0);
        assert_eq!(called.written.trim(), expected);
    }
}

/// Records with three counted fields. On each round, `tick` adds one to the
/// `count` of one of two tasks and leaves its other fields unchanged.
const TASKS: &str = "
    Task = {name: Str, notes: List(U8), tags: List(Nat), count: U64}

    tick : (List(Task), Nat) -> List(Task)
    tick(tasks, 0) -> tasks
    tick(tasks, left) -> tick(tasks.update(left % 2, |t| {count: t.count + 1, *t}), left - 1)

    weigh : List(Task) -> Nat
    weigh(tasks) -> tasks.fold(0, |sum, t|
      sum + t.count.to_nat() * 100 + t.name.size() + t.notes.size() * 10 + t.tags.size()
    )
";

/// Nothing else holds the list, so the updated element keeps the claims of its
/// other counted fields.
///
/// Reading those fields takes no claim, and overwriting the element gives none
/// up. So no routine is called to give up the element.
#[test]
fn updated_element_keeps_its_fields_claims() {
    let cost = StepCost::of(&format!(
        "{TASKS}
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          tasks = [
            {{name: \"first\", notes: [1, 2], tags: [3], count: 0}},
            {{name: \"second\", notes: [4], tags: [5, 6], count: 0}},
          ]
          weigh(tick(tasks, input.stdin.size())).inspect()
        )
        "
    ));
    assert_eq!(cost.printed(), "20044");
    assert_eq!(cost.calls_to("seq.own"), 0, "{cost:?}");
}

/// Each node is read from its parent's list, changed and set back. On the way
/// down, each node is the only holder of its own list. So no list on the path
/// is copied, however many nodes it has.
#[test]
fn tree_changed_along_a_path_copies_no_list() {
    let cost = StepCost::of(
        "
        Node : {value: Nat, children: List(Node)}.(
          grown : Nat -> Node
          grown(depth) -> Node({value: 0, children: List.range(if depth == 0 then 0 else 3).map(|_| grown(depth - 1))})

          visited : (Node, Nat) -> Node
          visited(Node(node), path) -> node.children.get(path % 3) is (
            Ok(child) then Node({children: node.children.set(path % 3, child.visited(path / 3)), *node})
            Error(_) then Node({value: node.value + 1, *node})
          )

          total : Node -> Nat
          total(Node(node)) -> node.value + node.children.map(.total()).sum()
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          steps = input.stdin.size()
          List.range(steps).fold(Node.grown(3), |tree, step| tree.visited(step)).total().inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "200");
    assert!(cost.calls_to("Node.visited") >= STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

/// As in the test above, but `visited` returns the changed node in a pair with
/// a count. The node is set back only after the pair is taken apart.
#[test]
fn tree_changed_beside_a_count_copies_no_list() {
    let cost = StepCost::of(
        "
        Node : {value: Nat, children: List(Node)}.(
          grown : Nat -> Node
          grown(depth) -> Node({value: 0, children: List.range(if depth == 0 then 0 else 3).map(|_| grown(depth - 1))})

          visited : (Node, Nat) -> (Nat, Node)
          visited(Node(node), path) -> node.children.get(path % 3) is (
            Ok(child) then (
              (depth, child) = child.visited(path / 3)
              (depth + 1, Node({children: node.children.set(path % 3, child), *node}))
            )
            Error(_) then (0, Node({value: node.value + 1, *node}))
          )

          total : Node -> Nat
          total(Node(node)) -> node.value + node.children.map(.total()).sum()
        )

        app : {stdin: List(U8), *} -> Str
        app(input) -> (
          steps = input.stdin.size()
          (depths, tree) = List.range(steps).fold((0, Node.grown(3)), |(depths, tree), step| (
            (depth, tree) = tree.visited(step)
            (depths + depth, tree)
          ))
          (depths + tree.total()).inspect()
        )
        ",
    );
    assert_eq!(cost.printed(), "800");
    assert!(cost.calls_to("Node.visited") >= STEPS, "{cost:?}");
    assert_eq!(cost.allocations(), 0, "{cost:?}");
}

/// `kept` still holds the list, so an update copies it. The copy takes its own
/// claim to each field that the element keeps, so the old list can still be
/// read afterwards.
#[test]
fn updated_element_of_a_shared_list_claims_its_fields_in_the_copy() {
    let cost = StepCost::of(&format!(
        "{TASKS}
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          tasks = [
            {{name: \"first\", notes: [1, 2], tags: [3], count: 0}},
            {{name: \"second\", notes: [4], tags: [5, 6], count: 0}},
          ]
          rounds = input.stdin.size()
          kept = List.range(rounds).fold(tasks, |kept, _| (
            ticked = tick(kept, 1)
            if weigh(ticked) > weigh(kept) then kept else ticked
          ))
          \"${{weigh(tick(kept, rounds))}} ${{weigh(kept)}}\"
        )
        "
    ));
    assert_eq!(cost.printed(), "20044 44");
}

/// Piles of disks in a list, as in the towers program. On each step, `rounds`
/// moves the top disk of one pile onto the other, so each disk is pushed where
/// one was just taken.
///
/// Each `moved` gets a list that a call returned, so the compiler can't know in
/// advance that nothing else holds it.
const PILES: &str = "
    Pile : [Bottom, Disk(Nat, Pile)]

    total : Pile -> Nat
    total(Bottom) -> 0
    total(Disk(size, rest)) -> size + total(rest)

    moved : (List(Pile), Nat, Nat) -> List(Pile)
    moved(piles, from, to) -> (
      (top, piles) = piles.replace(from, Bottom)
      top is Disk(size, rest) else return piles
      (under, piles) = piles.replace(to, Bottom)
      piles.set(from, rest).set(to, Disk(size, under))
    )

    rounds : (List(Pile), Nat) -> List(Pile)
    rounds(piles, 0) -> piles
    rounds(piles, left) -> moved(rounds(piles, left - 1), left % 2, 1 - left % 2)
";

fn piles_cost(sizes: &str) -> StepCost {
    StepCost::of(&format!(
        "{PILES}
        app : {{stdin: List(U8), *}} -> Str
        app(input) -> (
          steps = input.stdin.size()
          # Too large a bound for a word, so each size is any natural.
          n = steps * steps * steps
          piles = rounds({sizes}, steps)
          piles.fold(0, |sum, pile| sum + total(pile)).inspect()
        )
        "
    ))
}

/// Nothing else holds the pile, and a disk was just taken from it. The new disk
/// is written into that slot, in front of the pile.
///
/// The slot held a size that is small enough to hold no claim. So the slot
/// isn't walked to give up what it held.
#[test]
fn small_naturals_are_pushed_where_they_lie() {
    let cost = piles_cost("[Disk(n, Disk(n + 1, Bottom)), Disk(n + 2, Bottom)]");
    assert_eq!(cost.printed(), "24000003");
    assert!(cost.calls_to("seq.reserve") > 0, "{cost:?}");
    assert_eq!(cost.calls_to("seq.stale"), 0, "{cost:?}");
}

/// A size too large for a word has a block of its own. A slot that held such a
/// size is walked to give up its claim, and every size must still be right
/// afterwards.
#[test]
fn large_naturals_are_given_up_where_pushed_over() {
    let large = "Disk(n + 36893488147419103232, Disk(n + 1, Bottom))";
    let cost = piles_cost(&format!("[{large}, Disk(n + 2, Bottom)]"));
    assert_eq!(cost.printed(), "36893488147443103235");
}

/// Mapping a list in place writes each item once, so the compiler knows that
/// the items stay within the range that one step gives. If the list is mapped
/// `n` times, the items can grow past that range.
#[test]
fn a_list_mapped_in_place_keeps_its_items_small() {
    let once = "
        app(input) -> (
          xs = List.range(input.stdin.size() + 3).map(|i| (i * 7919 + 13) % 1009)
          xs.zip(xs.map(|x| x + 2)).map(|(a, b)| a * b % 7).sum().inspect()
        )

        main!(host) -> host.run_stdin!(app)
    ";
    let often = once.replace(
        "xs.map(|x| x + 2)",
        "input.stdin.size().times(xs, |ys| ys.map(|x| x + 2))",
    );
    for (source, small, expected) in [(once, true, "14"), (&often, false, "18")] {
        let package = support::Package::new("mapped", source);
        let result = support::faun(&["emit", "machine"], &package.entry(), &[], b"");
        assert!(result.stdout.contains(".forward.enter("));
        assert_eq!(result.stdout.contains("= (0..1014)"), small);
        assert_eq!(result.stdout.contains("= (natural)"), !small);
        let run = support::run_file(&package.entry(), b"ab");
        assert_eq!(run.written.trim(), expected);
    }
}
