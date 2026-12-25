//! Tests of where reference counts are placed, read from `faun emit claims`.
//!
//! A value without a count has no `claim` or `release`, a parameter that is
//! only read is borrowed, and a value is released after its last use.
//!
//! Each test is a small program, the function to read, and the instructions
//! that it must or must not contain.

use crate::support::emitted::{Emitted, Function, Pattern, Stage};
use faun_machine::ir::Relation;

fn counts(function: &Function<'_>) -> usize {
    function.count(Pattern::Claim) + function.count(Pattern::Release)
}

const TREE: &str = "
    Tree : [Leaf, Node(Tree, U32, Tree)]

    build : (Nat, U32) -> Tree
    build(0, _) -> Leaf
    build(depth, key) -> Node(build(depth - 1, key * 2), key, build(depth - 1, key * 2 + 1))

    total : Tree -> U32
    total(Leaf) -> 0
    total(Node(left, key, right)) -> total(left) + key + total(right)
";

#[test]
fn records_of_numbers_are_not_counted() {
    let emitted = Emitted::of(
        Stage::Claims,
        "
        Body = {x: U32, y: U32, vx: U32, vy: U32}

        center : (Body, Body) -> Body
        center(a, b) -> {x: (a.x + b.x) / 2, y: (a.y + b.y) / 2, vx: a.vx, vy: b.vy}

        merged : (Nat, Body) -> Body
        merged(0, body) -> body
        merged(depth, body) -> center(merged(depth - 1, {x: body.y, *body}), merged(depth - 1, {y: body.x + 1, *body}))

        main!(host) -> (
          n = U32.wrap(host.args!().size())
          body = merged(host.args!().size() + 3, {x: n, y: n * 3, vx: n + 1, vy: n + 2})
          host.exit!(U8.wrap(body.x + body.y + body.vx + body.vy))
        )
        ",
    );
    let merged = emitted.function("merged");
    assert_eq!(counts(&merged), 0, "{merged:?}");
    assert_eq!(merged.count(Pattern::Cell), 0, "{merged:?}");
}

#[test]
fn nat_fitting_a_word_is_not_counted() {
    let emitted = Emitted::of(
        Stage::Claims,
        "
        mixed : (Nat, Nat) -> Nat
        mixed(0, seed) -> seed % 251
        mixed(depth, seed) -> (mixed(depth - 1, seed * 7 % 1009) + mixed(depth - 1, (seed + 3) % 1009)) % 1009

        main!(host) -> (
          args = host.args!()
          host.exit!(U8.wrap(mixed(args.size() + 3, 5)))
        )
        ",
    );
    let mixed = emitted.function("mixed");
    assert!(!mixed.has_natural(), "{mixed:?}");
    assert_eq!(counts(&mixed), 0, "{mixed:?}");
}

/// `matches` calls itself only if `at` is inside the list, because `length` is
/// zero anywhere else. So `at` has a bound.
const MATCHES: &str = "
    matching : (List(U8), Nat, Nat) -> Nat
    matching(xs, at, count)
      if at + count < xs.size() & xs.get(count) == xs.get(at + count) then matching(xs, at, count + 1)
      else count

    matches : (List(U8), Nat, Nat) -> Nat
    matches(xs, at, total) -> (
      length = if at + 8 < xs.size() then matching(xs, at, 0) else 0
      if length == 0 return total
      matches(xs, at + length, (total + at) % 251)
    )

    main!(host) -> (
      xs = List.range(300 + host.args!().size()).map(|i| U8.wrap(i / 70))
      host.exit!(U8.wrap(matches(xs, 1, 0)))
    )
";

#[test]
fn nat_added_to_only_below_a_bound_is_not_counted() {
    let releases = |source: &str| {
        let emitted = Emitted::of(Stage::Claims, source);
        emitted.function("start main!").count(Pattern::Release)
    };
    // If `length` is one past the end, `at` can keep growing.
    let unbounded = MATCHES.replace("matching(xs, at, 0) else 0", "matching(xs, at, 0) else 1");
    assert!(releases(MATCHES) < releases(&unbounded));
}

/// A `Nat` with no bound may be too large for a word, so it has a count.
#[test]
fn unbounded_nat_is_counted() {
    let emitted = Emitted::of(
        Stage::Claims,
        "
        grown : (Nat, Nat) -> Nat
        grown(0, seed) -> seed
        grown(depth, seed) -> grown(depth - 1, seed * seed) + grown(depth - 1, seed + 3)

        main!(host) -> (
          args = host.args!()
          host.exit!(U8.wrap(grown(args.size() + 3, 5)))
        )
        ",
    );
    let grown = emitted.function("grown");
    assert!(grown.has_natural(), "{grown:?}");
    assert!(grown.count(Pattern::Release) > 0, "{grown:?}");
}

#[test]
fn read_only_cell_parameter_is_borrowed() {
    let emitted = Emitted::of(
        Stage::Claims,
        &format!(
            "{TREE}
            repeated : (Tree, Nat) -> U32
            repeated(_, 0) -> 1
            repeated(tree, depth) -> repeated(tree, depth - 1) * 3 + total(tree) + repeated(tree, depth - 1)

            main!(host) -> (
              args = host.args!()
              host.exit!(U8.wrap(repeated(build(args.size() + 3, 1), 3)))
            )
            "
        ),
    );
    for name in ["total", "repeated"] {
        let function = emitted.function(name);
        assert_eq!(counts(&function), 0, "{function:?}");
    }
}

#[test]
fn read_only_list_parameter_is_borrowed() {
    let emitted = Emitted::of(
        Stage::Claims,
        "
        between : (List(U32), Nat, Nat) -> U32
        between(values, from, to) ->
          if from + 1 >= to then values.get(from).ok_or(0)
          else between(values, from, (from + to) / 2) + between(values, (from + to) / 2, to)

        repeated : (List(U32), Nat) -> U32
        repeated(_, 0) -> 1
        repeated(values, depth) -> repeated(values, depth - 1) * 3 + between(values, 0, values.size()) + repeated(values, depth - 1)

        main!(host) -> (
          args = host.args!()
          values = List.range(args.size() + 9).map(|at| U32.wrap(at * at))
          host.exit!(U8.wrap(repeated(values, 3)))
        )
        ",
    );
    for name in ["between", "repeated"] {
        let function = emitted.function(name);
        assert_eq!(counts(&function), 0, "{function:?}");
    }
}

/// The function borrows `rows`, and `rows` outlives the read. So the row that
/// is read needs no count of its own.
#[test]
fn row_read_from_borrowed_list_is_borrowed() {
    let emitted = Emitted::of(
        Stage::Claims,
        "
        sum : (List(List(U8)), Nat, Nat) -> U8
        sum(rows, from, to) ->
          if from + 1 >= to then rows.get(from / 8).ok_or([]).get(from % 8).ok_or(0)
          else sum(rows, from, (from + to) / 2) + sum(rows, (from + to) / 2, to)

        main!(host) -> (
          args = host.args!()
          rows = List.range(8).map(|y| List.range(8).map(|x| U8.wrap(x * y + args.size())))
          host.exit!(sum(rows, 0, 64))
        )
        ",
    );
    let sum = emitted.function("sum");
    assert_eq!(counts(&sum), 0, "{sum:?}");
}

/// `main!` reads the root itself, so that `build` and `deepest` can't fuse.
/// `deepest` borrows each cell and reads the key from it.
#[test]
fn nat_read_from_borrowed_cell_is_borrowed() {
    let emitted = Emitted::of(
        Stage::Claims,
        "
        Tree : [Leaf, Node(Tree, Nat, Tree)]

        build : (Nat, Nat) -> Tree
        build(0, _) -> Leaf
        build(depth, key) -> Node(build(depth - 1, key * key), key, build(depth - 1, key * key + 1))

        deepest : Tree -> Nat
        deepest(Leaf) -> 0
        deepest(Node(left, key, right)) -> deepest(left).max(key).max(deepest(right))

        main!(host) -> (
          args = host.args!()
          tree = build(args.size() + 3, 3)
          root = tree is (
            Leaf then 0
            Node(_, key, _) then key
          )
          host.exit!(U8.wrap(root + deepest(tree)))
        )
        ",
    );
    let deepest = emitted.function("deepest");
    // The key is claimed only in the arm that returns it as the maximum so far.
    assert_eq!(deepest.count(Pattern::Claim), 1, "{deepest:?}");
    assert!(
        deepest.has_before(Pattern::Compare(Relation::Less), Pattern::Claim),
        "{deepest:?}"
    );
}

/// `found` becomes a loop that carries the subtree it has reached. The caller
/// holds the whole tree, which keeps every subtree alive. So the loop borrows
/// them and counts nothing.
///
/// `below` returns the subtree where it stops, so it takes a claim to that
/// subtree only.
#[test]
fn walk_down_borrowed_tree_is_borrowed() {
    let emitted = Emitted::of(
        Stage::Claims,
        &format!(
            "{TREE}
            found : (Tree, U32) -> Bool
            found(Leaf, _) -> False
            found(Node(left, key, right), wanted) -> wanted.compare(key) is (
              Lt then found(left, wanted)
              Gt then found(right, wanted)
              Eq then True
            )

            below : (Tree, U32) -> Tree
            below(Leaf, _) -> Leaf
            below(Node(left, key, right), wanted) -> wanted.compare(key) is (
              Lt then below(left, wanted)
              Gt then below(right, wanted)
              Eq then Node(left, key, right)
            )

            main!(host) -> (
              args = host.args!()
              tree = build(args.size() + 3, 1)
              host.exit!(if found(tree, 5) & found(tree, 6) & total(below(tree, 3)) > total(below(tree, 6)) then 1 else 0)
            )
            "
        ),
    );
    let found = emitted.function("found");
    assert_eq!(counts(&found), 0, "{found:?}");
    let below = emitted.function("below");
    assert!(below.count(Pattern::Claim) > 0, "{below:?}");
}

#[test]
fn value_is_released_after_its_last_use() {
    let emitted = Emitted::of(
        Stage::Claims,
        &format!(
            "{TREE}
            spun : U32 -> U32
            spun(seed) -> if seed < 2 then seed else spun(seed / 2) + spun(seed / 3)

            measured : Nat -> U32
            measured(0) -> 1
            measured(depth) -> (
              tree = build(depth, 1)
              # Keep the tree observable before its final read.
              offset = if tree is Leaf then 0 else 1
              sum = total(tree) + offset
              spun(sum) + measured(depth - 1) * measured(depth - 1)
            )

            main!(host) -> (
              args = host.args!()
              host.exit!(U8.wrap(measured(args.size() + 3)))
            )
            "
        ),
    );
    let measured = emitted.function("measured");
    assert_eq!(measured.count(Pattern::Release), 1, "{measured:?}");
    assert!(
        measured.has_before(Pattern::Release, Pattern::CallPrefix("spun")),
        "{measured:?}"
    );
}

/// Returns a program that takes the top of each pile in turn and sets the next
/// pile. `replace` leaves `filler` in the place of the top.
///
/// `kept` is what the next pile becomes. It is `top` if the top moves there,
/// and another pile if the top is dropped.
fn replaced_piles(filler: &str, kept: &str) -> String {
    format!(
        "
    Pile : [Bottom, Disk(Nat, Pile)]

    moved : (List(Pile), Nat, Nat) -> List(Pile)
    moved(piles, 0, _) -> piles
    moved(piles, n, at) -> (
      (top, piles) = piles.replace(at % 3, {filler})
      moved(piles.set((at + 1) % 3, {kept}), n - 1, at + 1)
    )

    size : Pile -> Nat
    size(Bottom) -> 0
    size(Disk(_, rest)) -> 1 + size(rest)

    main!(host) -> (
      read = host.stdin.read_all!()
      n = read.ok_or([]).size()
      piles = moved([Disk(1, Bottom), Bottom, Bottom], n, 0)
      host.println!(piles.map(size).sum().inspect())
      host.exit!(0)
    )
    "
    )
}

/// Returns how many times a run of `moves` moves calls the release routine.
fn releases(source: &str, moves: usize) -> u64 {
    let package = crate::support::Package::new("replaced", source);
    let called = crate::support::run_counting_calls(&package.entry(), &vec![b'.'; moves]);
    assert_eq!(called.status, 0, "{called:?}");
    called.calls_to("nat.release")
}

/// `replace` leaves `Bottom` in the list, which is a constant laid out before
/// the program runs. Giving up a constant leaves its count unchanged and needs
/// no call.
#[test]
fn constant_released_inline() {
    let source = replaced_piles("Bottom", "top");
    assert_eq!(releases(&source, 20), releases(&source, 10));
}

#[test]
fn last_claim_released_by_call() {
    let source = replaced_piles("Disk(at, Bottom)", "Disk(at, Bottom)");
    assert!(releases(&source, 20) >= releases(&source, 10) + 10);
}

/// Returns a program that goes round a list of tasks. Each step reads one task
/// and writes the next, whose queue is either the task's own or `fresh`.
///
/// The queue is read out of the list, so the compiler knows nothing about it in
/// advance. Its count decides how a claim to it is taken and given up.
fn stepped_tasks(fresh: &str) -> String {
    format!(
        "
    Task = {{count: Nat, queue: List(Nat)}}

    stepped : (List(Task), Nat, Nat) -> List(Task)
    stepped(tasks, 0, _) -> tasks
    stepped(tasks, n, at) -> (
      tasks.get(at % 3) is Ok(task) else return tasks
      queue = if at % 2 == 0 then task.queue else {fresh}
      stepped(tasks.set((at + 1) % 3, {{count: task.count + 1, queue}}), n - 1, at + 1)
    )

    main!(host) -> (
      read = host.stdin.read_all!()
      n = read.ok_or([]).size()
      tasks = stepped([{{count: 0, queue: []}}, {{count: 1, queue: []}}, {{count: 2, queue: []}}], n, 0)
      host.println!(tasks.map(|task| task.count + task.queue.size()).sum().inspect())
      host.exit!(0)
    )
    "
    )
}

/// Returns how many times a run of `steps` steps calls the routines that take
/// or give up a claim.
fn counted_by_call(source: &str, steps: usize) -> u64 {
    let package = crate::support::Package::new("stepped", source);
    let called = crate::support::run_counting_calls(&package.entry(), &vec![b'.'; steps]);
    assert_eq!(called.status, 0, "{called:?}");
    called.calls_to("nat.retain") + called.calls_to("nat.release")
}

/// An empty list is laid out before the program runs. If one is read from a
/// record, taking and giving up a claim to it needs no call, however often that
/// happens.
#[test]
fn constant_read_from_record_counted_inline() {
    let source = stepped_tasks("[]");
    assert_eq!(counted_by_call(&source, 20), counted_by_call(&source, 10));
}

/// A list that is built while the program runs has to be freed, so the routine
/// is called when the record that holds it is given up.
#[test]
fn built_list_read_from_record_released_by_call() {
    let source = stepped_tasks("[at, n]");
    assert!(counted_by_call(&source, 20) >= counted_by_call(&source, 10) + 5);
}
