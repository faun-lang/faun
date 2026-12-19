//! Functions calling each other in tail position run in constant stack.
//! Each program runs past what any target's stack holds as one frame a
//! step, and calls each function from two places at least, so that none is
//! moved into the one calling it and made a loop.

use super::{TARGET, programs, read, status};
use faun_machine::targets::Target as _;

/// More steps than the stack has frames for: x86-64's eight megabytes,
/// wasmtime's half megabyte, the 6502's page.
fn steps(small: u64) -> u64 {
    if TARGET.word() == 16 {
        small
    } else {
        1_000_000
    }
}

/// That `text`'s `main!`, run `steps` deep, exits with `expected`.
fn ends_with(text: &str, steps: u64, expected: u64) {
    let program = read(&text.replace("STEPS", &steps.to_string())).unwrap();
    let program = TARGET.prepare(&program).unwrap();
    assert_eq!(u64::try_from(status(&program)).unwrap(), expected % 97);
}

/// Where each of `count` walks is after a step from `at` with `total`: on
/// to the next walk, or on in the same one.
fn walked(
    count: usize,
    steps: u64,
    start: usize,
    step: impl Fn(usize, u64, u64) -> (bool, u64),
) -> u64 {
    let (mut at, mut total) = (start, 0);
    for n in 0..steps {
        let (on, next) = step(at, n, total);
        total = next;
        if on {
            at = (at + 1) % count;
        }
    }
    total
}

#[test]
fn two_functions_count_down_by_turns() {
    let steps = steps(3_000);
    let counted = |start| {
        walked(2, steps, start, |at, n, total| {
            let n = steps - n;
            let (divisor, added) = [(3, 1), (5, 2)][at];
            if n.is_multiple_of(divisor) {
                (true, total + added)
            } else {
                (false, total)
            }
        })
    };
    ends_with(
        "import std.host {Host}

         down : (Nat, Nat) -> Nat
         down(0, total) -> total
         down(n, total) -> if n % 3 == 0 then across(n - 1, total + 1) else down(n - 1, total)

         across : (Nat, Nat) -> Nat
         across(0, total) -> total
         across(n, total) -> if n % 5 == 0 then down(n - 1, total + 2) else across(n - 1, total)

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len() * STEPS
           host.exit!(U8.wrap((down(n, 0) + across(n, 0)) % 97))
         )",
        steps,
        counted(0) + counted(1),
    );
}

#[test]
fn three_functions_hand_a_list_round() {
    let steps = steps(3_000);
    let walk = |start, total| {
        let (mut at, mut total) = (start, total);
        for x in 0..steps {
            let (on, next) = match at {
                0 if x.is_multiple_of(3) => (true, total + x),
                0 => (false, total + 1),
                1 if x.is_multiple_of(5) => (true, total * 3 % 65521),
                1 => (false, total + 2),
                _ if x.is_multiple_of(7) => (true, total + 5),
                _ => (false, total),
            };
            total = next;
            if on {
                at = (at + 1) % 3;
            }
        }
        total
    };
    ends_with(
        "import std.host {Host}

         first : (List(Nat), Nat) -> Nat
         first([], t) -> t
         first([x, *rest], t) -> if x % 3 == 0 then second(rest, t + x) else first(rest, t + 1)

         second : (List(Nat), Nat) -> Nat
         second([], t) -> t
         second([x, *rest], t) -> if x % 5 == 0 then third(rest, t * 3 % 65521) else second(rest, t + 2)

         third : (List(Nat), Nat) -> Nat
         third([], t) -> t
         third([x, *rest], t) -> if x % 7 == 0 then first(rest, t + 5) else third(rest, t)

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           xs = List.range(args.len() * STEPS)
           host.exit!(U8.wrap((first(xs, 0) + second(xs, 1) + third(xs, 2)) % 97))
         )",
        steps,
        walk(0, 0) + walk(1, 1) + walk(2, 2),
    );
}

/// `odd` writes a number out before handing the rest of the tree on, and
/// gives the text up before the call.
#[test]
fn two_functions_walk_a_tree_releasing_before_each_call() {
    let steps = steps(800);
    let walk = |start, total| {
        walked(2, steps, start, |at, n, total| {
            let value = (n + 1) * 7 % 1000;
            let digits = u64::try_from(value.to_string().len()).unwrap();
            (true, total + if at == 0 { digits } else { value })
        }) + total
    };
    ends_with(
        "import std.host {Host}

         Tree : [Leaf, Node(Tree, Nat, Tree)]

         built : (Nat, Tree) -> Tree
         built(0, tree) -> tree
         built(n, tree) -> built(n - 1, Node(Leaf, n * 7 % 1000, tree))

         odd : (Tree, Nat) -> Nat
         odd(Leaf, t) -> t
         odd(Node(_, v, rest), t) -> (
           digits = \"${v}\"
           even(rest, t + digits.len())
         )

         even : (Tree, Nat) -> Nat
         even(Leaf, t) -> t
         even(Node(_, v, rest), t) -> odd(rest, t + v)

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           tree = built(args.len() * STEPS, Leaf)
           host.exit!(U8.wrap((odd(tree, 0) + even(tree, 1)) % 97))
         )",
        steps,
        walk(0, 0) + walk(1, 1),
    );
}

/// Each function builds a pair and passes it to the other, which only reads
/// it: the pair passes with its claim.
#[test]
fn two_functions_pass_each_other_pairs_they_build() {
    let steps = steps(3_000);
    let walk = |pair: (u64, u64), start| {
        let ((mut a, mut b), mut at) = (pair, start);
        for n in (1..=steps).rev() {
            match at {
                0 if n.is_multiple_of(3) => (a, b, at) = (b, (a + n) % 65521, 1),
                0 => b += 1,
                _ if n.is_multiple_of(5) => (a, at) = (a + b, 0),
                _ => (a, b) = (b % 1000, a),
            }
        }
        if at == 0 { a + b } else { a }
    };
    ends_with(
        "import std.host {Host}

         Pair : [Pair(Nat, Nat)]

         odd : (Nat, Pair) -> Nat
         odd(0, Pair(a, b)) -> a + b
         odd(n, Pair(a, b)) -> if n % 3 == 0 then even(n - 1, Pair(b, (a + n) % 65521)) else odd(n - 1, Pair(a, b + 1))

         even : (Nat, Pair) -> Nat
         even(0, Pair(a, _)) -> a
         even(n, Pair(a, b)) -> if n % 5 == 0 then odd(n - 1, Pair(a + b, b)) else even(n - 1, Pair(b % 1000, a))

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len() * STEPS
           host.exit!(U8.wrap((odd(n, Pair(0, 1)) + even(n, Pair(2, 3))) % 97))
         )",
        steps,
        walk((0, 1), 0) + walk((2, 3), 1),
    );
}

/// Each function builds a list from the one it is given and passes it to
/// the other, which only reads it.
#[test]
fn two_functions_pass_each_other_lists_they_build() {
    let steps = steps(3_000);
    let walk = |start| {
        let (mut xs, mut at): (Vec<u64>, _) = ((0..3).collect(), start);
        for n in (1..=steps).rev() {
            (at, xs) = listed(at, n, &xs);
        }
        if at == 0 {
            u64::try_from(xs.len()).unwrap()
        } else {
            xs[0]
        }
    };
    ends_with(
        "import std.host {Host}

         odd : (Nat, List(Nat)) -> Nat
         odd(0, xs) -> xs.len()
         odd(n, [a, b, *rest]) -> if n % 3 == 0 then even(n - 1, [b, (a + n) % 65521, *rest]) else odd(n - 1, [a, b + 1, *rest])
         odd(n, xs) -> odd(n - 1, [n, n, *xs])

         even : (Nat, List(Nat)) -> Nat
         even(0, [a, *_]) -> a
         even(n, [a, b, *rest]) -> if n % 5 == 0 then odd(n - 1, [a + b, *rest]) else even(n - 1, [b % 1000, a, *rest])
         even(n, xs) -> even(n - 1, [n % 7, *xs])

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           n = args.len() * STEPS
           args = host.args!()
           xs = List.range(args.len() * 3)
           host.exit!(U8.wrap((odd(n, xs) + even(n, xs)) % 97))
         )",
        steps,
        walk(0) + walk(1),
    );
}

/// The walk `at` and the list after a step of `odd` or `even` from `xs`.
fn listed(at: usize, n: u64, xs: &[u64]) -> (usize, Vec<u64>) {
    let rest = xs.get(2..).unwrap_or_default();
    match (at, xs) {
        (0, &[a, b, ..]) if n.is_multiple_of(3) => (1, [&[b, (a + n) % 65521], rest].concat()),
        (0, &[a, b, ..]) => (0, [&[a, b + 1], rest].concat()),
        (0, _) => (0, [&[n, n], xs].concat()),
        (_, &[a, b, ..]) if n.is_multiple_of(5) => (0, [&[a + b], rest].concat()),
        (_, &[a, b, ..]) => (1, [&[b % 1000, a], rest].concat()),
        _ => (1, [&[n % 7], xs].concat()),
    }
}

/// Functions written in machine IR handing each other more words than the
/// registers hold, and returning more than they return. A target that
/// packs the results past its budget into a cell unpacks them after the
/// call and packs them again to return them, so there the call stays a
/// call and the stack overflows: a gap.
#[test]
fn machine_functions_hand_each_other_their_words() {
    for (name, program, expected) in programs::tails::all(steps(3_000)) {
        let program = TARGET.prepare(&program).unwrap();
        let found = status(&program);
        if name == "passes many by turns" && !TARGET.budget().carries(10, 7) {
            assert_ne!(found, 0, "{name}: a gap");
            continue;
        }
        assert_eq!(u64::try_from(found).unwrap(), expected, "{name}");
    }
}

/// A chain of cells given up whole after it is read: where claims are
/// counted in place, giving up a cell gives up its last field by a tail
/// call, so the chain holds no frame a cell. A target counting claims by
/// calls gives a cell's fields up in less code, recursively, so there the
/// chain is only as long as its stack allows.
#[test]
fn a_chain_given_up_whole_holds_no_frame_a_cell() {
    let steps = steps(60);
    ends_with(
        "import std.host {Host}

         Tree : [Leaf, Node(Tree, Nat, Tree)]

         built : (Nat, Tree) -> Tree
         built(0, tree) -> tree
         built(n, tree) -> built(n - 1, Node(Leaf, n, tree))

         top : Tree -> Nat
         top(Leaf) -> 0
         top(Node(_, v, _)) -> v

         main! : Host => []
         main!(host) -> (
           args = host.args!()
           tree = built(args.len() * STEPS, Leaf)
           host.exit!(U8.wrap(top(tree) * 3 + top(tree)))
         )",
        steps,
        // The cell built last, for 1, is on top.
        4,
    );
}
