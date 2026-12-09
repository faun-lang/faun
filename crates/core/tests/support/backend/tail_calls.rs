//! Functions calling each other in tail position run in constant stack.
//! Each program runs past what any target's stack holds as one frame a
//! step, and calls each function from two places at least, so that none is
//! moved into the one calling it and made a loop.

use super::faun_core::targets::Target as _;
use super::{TARGET, programs, read, status};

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
           n = host.argument_count * STEPS
           host.exit!(U8.of_nat((down(n, 0) + across(n, 0)) % 97))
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
           xs = List.range(host.argument_count * STEPS)
           host.exit!(U8.of_nat((first(xs, 0) + second(xs, 1) + third(xs, 2)) % 97))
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
           tree = built(host.argument_count * STEPS, Leaf)
           host.exit!(U8.of_nat((odd(tree, 0) + even(tree, 1)) % 97))
         )",
        steps,
        walk(0, 0) + walk(1, 1),
    );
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
