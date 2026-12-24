use crate::constructor;
use crate::fixture::Library;
use crate::tests::nat;
use crate::{Atom, Builder, Expr, FnId, Program, TypeId, Value, validate};

use super::{calls_to, expressions, run};

/// Where a walk calls itself.
#[derive(Clone, Copy)]
enum Calls {
    /// Once for each child, before it returns.
    Twice,
    /// Once for the left child, before it returns.
    Once,
    /// Once for one child or the other, by whether the left is a leaf.
    Either,
    /// As its last step.
    Last,
    /// Once for the left child, and for the right one as its last step.
    ThenLast,
    /// Once for each child, passing one to a loop as well, which ends by
    /// joining this many values.
    BesideLoop(usize),
}

/// What a walk takes.
#[derive(Clone, Copy)]
enum Taken {
    /// A binary tree.
    Tree,
    /// A number, each child of which is the one before it.
    Number,
}

/// What a walk returns.
#[derive(Clone, Copy)]
enum Returned {
    /// Whether it met an odd number of leaves.
    Parity,
    /// A tree as large, of another type.
    Copy,
    /// A tree as large.
    Tree,
}

struct Tree {
    program: Program,
    ty: TypeId,
    walk: FnId,
}

/// A type that is nothing, or two of itself.
fn branching(p: &mut Program, name: &str) -> TypeId {
    let ty = p.declare_type(name);
    p.define_type(
        ty,
        &[constructor("None", &[]), constructor("Two", &[ty, ty])],
    );
    ty
}

/// The two values below one that a walk calls itself on, if there are any: of
/// a number, the one before it and the one before that.
fn children(b: &mut Builder, before: FnId, fields: &[Atom]) -> Option<[Atom; 2]> {
    match *fields {
        [less] => Some([less, b.call(before, &[less])]),
        [left, right] => Some([left, right]),
        _ => None,
    }
}

/// The type a walk of `taken` returns, and how it joins two of them.
fn joined(p: &mut Program, returned: Returned, taken: TypeId) -> (TypeId, FnId) {
    let is_parity = matches!(returned, Returned::Parity);
    let ty = match returned {
        Returned::Parity => {
            let parity = p.declare_type("Parity");
            p.define_type(parity, &[constructor("Odd", &[]), constructor("Even", &[])]);
            parity
        }
        Returned::Copy => branching(p, "Copy"),
        Returned::Tree => taken,
    };
    let [one, other] = [0, 1].map(|at| p.ctor_at(ty, at));
    let join = p.declare("join", &[ty, ty], ty);
    p.define(join, |b, args| {
        if !is_parity {
            return b.con(other, args);
        }
        b.match_(args[0], ty, |b, left, _| {
            b.match_(args[1], ty, |b, right, _| {
                b.con(if left == right { other } else { one }, &[])
            })
        })
    });
    (ty, join)
}

/// A loop down the first child of each value, which ends by joining a leaf
/// `calls` times.
fn down(p: &mut Program, taken: TypeId, join: FnId, calls: Calls) -> FnId {
    let returned = p.function(join).result;
    let one = p.ctor_at(returned, 0);
    let down = p.declare("down", &[taken], returned);
    p.define(down, |b, args| {
        b.match_(args[0], taken, |b, _, fields| {
            if let Some(&left) = fields.first() {
                return b.call(down, &[left]);
            }
            let mut built = b.con(one, &[]);
            if let Calls::BesideLoop(values) = calls {
                for _ in 0..values {
                    built = b.call(join, &[built, built]);
                }
            }
            built
        })
    });
    down
}

/// The definitions a walk calls, and the type it takes.
struct Called {
    ty: TypeId,
    walk: FnId,
    down: FnId,
    join: FnId,
}

/// What a walk returns of a value with two values below it.
fn round(b: &mut Builder, called: &Called, calls: Calls, [left, right]: [Atom; 2]) -> Atom {
    let &Called {
        ty,
        walk,
        down,
        join,
    } = called;
    match calls {
        Calls::Twice => {
            let left = b.call(walk, &[left]);
            let right = b.call(walk, &[right]);
            b.call(join, &[left, right])
        }
        Calls::Once => {
            let left = b.call(walk, &[left]);
            b.call(join, &[left, left])
        }
        Calls::Either => b.match_(left, ty, |b, _, fields| {
            let child = if fields.is_empty() { right } else { left };
            let child = b.call(walk, &[child]);
            b.call(join, &[child, child])
        }),
        Calls::Last => b.call(walk, &[left]),
        Calls::ThenLast => {
            b.call(walk, &[left]);
            b.call(walk, &[right])
        }
        Calls::BesideLoop(_) => {
            let left = b.call(walk, &[left]);
            let first = b.call(down, &[right]);
            let right = b.call(walk, &[right]);
            let right = b.call(join, &[first, right]);
            b.call(join, &[left, right])
        }
    }
}

/// The walk of a leaf returns the first constructor of its type, and that of
/// any other value joins what the walks below return, by way of `calls`.
fn walk(taken: Taken, calls: Calls, returned: Returned) -> Tree {
    let library = Library::new();
    let mut p = library.program;
    let ty = match taken {
        Taken::Tree => branching(&mut p, "Tree"),
        Taken::Number => library.nat,
    };
    let one = p.intern_number(library.nat, 1).unwrap();
    let before = p.declare("before", &[library.nat], library.nat);
    p.define(before, |b, args| {
        let one = b.known(one);
        b.call(library.sub, &[args[0], one])
    });
    let (returned, join) = joined(&mut p, returned, ty);
    let down = down(&mut p, ty, join, calls);
    let one = p.ctor_at(returned, 0);
    let walk = p.declare("walk", &[ty], returned);
    let called = Called {
        ty,
        walk,
        down,
        join,
    };
    p.define(walk, |b, args| {
        b.match_(args[0], ty, |b, _, fields| {
            match children(b, before, fields) {
                Some(below) => round(b, &called, calls, below),
                None => b.con(one, &[]),
            }
        })
    });
    p.set_entry(walk);
    Tree {
        program: p,
        ty,
        walk,
    }
}

/// A walk of a tree.
fn tree(calls: Calls, returned: Returned) -> Tree {
    walk(Taken::Tree, calls, returned)
}

/// What the walk returns of a full tree four deep, or of 4.
fn walked(program: &Program, tree: &Tree) -> Value {
    let [leaf, node] = [0, 1].map(|at| tree.program.ctor_at(tree.ty, at));
    let is_tree = tree.program.fields(node).len() == 2;
    let mut value = Value(leaf, vec![]);
    for _ in 0..4 {
        value = Value(node, vec![value.clone(), value]);
    }
    if !is_tree {
        value = nat(&tree.program, tree.ty, 4);
    }
    run(program, tree.walk, vec![value], &mut Vec::new())
}

fn matches(program: &Program, id: FnId) -> usize {
    expressions(program, id)
        .iter()
        .filter(|expr| matches!(expr, Expr::Match(..)))
        .count()
}

fn with_leaves(tree: &Tree) -> Program {
    let mut program = tree.program.clone();
    crate::leaves::unfold(&mut program);
    validate(&program).unwrap();
    program
}

#[test]
fn a_branching_recursion_of_numbers_is_written_into_itself() {
    let tree = walk(Taken::Number, Calls::Twice, Returned::Parity);
    let program = with_leaves(&tree);
    assert_eq!(walked(&program, &tree), walked(&tree.program, &tree));
    // Each level has twice the calls of the one before, and each call left
    // is an arm of a match on what it is passed.
    let calls = calls_to(&program, tree.walk, tree.walk);
    assert!(calls >= 4 && calls.is_power_of_two(), "{calls} calls");
    assert_eq!(matches(&program, tree.walk), 2 * calls - 1);
}

#[test]
fn a_recursion_entering_a_large_loop_only_returns_its_leaves() {
    for (built, large) in [(0, false), (12, true)] {
        let tree = walk(Taken::Number, Calls::BesideLoop(built), Returned::Parity);
        let program = with_leaves(&tree);
        assert_eq!(walked(&program, &tree), walked(&tree.program, &tree));
        let calls = calls_to(&program, tree.walk, tree.walk);
        assert_eq!(calls == 2, large, "{calls} calls");
        assert_eq!(matches(&program, tree.walk), 2 * calls - 1);
    }
}

#[test]
fn a_recursion_on_trees_only_returns_its_leaves() {
    for returned in [Returned::Parity, Returned::Copy] {
        let tree = tree(Calls::Twice, returned);
        let program = with_leaves(&tree);
        assert_eq!(walked(&program, &tree), walked(&tree.program, &tree));
        assert_eq!(calls_to(&program, tree.walk, tree.walk), 2);
        assert_eq!(matches(&program, tree.walk), 3);
    }
}

#[test]
fn a_loop_that_calls_itself_once_a_round_is_written_there_once() {
    let tree = tree(Calls::ThenLast, Returned::Parity);
    let program = with_leaves(&tree);
    assert_eq!(walked(&program, &tree), walked(&tree.program, &tree));
    // The copy calls for its left child and its right one, and the loop
    // goes on to its own right one.
    assert_eq!(calls_to(&program, tree.walk, tree.walk), 3);
    assert_eq!(matches(&program, tree.walk), 3);
}

#[test]
fn a_recursion_down_one_path_keeps_its_call() {
    for (calls, written) in [(Calls::Once, 1), (Calls::Either, 2), (Calls::Last, 1)] {
        let tree = tree(calls, Returned::Parity);
        assert_eq!(calls_to(&tree.program, tree.walk, tree.walk), written);
        assert_eq!(with_leaves(&tree), tree.program);
    }
}

#[test]
fn a_walk_returning_the_type_it_takes_apart_keeps_its_calls() {
    let tree = tree(Calls::Twice, Returned::Tree);
    assert_eq!(with_leaves(&tree), tree.program);
}
