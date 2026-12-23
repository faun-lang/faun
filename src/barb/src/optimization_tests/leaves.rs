use crate::constructor;
use crate::{Expr, FnId, Program, TypeId, Value, validate};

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
}

/// What a walk returns.
#[derive(Clone, Copy)]
enum Returned {
    /// How many leaves it met.
    Count,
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

/// A walk over a binary tree by way of `calls`: `walk(None)` is one
/// leaf, and `walk(Two(l, r))` holds what the walks below return.
fn tree(calls: Calls, returned: Returned) -> Tree {
    let mut p = Program::default();
    let ty = branching(&mut p, "Tree");
    let returned = match returned {
        Returned::Count => branching(&mut p, "Count"),
        Returned::Tree => ty,
    };
    let [one, both] = [0, 1].map(|at| p.ctor_at(returned, at));
    let walk = p.declare("walk", &[ty], returned);
    p.define(walk, |b, args| {
        b.match_(args[0], ty, |b, _, fields| match (fields, calls) {
            (&[left, right], Calls::Twice) => {
                let left = b.call(walk, &[left]);
                let right = b.call(walk, &[right]);
                b.con(both, &[left, right])
            }
            (&[left, _], Calls::Once) => {
                let left = b.call(walk, &[left]);
                b.con(both, &[left, left])
            }
            (&[left, right], Calls::Either) => b.match_(left, ty, |b, _, fields| {
                let child = if fields.is_empty() { right } else { left };
                let child = b.call(walk, &[child]);
                b.con(both, &[child, child])
            }),
            (&[left, _], Calls::Last) => b.call(walk, &[left]),
            _ => b.con(one, &[]),
        })
    });
    p.set_entry(walk);
    Tree {
        program: p,
        ty,
        walk,
    }
}

/// What the walk returns of a full tree four deep.
fn walked(program: &Program, tree: &Tree) -> Value {
    let [leaf, node] = [0, 1].map(|at| tree.program.ctor_at(tree.ty, at));
    let mut value = Value(leaf, vec![]);
    for _ in 0..4 {
        value = Value(node, vec![value.clone(), value]);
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
    crate::leaves::leaves(&mut program);
    validate(&program).unwrap();
    program
}

#[test]
fn a_branching_recursion_returns_its_leaves_where_it_is_called() {
    let tree = tree(Calls::Twice, Returned::Count);
    let program = with_leaves(&tree);
    assert_eq!(walked(&program, &tree), walked(&tree.program, &tree));
    // Each of the two calls is now an arm of a match on what it is passed.
    assert_eq!(matches(&tree.program, tree.walk), 1);
    assert_eq!(matches(&program, tree.walk), 3);
    assert_eq!(calls_to(&program, tree.walk, tree.walk), 2);
}

#[test]
fn a_recursion_down_one_path_keeps_its_call() {
    for (calls, written) in [(Calls::Once, 1), (Calls::Either, 2), (Calls::Last, 1)] {
        let tree = tree(calls, Returned::Count);
        assert_eq!(calls_to(&tree.program, tree.walk, tree.walk), written);
        assert_eq!(with_leaves(&tree), tree.program);
    }
}

#[test]
fn a_walk_returning_the_type_it_takes_apart_keeps_its_calls() {
    let tree = tree(Calls::Twice, Returned::Tree);
    assert_eq!(with_leaves(&tree), tree.program);
}
