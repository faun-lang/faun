//! Rewrite a function that counts two numbers down together as a subtraction.
//!
//! ```text
//! f(.. a .. b ..) = match a
//!   zero => E1
//!   step(x) => match b
//!     zero => E2
//!     step(y) => f(.. x .. y ..)
//! ```
//!
//! This recursion subtracts one from both numbers until one of them is zero,
//! and changes nothing else. The base cases then see `a - b` and `b - a`, where
//! a difference below zero is zero. So the function can be written without
//! recursion:
//!
//! ```text
//! f(.. a .. b ..) =
//!   a' = a monus b
//!   b' = b monus a
//!   match a'
//!     zero => E1 with a', b' for a, b
//!     step(x) => E2 with a', b' for a, b
//! ```
//!
//! A caller can now inline it. Without this, adding two signed numbers with
//! different signs would loop as many times as the smaller magnitude.
//!
//! The function is recognized by its shape, so names don't matter. The
//! subtraction is a definition that was recognized as natural monus on the same
//! type. If the program has none, one is written here.

use super::copy::{self, Scope};
use super::facts::Recognised;
use super::program::FunctionBody;
use super::walk::{calls, split_arms, top_match};
use super::{Atom, Body, CtorId, Expr, FnId, Local, Operation, Program, TypeId, TypeShape};

pub(crate) fn descend(program: &mut Program) {
    let recognised = program.recognised().clone();
    let count = program.functions().len();
    let mut bodies = Vec::new();
    for at in 0..count {
        let id = FnId::at(at);
        if recognised.is_recognised(id) {
            continue;
        }
        let Some(found) = descent(program, id) else {
            continue;
        };
        let monus = monus(program, &recognised, found.number);
        bodies.push(FunctionBody::new(id, rewritten(program, id, &found, monus)));
    }
    program.replace_bodies(bodies);
}

/// A function of the shape described above.
struct Descent {
    number: TypeId,
    /// The parameters that are counted down. `first` is matched first.
    first: usize,
    second: usize,
    /// The results if the first is zero, and if only the second is.
    first_empty: Body,
    second_empty: Body,
    /// The constructors, in the order of the arms of a match on the type.
    arms: [CtorId; 2],
    step: CtorId,
}

#[expect(
    clippy::too_many_lines,
    reason = "each condition of the descent shape is one early return, read in order"
)]
fn descent(program: &Program, id: FnId) -> Option<Descent> {
    let body = program.function(id).body()?;
    let params = program.params(id);
    let arity = params.len();
    let crate::walk::TopMatch {
        subject: first,
        arms: outer,
    } = top_match(program, body)?;
    let number = params[first];
    let TypeShape::Natural { empty, push, .. } = super::type_shape(program, number) else {
        return None;
    };
    let [first_empty, first_step] = split_arms(program, outer, empty, push)?.map(|arm| arm.body);
    let crate::walk::TopMatch {
        subject: second,
        arms: inner,
    } = top_match(program, first_step)?;
    if second == first || second >= arity || params[second] != number {
        return None;
    }
    let [second_empty, both_step] = split_arms(program, inner, empty, push)?.map(|arm| arm.body);
    // If both are nonzero, the function must call itself with both numbers one
    // less and every other parameter unchanged.
    if !both_step.bindings.is_empty() {
        return None;
    }
    let Expr::Call(again, args) = program.expr(both_step.tail) else {
        return None;
    };
    let args = program.atoms(args);
    let taken_down = |at: usize| match at {
        at if at == first => arity,
        at if at == second => arity + 1,
        at => at,
    };
    if again != id
        || args.len() != arity
        || (0..arity).any(|at| args[at].0.index() != taken_down(at))
    {
        return None;
    }
    // The base cases must not recurse.
    if calls(program, first_empty, id) || calls(program, second_empty, id) {
        return None;
    }
    let arms = program.arms(outer);
    Some(Descent {
        number,
        first,
        second,
        first_empty,
        second_empty,
        arms: [arms[0].ctor, arms[1].ctor],
        step: push,
    })
}

/// Returns a definition recognized as natural monus on `number`, or writes one
/// that will be recognized.
fn monus(program: &mut Program, recognised: &Recognised, number: TypeId) -> FnId {
    let params = [number, number];
    recognised
        .operation_over(program, Operation::Monus, &params, number)
        .unwrap_or_else(|| super::arithmetic::write_monus(program, number))
}

fn rewritten(program: &mut Program, id: FnId, found: &Descent, monus: FnId) -> Body {
    let arity = program.params(id).len();
    let mut scope = Scope::at(arity);
    let param = |at: usize| Atom(Local::at(at));
    let (a, b) = (param(found.first), param(found.second));
    let args = program.terms.store_atoms([a, b].into_iter());
    let less = copy::push(program, &mut scope, Expr::Call(monus, args));
    let args = program.terms.store_atoms([b, a].into_iter());
    let more = copy::push(program, &mut scope, Expr::Call(monus, args));
    let locals: Vec<_> = (0..arity)
        .map(|at| match at {
            at if at == found.first => less,
            at if at == found.second => more,
            at => param(at),
        })
        .collect();
    let arms: Vec<_> = found
        .arms
        .iter()
        .map(|&ctor| {
            let body = if ctor == found.step {
                let mut inner = locals.clone();
                inner.push(Atom(Local::at(scope.level)));
                copy::body(program, found.second_empty, inner, scope.level + 1, None)
            } else {
                copy::body(
                    program,
                    found.first_empty,
                    locals.clone(),
                    scope.level,
                    None,
                )
            };
            super::Arm { ctor, body }
        })
        .collect();
    let arms = program.terms.store_arms(&arms);
    let result = copy::push(program, &mut scope, Expr::Match(less, arms));
    copy::close(program, scope, result)
}
