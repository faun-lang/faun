//! Recognizes functions that put copies of one value in front of a sequence.
//!
//! `List.repeat` does this with an empty sequence. The definition is
//! `f(x, 0, s) = s` and `f(x, n + 1, s) = f(x, n, [x, *s])`. If the sequence is
//! empty, lowering allocates a buffer and fills it.

use super::model::{Atom, Body, ConstId, CtorId, Expr, FnId, Local};
use super::program::Program;
use super::walk::{bound, only_builds_values, split_arms, top_match};
use super::{TypeShape, type_shape};

/// The value that a repeating function puts in front of its sequence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Repeated {
    /// The first parameter.
    Parameter,
    /// The same known value in every round.
    Constant(ConstId),
}

/// Returns the value that each function repeats, if it is such a function.
pub(super) fn analyze(program: &Program) -> Vec<Option<Repeated>> {
    (0..program.functions().len())
        .map(|at| repeated(program, FnId::at(at)))
        .collect()
}

fn repeated(program: &Program, id: FnId) -> Option<Repeated> {
    let function = program.function(id);
    let (body, &[element, count, list]) = (function.body()?, program.params(id)) else {
        return None;
    };
    let TypeShape::Natural {
        empty: zero,
        push: succ,
        ..
    } = type_shape(program, count)
    else {
        return None;
    };
    let TypeShape::Sequence {
        push,
        recursive,
        element: held,
        ..
    } = type_shape(program, list)
    else {
        return None;
    };
    if held != element || function.result != list {
        return None;
    }
    let top = top_match(program, body).filter(|top| top.subject == 1)?;
    let [done, step] = split_arms(program, top.arms, zero, succ)?;
    let leaves = done.body.bindings.is_empty()
        && matches!(program.expr(done.body.tail), Expr::Atom(atom) if is_local(atom, 2));
    let repeated = step_repeats(program, id, step.body, push, recursive)?;
    leaves.then_some(repeated)
}

fn is_local(atom: Atom, level: usize) -> bool {
    atom.0 == Local::at(level)
}

/// Returns the value that the step puts in front of the sequence. The step must
/// then call `id` with the same value, a count one lower and the longer
/// sequence.
///
/// The step's match binds the lower count at level 3. Its own bindings come
/// after that.
fn step_repeats(
    program: &Program,
    id: FnId,
    step: Body,
    push: CtorId,
    recursive: usize,
) -> Option<Repeated> {
    let Expr::Call(again, args) = program.expr(step.tail) else {
        return None;
    };
    let &[value, less, pushed] = program.atoms(args) else {
        return None;
    };
    let Expr::Con(ctor, fields) = program.expr(bound(program, step, 4, pushed.0.index())?) else {
        return None;
    };
    let fields = program.atoms(fields);
    let (first, rest) = (fields[1 - recursive], fields[recursive]);
    let repeated = if is_local(first, 0) {
        Repeated::Parameter
    } else {
        let Expr::Static(constant) = program.expr(bound(program, step, 4, first.0.index())?) else {
            return None;
        };
        Repeated::Constant(constant)
    };
    (only_builds_values(program, step)
        && again == id
        && ctor == push
        && is_local(value, 0)
        && is_local(less, 3)
        && is_local(rest, 2))
    .then_some(repeated)
}
