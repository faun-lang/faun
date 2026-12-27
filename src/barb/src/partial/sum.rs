//! A countdown that adds a fixed natural each round needs one product.
//! Only the count, the accumulator and arguments that change are open.
//! Evaluate every binding before the addition, including unused ones, so
//! we never erase a side effect or change how often it happens.

use super::{Level, closed};
use crate::{
    Atom, Body, FnId, Operation, Program, Scope, pure::Pure, recognised::Recognised, walk,
};

pub(crate) fn sum(
    p: &mut Program,
    known: &Recognised,
    pure: &Pure,
    id: FnId,
    body: Body,
) -> Option<Body> {
    let (count, [done, step]) = walk::countdown(p, id, body)?;
    let ty = p.params(id)[count];
    let state = p.expr(done.tail).atom()?;
    let base = p.params(id).len();
    let (again, args) = p.expr(step.tail).call()?;
    let args = p.atoms(args);
    if !done.bindings.is_empty()
        || state == Atom::at(count)
        || p.function(id).result != ty
        || again != id
        || args[count] != Atom::at(base)
        || args[state.0.index()] != Atom::at(base + step.bindings.len())
    {
        return None;
    }
    let (add, by, prefix) = increment(p, known, pure, step, args, state)?;
    let mul = known.operation_over(p, Operation::Mul, &[ty, ty], ty)?;
    let local = by.0.index() >= base;
    let mut out = Scope::at(base + usize::from(local));
    if local {
        for &expr in prefix {
            out.bind(expr);
        }
    }
    let product = out.call(p, mul, [Atom::at(count), by]);
    let result = out.call(p, add, [state, product]);
    let result = out.close(p, result);
    if !local {
        return Some(result);
    }

    // A locally computed increment must still be skipped for zero rounds.
    let (on, arms) = p.expr(body.tail).matched()?;
    let mut arms = p.arms(arms).to_vec();
    arms.iter_mut().find(|arm| arm.body == step)?.body = result;
    let mut outer = Scope::at(base);
    let answer = outer.match_(p, on, &arms);
    Some(outer.close(p, answer))
}

fn increment<'a>(
    p: &'a Program,
    known: &Recognised,
    pure: &Pure,
    step: Body,
    args: &[Atom],
    state: Atom,
) -> Option<(FnId, Atom, &'a [crate::ExprId])> {
    let base = args.len();
    let (&last, prefix) = p.bindings(step.bindings).split_last()?;
    let (add, operands) = p.expr(last).call()?;
    let by = match p.operands(operands)? {
        [x, y] | [y, x] if x == state && known.operation(add) == Some(Operation::Add) => y,
        _ => return None,
    };
    let mut levels = Level::parameters(base + 1, |i| i < base && args[i] == Atom::at(i));
    for &id in prefix {
        let value = closed(p, pure, id, &mut levels);
        if matches!(value, Level::Open) {
            return None;
        }
        levels.push(value);
    }
    if matches!(levels[by.0.index()], Level::Open) {
        return None;
    }
    Some((add, by, prefix))
}
