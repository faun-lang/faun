//! A counted walk adding a fixed natural to its state can multiply once.
//! Run after invariant lifting, which can supply the fixed addend.

use crate::{Atom, Body, Expr, FnId, Operation, Program, arithmetic, facts::Recognised, walk};

pub(super) fn reduce(p: &mut Program) {
    let known = p.recognised().clone();
    for id in p.function_ids() {
        if !known.is_recognised(id)
            && let Some(sum) = repeated(p, &known, id)
        {
            p.define(id, |b, a| {
                let product = b.call(sum.mul, &[a[sum.count], a[sum.by]]);
                b.call(sum.add, &[a[sum.state], product])
            });
        }
    }
}

struct Sum {
    count: usize,
    state: usize,
    by: usize,
    add: FnId,
    mul: FnId,
}

fn repeated(p: &Program, known: &Recognised, id: FnId) -> Option<Sum> {
    let input = walk::top_match(p, p.function(id).body()?)?;
    let count = input.subject;
    let ty = p.params(id)[count];
    let (zero, succ) = arithmetic::natural(p, ty)?;
    let [done, step] = walk::split_arms(p, input.arms, zero, succ)?;
    let Expr::Atom(Atom(state)) = p.expr(done.body.tail) else {
        return None;
    };
    let state = state.index();
    if !done.body.bindings.is_empty() || state == count || p.function(id).result != ty {
        return None;
    }
    let (add, by) = advance(p, id, step.body, count, state)?;
    if known.operations[add.index()] != Some(Operation::Add)
        || by == count
        || by == state
        || by >= p.params(id).len()
    {
        return None;
    }
    let mul = known.operation_over(p, Operation::Mul, &[ty, ty], ty)?;
    Some(Sum {
        count,
        state,
        by,
        add,
        mul,
    })
}

// The predecessor and the sum are the only new locals. Check every
// argument on the back edge, including the one supplying the addend.
fn advance(p: &Program, id: FnId, body: Body, count: usize, state: usize) -> Option<(FnId, usize)> {
    let &[one] = p.bindings(body.bindings) else {
        return None;
    };
    let Expr::Call(add, operands) = p.expr(one) else {
        return None;
    };
    let Expr::Call(again, args) = p.expr(body.tail) else {
        return None;
    };
    if again != id {
        return None;
    }
    let base = p.params(id).len();
    for (at, arg) in p.atoms(args).iter().enumerate() {
        let expected = if at == count {
            base
        } else if at == state {
            base + 1
        } else {
            at
        };
        if arg.0.index() != expected {
            return None;
        }
    }
    let &[Atom(x), Atom(y)] = p.atoms(operands) else {
        return None;
    };
    if x.index() == state {
        Some((add, y.index()))
    } else if y.index() == state {
        Some((add, x.index()))
    } else {
        None
    }
}
