//! Turns a loop that adds the same natural in every round into one
//! multiplication.
//!
//! Other passes expose this form. Lifting moves the computation of the natural
//! out of the loop. Dropping unread parameters removes the index of a fold over
//! a range, if the fold never uses it.

use crate::{
    Atom, Body, Expr, ExprId, FnId, Local, Operation, Program, arithmetic, facts::Recognised, walk,
};

pub(super) fn reduce(p: &mut Program) {
    let known = p.recognised().clone();
    for id in p.function_ids() {
        if !known.is_recognised(id)
            && let Some(sum) = repeated(p, &known, id)
        {
            sum.replace(p, id);
        }
    }
}

struct Sum {
    count: usize,
    state: usize,
    by: usize,
    add: FnId,
    mul: FnId,
    step: Body,
}

impl Sum {
    fn replace(self, p: &mut Program, id: FnId) {
        if self.by < p.params(id).len() {
            p.define(id, |b, a| {
                let product = b.call(self.mul, &[a[self.count], a[self.by]]);
                b.call(self.add, &[a[self.state], product])
            });
            return;
        }
        // The addend is computed in the step, so the product must stay in the
        // arm for a count above zero. The product replaces the sum, and the
        // tail adds the starting state.
        let body = p.function(id).body().unwrap();
        let sum = *p.bindings(self.step.bindings).last().unwrap();
        let product = p.params(id).len() + self.step.bindings.len();
        let result = p.terms.rewrite(body, &mut |terms, expr| {
            let (f, args) = if expr == sum {
                (self.mul, [self.count, self.by])
            } else if expr == self.step.tail {
                (self.add, [self.state, product])
            } else {
                return None;
            };
            Some(Expr::Call(
                f,
                terms.store_atoms(args.into_iter().map(|i| Atom(Local::at(i)))),
            ))
        });
        p.replace_body(id, result);
    }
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
    let (one, prefix) = p.bindings(step.body.bindings).split_last()?;
    let changing = [count, state, p.params(id).len()];
    if !fixed(p, known, prefix, changing) {
        return None;
    }
    let (add, by) = advance(p, id, step.body, *one, count, state)?;
    if known.operations[add.index()] != Some(Operation::Add) || changing.contains(&by) {
        return None;
    }
    let mul = known.operation_over(p, Operation::Mul, &[ty, ty], ty)?;
    Some(Sum {
        count,
        state,
        by,
        add,
        mul,
        step: step.body,
    })
}

// Returns whether the bindings compute the same values in every round. None may
// read the count, its predecessor or the state. A binding may read an earlier
// one, which has passed the same test.
fn fixed(p: &Program, known: &Recognised, prefix: &[ExprId], changing: [usize; 3]) -> bool {
    prefix.iter().all(|&expr| match p.expr(expr) {
        Expr::Static(_) => true,
        Expr::Call(f, args) if known.operations[f.index()].is_some() => p
            .atoms(args)
            .iter()
            .all(|a| !changing.contains(&a.0.index())),
        _ => false,
    })
}

fn advance(
    p: &Program,
    id: FnId,
    body: Body,
    one: ExprId,
    count: usize,
    state: usize,
) -> Option<(FnId, usize)> {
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
            base + body.bindings.len()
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
