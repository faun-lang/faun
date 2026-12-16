//! A pure call whose argument is only read modulo a small constant
//! repeats when the loop advances the argument by a constant step.
//! Fill the window on the original path, then rotate its results.

use crate::facts::Recognised;
use crate::{
    Atom, Body, ConstantView, Expr, ExprId, FnId, Local, Operation, Program, calls, copy, flow,
    parameter,
    scoped::{self, Origin},
    walk,
};

pub(crate) fn lift(p: &mut Program) {
    let known = p.recognised().clone();
    if !known.operations.contains(&Some(Operation::Mod)) {
        return;
    }
    let mut plans = Vec::new();
    for id in p.function_ids() {
        if !known.is_recognised(id)
            && let Some(body) = p.function(id).body()
            && let Some(plan) = Plan::find(p, id, body, &known)
        {
            plans.push((id, body, plan));
        }
    }
    if plans.is_empty() {
        return;
    }
    let pure = calls::pure(p, &known);
    let recursive = calls::recursive(p);
    for (id, body, plan) in plans {
        if pure[plan.callee.index()] && costly(p, plan.callee, &known, &recursive) {
            plan.apply(p, id, body);
        }
    }
}

// Copy a small caller only to save a traversal. Retain scalar results
// (including a result that may fail), never a collection or a tree.
fn costly(p: &Program, id: FnId, known: &Recognised, recursive: &[bool]) -> bool {
    let f = p.function(id);
    crate::tree::scalar_result(p, f.result) && f.body().is_some_and(|body| {
        walk::within(p, body).any(|e| {
            matches!(p.expr(e), Expr::Call(f, _) if recursive.get(f.index()) == Some(&true) && !known.is_recognised(f))
        })
    })
}

struct Plan {
    call: ExprId,
    back: ExprId,
    callee: FnId,
    period: usize,
}

fn binding(scope: &[Origin], atom: Atom) -> Option<ExprId> {
    match scope[atom.0.index()] {
        Origin::Binding(e) => Some(e),
        _ => None,
    }
}

fn number(p: &Program, id: ExprId) -> Option<u64> {
    let Expr::Static(k) = p.expr(id) else {
        return None;
    };
    let ConstantView::Natural(n) = p.constant(k).view() else {
        return None;
    };
    n.try_u64().ok()
}

impl Plan {
    fn find(p: &Program, id: FnId, body: Body, known: &Recognised) -> Option<Self> {
        let calls = flow::calls_of(p, body, id);
        let &[back] = calls.as_slice() else {
            return None;
        };
        if !flow::tails(p, body).contains(&back) || walk::within(p, body).count() > 40 {
            return None;
        }
        let mut plan = None;
        scoped::visit(p, body, &mut scoped::parameters(p, id), &mut |e, scope| {
            if e == back {
                plan = Self::at(p, back, scope, known);
            }
        });
        let plan = plan?;
        (walk::within(p, body).filter(|x| *x == plan.call).count() == 1).then_some(plan)
    }

    fn at(p: &Program, back: ExprId, scope: &[Origin], known: &Recognised) -> Option<Self> {
        let Expr::Call(_, args) = p.expr(back) else {
            return None;
        };
        for &origin in scope {
            let Origin::Binding(call) = origin else {
                continue;
            };
            let Expr::Call(f, inputs) = p.expr(call) else {
                continue;
            };
            let &[counter] = p.atoms(inputs) else {
                continue;
            };
            let Some(&next) = p.atoms(args).get(counter.0.index()) else {
                continue;
            };
            if let Some(add) = binding(scope, next)
                && let Expr::Call(step, operands) = p.expr(add)
                && known.operations[step.index()] == Some(Operation::Add)
                && let &[x, k] = p.atoms(operands)
                && x == counter
                && binding(scope, k).and_then(|n| number(p, n)).is_some()
                && let Some(period) = period(p, f, known)
            {
                return Some(Self {
                    call,
                    back,
                    period,
                    callee: f,
                });
            }
        }
        None
    }

    // The first k steps have k saved arguments. Once all are present,
    // the oldest replaces the call and moves to the back of the window.
    fn apply(&self, p: &mut Program, id: FnId, body: Body) {
        let result = p.function(self.callee).result;
        let mut current = id;
        for saved in 0..=self.period {
            let full = saved == self.period;
            let next = if full {
                current
            } else {
                p.declare_variant(id, &format!("periodic{}", saved + 1), |params| {
                    for i in 0..=saved {
                        params.push(parameter(format!("saved{i}"), result));
                    }
                })
            };
            let window = Window {
                call: self.call,
                back: self.back,
                period: self.period,
            };
            let out = window.copy(p, body, next, saved, p.params(id).len());
            p.replace_body(current, out);
            current = next;
        }
    }
}

pub(super) struct Window {
    pub call: ExprId,
    pub back: ExprId,
    pub period: usize,
}

impl Window {
    pub(super) fn copy(
        &self,
        p: &mut Program,
        body: Body,
        next: FnId,
        saved: usize,
        n: usize,
    ) -> Body {
        let full = saved == self.period;

        let local = |i| Atom(Local::at(i));
        let mut value = None;
        let mut edit = |p: &mut Program, scope: &mut copy::Scope, e, expr| {
            if e == self.call {
                value = Some(local(scope.level));
                if full {
                    return Expr::Atom(local(n));
                }
            }
            if e == self.back
                && let Expr::Call(_, args) = expr
            {
                let mut args = p.atoms(args).to_vec();
                args.extend((n + usize::from(full)..n + saved).map(local));
                args.push(if full {
                    local(n)
                } else {
                    value.expect("call dominates back edge")
                });
                return Expr::Call(next, p.terms.store_atoms(args.into_iter()));
            }
            expr
        };
        let out = copy::body(
            p,
            body,
            (0..n).map(local).collect(),
            n + saved,
            Some(&mut edit),
        );
        // Inline the saved alias so later passes see the parameter directly.
        if full {
            let count = n + saved;
            return copy::body(p, out, (0..count).map(local).collect(), count, None);
        }
        out
    }
}

// Follow the unary input through additions by literals. Every use of
// an unreduced value must pass through the same nonzero modulus before
// the body branches. A constant stride returns to that residue after
// at most the modulus many steps, whatever the starting input.
fn period(p: &Program, id: FnId, known: &Recognised) -> Option<usize> {
    let body = p.function(id).body()?;
    let ops = &known.operations;
    let mut modulus = None;
    let mut open = vec![true];
    for &e in p.bindings(body.bindings) {
        let mut depends = false;
        if walk::operands(p, e).any(|x| open[x.0.index()]) {
            let Expr::Call(f, args) = p.expr(e) else {
                return None;
            };
            let &[x, k] = p.atoms(args) else { return None };
            if !open[x.0.index()] {
                return None;
            }
            let constant = number(p, walk::bound(p, body, 1, k.0.index())?)?;
            match ops[f.index()]? {
                Operation::Mod if (2..=4).contains(&constant) => {
                    if modulus.is_some_and(|n| n != constant) {
                        return None;
                    }
                    modulus = Some(constant);
                }
                Operation::Add => depends = true,
                _ => return None,
            }
        }
        if matches!(p.expr(e), Expr::Match(..)) {
            return None;
        }
        open.push(depends);
    }
    let reads_open = walk::nested(p, [body.tail])
        .any(|e| walk::operands(p, e).any(|x| open.get(x.0.index()) == Some(&true)));
    if reads_open {
        return None;
    }
    usize::try_from(modulus?).ok()
}
