//! Saves the results of a call that repeats with a short period.
//!
//! If a pure function only uses its argument modulo a small constant, and a
//! loop adds a constant to the argument in each step, the results repeat. The
//! loop computes them for the first period and then takes them in turn from its
//! parameters.

use crate::pure::Pure;
use crate::recognised::{Meaning, Recognised};
use crate::{
    Atom, Body, Expr, ExprId, FnId, Local, Operation, Program, TypeId, copy, flow, parameter,
    scoped::{self, Origin},
    walk,
};

pub(crate) fn lift(p: &mut Program) {
    let known = p.recognised();
    if !known
        .iter()
        .any(|(_, meaning)| meaning == Meaning::Arithmetic(Operation::Mod))
    {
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
    let graph = p.graph();
    let pure = Pure::of(p);
    let recursive = graph.recursive();
    for (id, body, plan) in plans {
        if pure.contains(plan.callee) && costly(p, plan.callee, &known, &recursive) {
            plan.window
                .apply(p, id, body, p.function(plan.callee).result);
        }
    }
}

// A call is only worth saving if it runs a loop of its own. The result must be
// a scalar, or a sum of scalars such as a `Result`. Saving a list or tree would
// keep it in memory.
fn costly(p: &Program, id: FnId, known: &Recognised, recursive: &[bool]) -> bool {
    let f = p.function(id);
    crate::tree::scalar_result(p, f.result) && f.body().is_some_and(|body| {
        walk::within(p, body).any(|e| {
            matches!(p.expr(e), Expr::Call(f, _) if recursive.get(f.index()) == Some(&true) && !known.is_recognised(f))
        })
    })
}

struct Plan {
    window: Window,
    callee: FnId,
}

fn binding(scope: &[Origin], atom: Atom) -> Option<ExprId> {
    match scope[atom.0.index()] {
        Origin::Binding(e) => Some(e),
        _ => None,
    }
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
        plan.window.is_unique(p, body).then_some(plan)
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
                && known.operation(step) == Some(Operation::Add)
                && let &[x, k] = p.atoms(operands)
                && x == counter
                && binding(scope, k)
                    .and_then(|n| scoped::literal(p, n))
                    .is_some()
                && let Some(period) = period(p, f, known)
            {
                return Some(Self {
                    window: Window { call, back, period },
                    callee: f,
                });
            }
        }
        None
    }
}

// Invariant calls use the same worker with a period of one.
pub(super) struct Window {
    pub call: ExprId,
    pub back: ExprId,
    pub period: usize,
}

impl Window {
    pub(super) fn is_unique(&self, p: &Program, body: Body) -> bool {
        walk::within(p, body).filter(|&e| e == self.call).count() == 1
    }

    // Declares one copy of the loop for each result to save. Each copy adds a
    // parameter, and the last one passes the saved results round.
    pub(super) fn apply(&self, p: &mut Program, id: FnId, body: Body, result: TypeId) {
        let n = p.params(id).len();
        let mut current = id;
        for count in 1..=self.period {
            let name = if self.period == 1 {
                "invariant".to_owned()
            } else {
                format!("periodic{count}")
            };
            let next = p.declare_variant(id, &name, |params| {
                for i in 0..count {
                    params.push(parameter(format!("saved{i}"), result));
                }
            });
            let entry = self.copy(p, body, next, count - 1, n);
            p.replace_body(current, entry);
            current = next;
        }
        let remaining = self.copy(p, body, current, self.period, n);
        p.replace_body(current, remaining);
    }

    fn copy(&self, p: &mut Program, body: Body, next: FnId, saved: usize, n: usize) -> Body {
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
        // Copy once more to remove the alias of the saved result, so that later
        // passes see the parameter itself.
        if full {
            let count = n + saved;
            return copy::body(p, out, (0..count).map(local).collect(), count, None);
        }
        out
    }
}

// Returns the modulus if the function only uses its parameter modulo one
// constant from 2 to 4, possibly after adding literals. This must be done
// before the body branches. A loop that adds a constant to the argument then
// repeats after at most that many steps.
fn period(p: &Program, id: FnId, known: &Recognised) -> Option<usize> {
    let body = p.function(id).body()?;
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
            let constant = scoped::literal(p, walk::bound(p, body, 1, k.0.index())?)?;
            match known.operation(f)? {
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
