//! A private range passed unchanged around a loop can drive an inner
//! traversal directly. Keep the length check at the original allocation,
//! even when the outer loop runs zero times. Only replay a cheap counter,
//! never an arbitrary map whose work would be multiplied by the trip count.

use super::{
    Atom, Body, Expr, FnId, Fusion, Local, Producer, Scope, TypeShape, copy, walk, walked,
};
use crate::{Operation, Program};

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

impl Fusion<'_> {
    pub(super) fn replay(
        &mut self,
        body: Body,
        base: usize,
        at: usize,
        producer: Producer,
    ) -> Option<Body> {
        let p = &*self.program;
        let bindings = p.bindings(body.bindings);
        let Expr::Call(range, args) = p.expr(bindings[at]) else {
            return None;
        };
        let &[start, count, _] = p.atoms(args) else {
            return None;
        };
        if !self.counter(range, producer) || self.reads_after(body, base, base + at) != 1 {
            return None;
        }
        let (pos, outer, slot, inputs) = bindings
            .iter()
            .chain([&body.tail])
            .enumerate()
            .skip(at + 1)
            .find_map(|(pos, &e)| {
                let Expr::Call(f, args) = p.expr(e) else {
                    return None;
                };
                let slot = p.atoms(args).iter().position(|&x| x == local(base + at))?;
                Some((pos, f, slot, args))
            })?;
        let worker = self.replayed(range, outer, slot)?;
        let check = self.as_length(self.program.params(range)[1]);
        let mut inputs = self.program.atoms(inputs).to_vec();
        inputs.push(start);
        let mut all = self.program.bindings(body.bindings).to_vec();
        all.push(body.tail);
        let terms = &mut self.program.terms;
        let args = terms.store_atoms(inputs.into_iter());
        all[pos] = terms.push(Expr::Call(worker, args));
        let arg = terms.store_atoms(std::iter::once(count));
        all[at] = terms.push(Expr::Call(check, arg));
        let tail = all.pop()?;
        Some(terms.store_body(&all, tail))
    }

    // A countdown emitting its current value, unchanged or advanced by
    // a literal. Purity alone would also allow expensive mapped rows.
    fn counter(&self, id: FnId, producer: Producer) -> bool {
        let p = &*self.program;
        if !producer.exact
            || producer.list != 1
            || producer.acc != 2
            || !matches!(
                crate::type_shape(p, p.params(id)[1]),
                TypeShape::Natural { .. }
            )
        {
            return false;
        }
        let body = p.function(id).body().expect("a producer");
        let arms = walk::top_match(p, body).expect("a producer match").arms;
        let built = crate::sequence::sequence(p, p.params(id)[2]).expect("an accumulator");
        p.arms(arms).iter().all(|arm| {
            let bindings = p.bindings(arm.body.bindings);
            match p.expr(arm.body.tail) {
                Expr::Atom(_) => bindings
                    .iter()
                    .all(|&e| p.constructor_of(e) == Some(built.empty)),
                Expr::Call(f, args) if f == id => {
                    let Some((&push, prefix)) = bindings.split_last() else {
                        return false;
                    };
                    let base = p.params(id).len() + p.fields(arm.ctor).len();
                    self.pushed_element(push, producer.acc, built) == Some(local(0))
                        && self.advance(prefix, base, p.atoms(args)[0])
                }
                _ => false,
            }
        })
    }

    fn advance(&self, prefix: &[crate::ExprId], base: usize, next: Atom) -> bool {
        let p = &*self.program;
        if prefix.is_empty() {
            return next == local(0);
        }
        let &[step, add] = prefix else { return false };
        let Expr::Call(f, args) = p.expr(add) else {
            return false;
        };
        matches!(p.expr(step), Expr::Static(_))
            && next == local(base + 1)
            && self.recognised.operations.get(f.index()) == Some(&Some(Operation::Add))
            && p.atoms(args) == [local(0), local(base)]
    }

    fn replayed(&mut self, range: FnId, outer: FnId, slot: usize) -> Option<FnId> {
        let key = (range, outer, slot);
        if let Some(&id) = self.replayed.get(&key) {
            return id;
        }
        if !self.takes_part(outer) {
            return None;
        }
        let (body, inner, at) = reader(self.program, outer, slot)?;
        // A walk can pass the same private input through any number of
        // enclosing walks. Stop cycles before declaring any workers.
        self.replayed.insert(key, None);
        let fused = if at == 0 {
            self.fold(inner)?;
            self.fused(range, inner)
        } else {
            self.replayed(range, inner, at)?
        };
        let p = &mut *self.program;
        let mut params = p.params(outer).to_vec();
        params[slot] = p.params(range)[1];
        params.push(p.params(range)[0]);
        let name = format!("{}.indexed", p.name(p.function(outer).name));
        let worker = p.declare(&name, &params, p.function(outer).result);
        self.pure.push(true);
        let body = indexed(
            p,
            body,
            [outer, worker],
            [inner, fused],
            [slot, at],
            params.len(),
        );
        p.replace_body(worker, body);
        self.replayed.insert(key, Some(worker));
        Some(worker)
    }
}

fn indexed(
    p: &mut Program,
    body: Body,
    [outer, worker]: [FnId; 2],
    [inner, fused]: [FnId; 2],
    [slot, at]: [usize; 2],
    arity: usize,
) -> Body {
    let start = local(arity - 1);
    let mut edit = |p: &mut Program, _: &mut Scope, _, expr: Expr| {
        let Expr::Call(id, args) = expr else {
            return expr;
        };
        let mut args = p.atoms(args).to_vec();
        let callee = if id == outer {
            args.push(start);
            worker
        } else if id == inner && args.get(at) == Some(&local(slot)) {
            if at == 0 {
                args.insert(0, start);
            } else {
                args.push(start);
            }
            fused
        } else {
            return expr;
        };
        Expr::Call(callee, p.terms.store_atoms(args.into_iter()))
    };
    copy::body(
        p,
        body,
        (0..arity - 1).map(local).collect(),
        arity,
        Some(&mut edit),
    )
}

fn reader(p: &Program, outer: FnId, slot: usize) -> Option<(Body, FnId, usize)> {
    let body = p.function(outer).body()?;
    let walk::TopMatch { subject, arms } = walk::top_match(p, body)?;
    let input = walked(p, p.params(outer)[subject])?;
    let [_, step] = walk::split_arms(p, arms, input.empty, input.push)?;
    let Expr::Call(f, again) = p.expr(step.body.tail) else {
        return None;
    };
    if f != outer
        || p.atoms(again)[slot] != local(slot)
        || walk::reads(p, walk::within(p, body), slot) != 2
    {
        return None;
    }
    if walk::within(p, body)
        .filter(|&e| matches!(p.expr(e),Expr::Call(g,_) if g==outer))
        .count()
        != 1
    {
        return None;
    }
    let (inner, at) = p.bindings(step.body.bindings).iter().find_map(|&e| {
        let Expr::Call(g, args) = p.expr(e) else {
            return None;
        };
        let at = p.atoms(args).iter().position(|&a| a == local(slot))?;
        (g != outer).then_some((g, at))
    })?;
    Some((body, inner, at))
}
