//! An additive forest fold over an append-only private list needs no tree.
//! A node is a singleton summary: one element and the fold contributions
//! of its constructor, starting at zero. A list has the same representation.
//! Append adds corresponding fields, length reads the first, and a fold
//! adds its own seeds to the rest. Only the total, exhaustive arms already
//! checked by forest fusion can move into a producer, including on a path
//! that later fails. The producer still runs in its original order.

use super::super::projection;
use super::{
    Arm, Atom, CtorId, Expr, FnId, Local, Program, Rewrite, TypeId, containers, copy, in_order,
    walk,
};
use crate::{ConstId, SequenceOperation, TypeShape, type_shape};

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

pub(in super::super) fn apply(
    p: &mut Program,
    reader: FnId,
    result: CtorId,
    add: FnId,
    empty: CtorId,
    push: CtorId,
) -> bool {
    let list = p.params(reader)[0];
    let tree = p.fields(push)[0];
    let carriers = carriers(p, tree, list);

    let nat = p.function(add).result;
    if !matches!(type_shape(p, nat), TypeShape::Natural { .. })
        || !p.fields(result).iter().all(|&ty| ty == nat)
        || !in_order(p, &carriers)
    {
        return false;
    }
    let Some(plan) = Plan::find(p, reader, list, &carriers, empty) else {
        return false;
    };
    let Some(arms) = item_arms(p, reader, push, &carriers) else {
        return false;
    };
    if plan
        .calls
        .iter()
        .any(|&(id, op)| op == SequenceOperation::Length && p.function(id).result != nat)
    {
        return false;
    }
    let n = p.params(reader).len();
    let summary = p.declare_type("Summary");
    p.define_type(summary, &[crate::constructor("Summary", &vec![nat; n])]);
    let mut rewrite = Rewrite::new(p, reader, &carriers, 2, summary);
    let state = State {
        summary: p.ctor_at(summary, 0),
        result,
        add,
        zero: p.intern_natural(nat, &0u8.into()).unwrap(),
        one: p.intern_natural(nat, &1u8.into()).unwrap(),
    };
    state.define(p, &mut rewrite, empty, arms, plan.calls);
    rewrite.install(p, plan.live);
    true
}

// Both roots change together. Put the self-recursive list first so
// the remaining carriers can be checked in dependency order.
fn carriers(p: &Program, tree: TypeId, list: TypeId) -> Vec<TypeId> {
    let mut types = containers(p, tree);
    types.retain(|&ty| ty != list);
    types.insert(0, list);
    types
}

// The list and the current head cannot be observed separately. A
// child list may be used only by the recursive fold, never inspected
// by the local contribution (for example by matching its first item).
fn item_arms(p: &Program, reader: FnId, push: CtorId, types: &[TypeId]) -> Option<Vec<Arm>> {
    let top = walk::top_match(p, p.function(reader).body()?)?;
    let cons = p.arms(top.arms).iter().find(|a| a.ctor == push)?;
    let Expr::Match(_, arms) = p.expr(cons.body.tail) else {
        return None;
    };
    let n = p.params(reader).len();
    for arm in p.arms(arms) {
        let reads = |level| walk::reads(p, walk::within(p, arm.body), level);
        if reads(0) != 0 || reads(n) != 0 || reads(n + 1) != 1 {
            return None;
        }
        for (i, &ty) in p.fields(arm.ctor).iter().enumerate() {
            if !types.contains(&ty) {
                continue;
            }
            let at = n + 2 + i;
            let descends = walk::within(p, arm.body).any(|e| {
                matches!(p.expr(e), Expr::Call(f, args) if f == reader && p.atoms(args)[0] == local(at))
            });
            if ty != types[0] || reads(at) != 1 || !descends {
                return None;
            }
        }
    }
    Some(p.arms(arms).to_vec())
}

struct Plan {
    live: Vec<FnId>,
    calls: Vec<(FnId, SequenceOperation)>,
}

impl Plan {
    fn find(
        p: &mut Program,
        reader: FnId,
        list: TypeId,
        types: &[TypeId],
        empty: CtorId,
    ) -> Option<Self> {
        let mut live = Vec::new();
        let mut calls = vec![];
        let mut seen = vec![false; p.functions().len()];
        let mut todo = vec![p.entry()];
        let known = p.recognised().clone();
        let mut used = false;
        while let Some(id) = todo.pop() {
            if std::mem::replace(&mut seen[id.index()], true) {
                continue;
            }
            if id == reader {
                used = true;
                continue;
            }
            if p.params(id).first() == Some(&list)
                && let Some(op @ (SequenceOperation::Length | SequenceOperation::Append)) =
                    known.sequences[id.index()]
            {
                calls.push((id, op));
                continue;
            }
            let f = p.function(id);
            if (id == p.entry() || f.body().is_none())
                && (types.contains(&f.result) || p.params(id).iter().any(|t| types.contains(t)))
            {
                return None;
            }
            let Some(body) = f.body() else { continue };
            live.push(id);
            for e in walk::within(p, body) {
                match p.expr(e) {
                    Expr::Call(c, _) => todo.push(c),
                    term if !allowed(p, term, types, empty) => return None,
                    _ => {}
                }
            }
        }
        used.then_some(Self { live, calls })
    }
}

// The only allowed observations of a tree or list are the calls
// handled by Plan. A static carrier can be retyped only if its active
// variant contains no field whose representation changes.
fn allowed(p: &Program, term: Expr, types: &[TypeId], empty: CtorId) -> bool {
    match term {
        Expr::Match(_, arms) => p
            .arms(arms)
            .iter()
            .all(|a| !types[..2].contains(&p.ctor(a.ctor).owner)),
        Expr::Con(c, _) => p.ctor(c).owner != types[0] || c == empty,
        Expr::Static(v) if types.contains(&p.constant(v).owner()) => {
            let k = p.constant(v);
            k.constructor() == empty
                || (!types[..2].contains(&k.owner())
                    && p.fields(k.constructor()).iter().all(|t| !types.contains(t)))
        }
        _ => true,
    }
}

struct State {
    summary: CtorId,
    result: CtorId,
    add: FnId,
    zero: ConstId,
    one: ConstId,
}

impl State {
    fn define(
        &self,
        p: &mut Program,
        r: &mut Rewrite,
        empty: CtorId,
        arms: Vec<Arm>,
        calls: Vec<(FnId, SequenceOperation)>,
    ) {
        let ty = p.ctor(self.summary).owner;
        let n = p.fields(self.summary).len();
        let nil = p.declare("summary.empty", &[], ty);
        let mut s = copy::Scope::at(0);
        let zero = copy::push(p, &mut s, Expr::Static(self.zero));
        let args = p.terms.store_atoms(std::iter::repeat_n(zero, n));
        let out = copy::push(p, &mut s, Expr::Con(self.summary, args));
        let body = copy::close(p, s, out);
        p.replace_body(nil, body);
        r.steps.insert(empty, nil);
        let read = self.combine(p, r.reader, None);
        r.workers.insert(r.reader, read);
        for (f, op) in calls {
            let worker = self.combine(p, f, Some(op));
            r.workers.insert(f, worker);
        }
        for a in arms {
            self.step(p, r, a, read);
        }
    }

    fn combine(&self, p: &mut Program, old: FnId, op: Option<SequenceOperation>) -> FnId {
        let ty = p.ctor(self.summary).owner;
        let n = p.fields(self.summary).len();
        let append = op == Some(SequenceOperation::Append);
        let mut params = p.params(old).to_vec();
        params[0] = ty;
        if append {
            params[1] = ty;
        }
        let output = if append { ty } else { p.function(old).result };
        let name = match op {
            Some(SequenceOperation::Length) => "summary.length",
            Some(_) => "summary.append",
            None => "summary.read",
        };
        let id = p.declare(name, &params, output);
        let mut s = copy::Scope::at(params.len());
        let out = if op == Some(SequenceOperation::Length) {
            let len = projection(p, s.level, local(0), self.summary, 0);
            copy::push(p, &mut s, len)
        } else {
            self.totals(p, &mut s, append, n)
        };
        let body = copy::close(p, s, out);
        p.replace_body(id, body);
        id
    }

    fn totals(&self, p: &mut Program, s: &mut copy::Scope, append: bool, n: usize) -> Atom {
        let start = usize::from(!append);
        let mut values = vec![];
        for i in start..n {
            let field = projection(p, s.level, local(0), self.summary, i);
            let left = copy::push(p, s, field);
            let right = if append {
                let field = projection(p, s.level, local(1), self.summary, i);
                copy::push(p, s, field)
            } else {
                local(i)
            };
            let args = p.terms.store_atoms([left, right].into_iter());
            values.push(copy::push(p, s, Expr::Call(self.add, args)));
        }
        let args = p.terms.store_atoms(values.into_iter());
        copy::push(
            p,
            s,
            Expr::Con(if append { self.summary } else { self.result }, args),
        )
    }

    fn step(&self, p: &mut Program, r: &mut Rewrite, a: Arm, read: FnId) {
        let params = p
            .fields(a.ctor)
            .iter()
            .map(|&t| r.ty(t))
            .collect::<Vec<_>>();
        let name = format!("summary.{}", p.name(p.ctor(a.ctor).name));
        let id = p.declare(&name, &params, p.ctor(self.summary).owner);
        let mut s = copy::Scope::at(params.len());
        let zero = copy::push(p, &mut s, Expr::Static(self.zero));
        let one = copy::push(p, &mut s, Expr::Static(self.one));
        let mut locals = vec![zero; p.params(r.reader).len() + 2];
        locals.extend((0..params.len()).map(local));
        let out = copy::into(
            p,
            a.body,
            locals,
            &mut s,
            Some(&mut |p, _, e, term| {
                if let Expr::Call(f, args) = term
                    && f == r.reader
                {
                    if e != a.body.tail {
                        return Expr::Call(read, args);
                    }
                    let mut values = p.atoms(args).to_vec();
                    values[0] = one;
                    return Expr::Con(self.summary, p.terms.store_atoms(values.into_iter()));
                }
                term
            }),
        );
        let body = copy::close(p, s, out);
        p.replace_body(id, body);
        r.steps.insert(a.ctor, id);
    }
}
