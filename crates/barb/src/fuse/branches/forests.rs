//! Traverse a list of recursive values once for several independent folds.
//! A worker carries one state per fold. On a child list it starts fresh
//! states and gives each original step its own child result.

use super::{
    Atom, Binding, Body, Expr, FnId, HashMap, InlineLimits, Local, Program, Read, Recognised, Use,
    copy, countdown, inline, normalize, projection, read, visit, walk,
};
use crate::{Arm, ConstId, CtorId, ExprId, Range, SequenceOperation, TypeShape, type_shape};

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

#[derive(Clone, Copy)]
struct Fold {
    empty: CtorId,
    push: CtorId,
    item: ExprId,
    arms: Range,
    combine: FnId,
    child: FnId,
}

fn fold(p: &Program, known: &Recognised, id: FnId) -> Option<Fold> {
    let params = p.params(id);
    let n = params.len();
    if n < 2 || known.is_recognised(id) || params[n - 1] != p.function(id).result {
        return None;
    }
    let TypeShape::Sequence {
        empty,
        push,
        recursive: 1,
        ..
    } = type_shape(p, params[0])
    else {
        return None;
    };
    let input = walk::top_match(p, p.function(id).body()?)?;
    let [done, step] = walk::split_arms(p, input.arms, empty, push)?;
    if input.subject != 0
        || !done.body.bindings.is_empty()
        || !matches!(p.expr(done.body.tail), Expr::Atom(a) if a == local(n - 1))
    {
        return None;
    }
    let (item, arms, combine) = step_of(p, known, id, step)?;
    let mut child = None;
    for arm in p.arms(arms) {
        check(p, known, id, *arm, &mut child)?;
    }
    Some(Fold {
        empty,
        push,
        item,
        arms,
        combine,
        child: child?,
    })
}

// The empty list returns the seed. A step matches the head, combines
// its answer with the state and recurs on the tail.
fn step_of(p: &Program, known: &Recognised, id: FnId, step: Arm) -> Option<(ExprId, Range, FnId)> {
    let n = p.params(id).len();
    let [item, sum] = p.bindings(step.body.bindings) else {
        return None;
    };
    let Expr::Match(head, arms) = p.expr(*item) else {
        return None;
    };
    let Expr::Call(combine, operands) = p.expr(*sum) else {
        return None;
    };
    let Expr::Call(next, args) = p.expr(step.body.tail) else {
        return None;
    };
    let args = p.atoms(args);
    if !exhaustive(p, arms)
        || head != local(n)
        || next != id
        || args[0] != local(n + 1)
        || args[n - 1] != local(n + 3)
        || !(1..n - 1).all(|i| args[i] == local(i))
        || known.operations[combine.index()].is_none()
        || p.atoms(operands) != [local(n - 1), local(n + 2)]
    {
        return None;
    }
    Some((*item, arms, combine))
}

// Only operations known to finish may run ahead of another fold.
// Recursive calls must descend directly through a constructor field,
// forwarding the invariant arguments and starting from a constant.
fn check(
    p: &Program,
    known: &Recognised,
    id: FnId,
    arm: Arm,
    child: &mut Option<FnId>,
) -> Option<()> {
    let n = p.params(id).len();
    let base = n + 2 + p.fields(arm.ctor).len();
    let mut descends = false;
    for e in walk::within(p, arm.body) {
        match p.expr(e) {
            Expr::Match(_, arms) if !exhaustive(p, arms) => return None,
            Expr::Call(f, args)
                if known.operations[f.index()].is_none()
                    && known.sequences[f.index()] != Some(SequenceOperation::Length) =>
            {
                let args = p.atoms(args);
                if p.params(f) != p.params(id)
                    || !(n + 2..base).contains(&args[0].0.index())
                    || !(1..n - 1).all(|i| args[i] == local(i))
                    || !p.bindings(arm.body.bindings).contains(&e) && arm.body.tail != e
                    || descends
                    || child.replace(f).is_some_and(|prev| prev != f)
                {
                    return None;
                }
                descends = true;
            }
            _ => {}
        }
    }
    Some(())
}

fn exhaustive(p: &Program, arms: Range) -> bool {
    p.arms(arms)
        .first()
        .is_some_and(|arm| p.ctors(p.ctor(arm.ctor).owner).len() == arms.len())
}

pub(super) fn fuse(p: &mut Program) {
    let known = p.recognised().clone();
    let folds: Vec<_> = p.function_ids().map(|id| fold(p, &known, id)).collect();
    if folds.iter().all(Option::is_none) {
        return;
    }
    let contains = |body| {
        walk::within(p, body)
            .any(|e| matches!(p.expr(e), Expr::Call(f, _) if folds[f.index()].is_some()))
    };
    let calls: Vec<_> = p
        .function_ids()
        .map(|id| p.function(id).body().is_some_and(contains))
        .collect();
    let limits = InlineLimits::for_program(p);
    let mut changed = Vec::new();
    let mut workers = HashMap::default();
    for id in p.function_ids() {
        if known.is_recognised(id) {
            continue;
        }
        let Some(body) = p.function(id).body() else {
            continue;
        };
        if expand(p, id, body, &calls) {
            let edits = plan(p, id, &folds, &mut workers, &mut changed, limits);
            if edits.is_empty() {
                p.replace_body(id, body);
            } else {
                replace(p, id, &edits);
                changed.push(id);
            }
        }
    }
    normalize::resimplify(p, &changed);
}

fn expand(p: &mut Program, id: FnId, body: Body, calls: &[bool]) -> bool {
    let mut budget = InlineLimits::for_program(p).max_callee;
    let mut loops = HashMap::default();
    let mut scope = vec![Binding::Other; p.params(id).len()];
    visit(p, body, &mut scope, &mut |e, s, _| {
        if let Expr::Call(f, _) = p.expr(e)
            && calls[f.index()]
            && let Some(c) = countdown::Countdown::read(p, e, s)
            && let Some(left) = budget.checked_sub(c.cost(p))
        {
            loops.insert(e, c);
            budget = left;
        }
        Binding::Other
    });
    if !loops.is_empty() {
        countdown::expand(p, id, body, loops);
        normalize::resimplify(p, &[id]);
        return true;
    }
    calls[id.index()]
}

type Workers = HashMap<Vec<Read>, Option<(FnId, CtorId)>>;

fn plan(
    p: &mut Program,
    id: FnId,
    folds: &[Option<Fold>],
    workers: &mut Workers,
    changed: &mut Vec<FnId>,
    limits: InlineLimits,
) -> HashMap<ExprId, Replacement> {
    let mut replacements = HashMap::default();
    for group in groups(p, id, folds) {
        let reads: Vec<_> = group.iter().map(|u| u.read.clone()).collect();
        let Some(&(worker, ctor)) = workers
            .entry(reads)
            .or_insert_with_key(|reads| make(p, folds, reads, changed, limits))
            .as_ref()
        else {
            continue;
        };
        let first = group[0].end;
        let seeds: Vec<_> = group.iter().map(|u| *u.read.args.last().unwrap()).collect();
        for (i, u) in group.into_iter().enumerate() {
            replacements.insert(
                u.end,
                Replacement {
                    first,
                    worker,
                    ctor,
                    i,
                    seeds: if i == 0 { seeds.clone() } else { vec![] },
                },
            );
        }
    }

    replacements
}

// A group's first read must dominate every use of its result. Keep its
// index in lexical scope so sibling arms cannot see each other's reads.
fn groups(p: &Program, id: FnId, folds: &[Option<Fold>]) -> Vec<Vec<Use>> {
    let mut scope = vec![Binding::Other; p.params(id).len()];
    let mut groups: Vec<(Atom, Vec<Use>)> = Vec::new();
    visit(
        p,
        p.function(id).body().unwrap(),
        &mut scope,
        &mut |e, s, _| {
            if let Expr::Call(f, args) = p.expr(e)
                && folds.get(f.index()).is_some_and(Option::is_some)
            {
                let xs = p.atoms(args)[0];
                if let Some(u) = read(p, e, s, xs) {
                    for binding in s.iter().rev() {
                        if let Binding::Group(index) = *binding
                            && groups[index].0 == xs
                        {
                            groups[index].1.push(u);
                            return Binding::Other;
                        }
                    }
                    groups.push((xs, vec![u]));
                    return Binding::Group(groups.len() - 1);
                }
            }
            Binding::Other
        },
    );
    groups
        .into_iter()
        .map(|(_, g)| g)
        .filter(|g| g.len() > 1)
        .collect()
}

struct Replacement {
    first: ExprId,
    worker: FnId,
    ctor: CtorId,
    i: usize,
    seeds: Vec<ConstId>,
}

fn call(p: &mut Program, s: &mut copy::Scope, id: FnId, xs: Atom, seeds: &[ConstId]) -> Atom {
    let mut args = vec![xs];
    for &c in seeds {
        args.push(copy::push(p, s, Expr::Static(c)));
    }
    let args = p.terms.store_atoms(args.into_iter());
    copy::push(p, s, Expr::Call(id, args))
}

fn replace(p: &mut Program, id: FnId, edits: &HashMap<ExprId, Replacement>) {
    let n = p.params(id).len();
    let mut results = HashMap::default();
    let body = copy::body(
        p,
        p.function(id).body().unwrap(),
        (0..n).map(local).collect(),
        n,
        Some(&mut |p, s, e, term| {
            if let Expr::Call(_, args) = term
                && let Some(r) = edits.get(&e)
            {
                if r.i == 0 {
                    let xs = p.atoms(args)[0];
                    results.insert(e, call(p, s, r.worker, xs, &r.seeds));
                }
                return projection(p, s.level, results[&r.first], r.ctor, r.i);
            }
            term
        }),
    );
    p.replace_body(id, body);
}

struct Step {
    ctor: CtorId,
    bodies: Vec<Body>,
    child: Option<usize>,
    seeds: Vec<ConstId>,
}

fn seed(p: &Program, body: Body, base: usize, level: usize) -> Option<ConstId> {
    let Expr::Static(c) = p.expr(walk::bound(p, body, base, level)?) else {
        return None;
    };
    Some(c)
}

fn steps(p: &Program, folds: &[Option<Fold>], reads: &[Read]) -> Option<Vec<Step>> {
    let first = folds[reads[0].id.index()]?;
    let mut steps = Vec::new();
    for arm in p.arms(first.arms) {
        let ctor = arm.ctor;
        let mut bodies = Vec::new();
        let mut child = None;
        let mut seeds = Vec::new();
        for r in reads {
            let f = folds[r.id.index()]?;
            let body = p.arms(f.arms).iter().find(|a| a.ctor == ctor)?.body;
            let start = p.params(r.id).len() + 2;
            if let Some(args) = walk::within(p, body).find_map(|e| match p.expr(e) {
                Expr::Call(id, args) if id == f.child => Some(p.atoms(args)),
                _ => None,
            }) {
                let field = args[0].0.index() - start;
                if child.replace(field).is_some_and(|prev| prev != field) {
                    return None;
                }
                seeds.push(seed(
                    p,
                    body,
                    start + p.fields(ctor).len(),
                    args.last()?.0.index(),
                )?);
            }
            bodies.push(body);
        }
        if child.is_some() && seeds.len() != reads.len() {
            return None;
        }
        steps.push(Step {
            ctor,
            bodies,
            child,
            seeds,
        });
    }
    Some(steps)
}

fn make(
    p: &mut Program,
    folds: &[Option<Fold>],
    reads: &[Read],
    changed: &mut Vec<FnId>,
    limits: InlineLimits,
) -> Option<(FnId, CtorId)> {
    let mut budget = limits.per_function;
    // Keep the result and the loop state small even for cheap steps.
    if reads.len() > 8 {
        return None;
    }
    // Inlining can leave distinct definitions for the outer list and
    // a nested list. Reuse one worker only when their steps agree.
    for r in reads {
        let f = folds[r.id.index()]?;
        let inner = folds[f.child.index()]?;
        if inner.child != f.child
            || inner.combine != f.combine
            || !walk::same_expr(p, f.item, inner.item)
        {
            return None;
        }
        budget = budget.checked_sub(inline::cost(p, p.function(r.id).body()?))?;
    }
    let outer = steps(p, folds, reads)?;
    let fields: Vec<_> = reads.iter().map(|r| p.function(r.id).result).collect();
    let ty = p.declare_type("Together");
    p.define_type(ty, &[crate::constructor("Together", &fields)]);
    let ctor = p.ctor_at(ty, 0);
    let mut params = vec![p.params(reads[0].id)[0]];
    params.extend(fields);
    let id = p.declare("forest", &params, ty);
    Worker {
        folds,
        reads,
        id,
        ctor,
    }
    .define(p, &outer);
    changed.push(id);
    Some((id, ctor))
}

struct Worker<'a> {
    folds: &'a [Option<Fold>],
    reads: &'a [Read],
    id: FnId,
    ctor: CtorId,
}

fn single(p: &mut Program, e: Expr) -> Body {
    let tail = p.terms.push(e);
    p.terms.store_body(&[], tail)
}

impl Worker<'_> {
    fn define(&self, p: &mut Program, steps: &[Step]) {
        let n = self.reads.len() + 1;
        let f = self.folds[self.reads[0].id.index()].unwrap();
        let states = p.terms.store_atoms((1..n).map(local));
        let done = single(p, Expr::Con(self.ctor, states));
        let arms: Vec<_> = steps.iter().map(|step| self.arm(p, step)).collect();
        let arms = p.terms.store_arms(&arms);
        let step = single(p, Expr::Match(local(n), arms));
        let arms = p.terms.store_arms(&[
            Arm {
                ctor: f.empty,
                body: done,
            },
            Arm {
                ctor: f.push,
                body: step,
            },
        ]);
        let body = single(p, Expr::Match(local(0), arms));
        p.replace_body(self.id, body);
    }

    fn arm(&self, p: &mut Program, step: &Step) -> Arm {
        let n = self.reads.len() + 1;
        let end = n + 2 + p.fields(step.ctor).len();
        let mut s = copy::Scope::at(end);
        let child = step
            .child
            .map(|field| call(p, &mut s, self.id, local(n + 2 + field), &step.seeds));
        let mut next = vec![local(n + 1)];
        for (i, r) in self.reads.iter().enumerate() {
            let f = self.folds[r.id.index()].unwrap();
            let mut locals = vec![local(0)];
            for &c in &r.args[..r.args.len() - 1] {
                locals.push(copy::push(p, &mut s, Expr::Static(c)));
            }
            locals.push(local(i + 1));
            locals.extend((n..end).map(local));
            let item = copy::into(
                p,
                step.bodies[i],
                locals,
                &mut s,
                Some(&mut |p, s, _, term| {
                    if matches!(term, Expr::Call(id, _) if id == f.child) {
                        return projection(p, s.level, child.unwrap(), self.ctor, i);
                    }
                    term
                }),
            );
            let args = p.terms.store_atoms([local(i + 1), item].into_iter());
            next.push(copy::push(p, &mut s, Expr::Call(f.combine, args)));
        }
        let args = p.terms.store_atoms(next.into_iter());
        let result = copy::push(p, &mut s, Expr::Call(self.id, args));
        Arm {
            ctor: step.ctor,
            body: copy::close(p, s, result),
        }
    }
}
