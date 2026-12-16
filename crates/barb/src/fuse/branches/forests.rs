//! Traverse a list of recursive values once for several independent folds.
//! Keep independent states unless the caller observes only their sum.
//! An additive step can pass its state down to a child list.

mod sums;

use super::{
    Atom, Binding, Body, Expr, FnId, HashMap, InlineLimits, Local, Program, Read, Recognised, Use,
    copy, countdown, inline, normalize, projection, read, visit, walk,
};
use crate::{Arm, ConstId, CtorId, ExprId, Range, SequenceOperation, TypeShape, type_shape};
use sums::{Input, State};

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
            let edits = plan(p, id, &folds, &mut workers, &mut changed, &known);
            if edits.is_empty() {
                p.replace_body(id, body);
            } else {
                replace(p, id, &edits);
                changed.push(id);
            }
        }
    }
    if summarize(p, &workers, &folds) {
        crate::sweep::sweep(p);
    } else {
        normalize::resimplify(p, &changed);
    }
}

// An additive worker is still in its canonical form here. Try it
// before simplification distributes its tail call through matches.
fn summarize(p: &mut Program, workers: &Workers, folds: &[Option<Fold>]) -> bool {
    let mut options = workers
        .iter()
        .filter_map(|(inputs, worker)| {
            let (reader, result) = (*worker)?;
            if inputs.iter().any(|i| i.state == State::Separate) {
                return None;
            }
            let fold = folds[inputs[0].read.id.index()]?;
            Some((reader, result, fold))
        })
        .collect::<Vec<_>>();
    options.sort_by_key(|x| x.0);
    options.into_iter().any(|(reader, result, fold)| {
        super::private::summary::apply(p, reader, result, fold.combine, fold.empty, fold.push)
    })
}

fn expand(p: &mut Program, id: FnId, body: Body, calls: &[bool]) -> bool {
    let mut budget = InlineLimits::for_program(p).max_callee;
    let mut loops = HashMap::default();
    let mut scope = vec![Binding::Other; p.params(id).len()];
    visit(p, body, &mut scope, &mut |e, s, _, _| {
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

type Workers = HashMap<Vec<Input>, Option<(FnId, CtorId)>>;

fn plan(
    p: &mut Program,
    id: FnId,
    folds: &[Option<Fold>],
    workers: &mut Workers,
    changed: &mut Vec<FnId>,
    known: &Recognised,
) -> HashMap<ExprId, Replacement> {
    let mut replacements = HashMap::default();
    let mut sums = HashMap::default();
    for group in groups(p, id, folds, known, &mut sums) {
        // Bound copied steps as well as the number of results.
        if group.len() > 8 {
            continue;
        }
        let reads = sums::inputs(p, known, folds, &group, &sums);
        let mut seeds = Vec::new();
        let mut positions = Vec::new();
        for r in &reads {
            positions.push(r.output());
            if r.output().is_some() {
                seeds.push(*r.read.args.last().unwrap());
            }
        }
        let Some(&(worker, ctor)) = workers
            .entry(reads)
            .or_insert_with_key(|reads| make(p, folds, reads, changed))
            .as_ref()
        else {
            continue;
        };
        let first = group[0].end;
        for (i, u) in positions.into_iter().zip(group) {
            replacements.insert(
                u.end,
                Replacement {
                    first,
                    worker,
                    ctor,
                    i,
                    seeds: std::mem::take(&mut seeds),
                },
            );
        }
    }

    replacements
}

// A group's first read must dominate every use of its result. Keep its
// index in lexical scope so sibling arms cannot see each other's reads.
fn groups(
    p: &Program,
    id: FnId,
    folds: &[Option<Fold>],
    known: &Recognised,
    sums: &mut HashMap<ExprId, ExprId>,
) -> Vec<Vec<Use>> {
    let mut scope = vec![Binding::Other; p.params(id).len()];
    let mut seen = rustc_hash::FxHashSet::default();
    let mut groups: Vec<(Atom, Vec<Use>)> = Vec::new();
    visit(
        p,
        p.function(id).body().unwrap(),
        &mut scope,
        &mut |e, s, body, base| {
            if let Expr::Call(f, args) = p.expr(e)
                && folds.get(f.index()).is_some_and(Option::is_some)
            {
                let xs = p.atoms(args)[0];
                if let Some(u) = read(p, e, s, xs) {
                    if seen.insert(body.tail) {
                        sums.extend(sums::roots(p, known, body, base));
                    }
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
    i: Option<usize>,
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
                if e == r.first {
                    let xs = p.atoms(args)[0];
                    results.insert(e, call(p, s, r.worker, xs, &r.seeds));
                }
                return result(p, s.level, results[&r.first], r.ctor, r.i, args);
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

fn steps(p: &Program, folds: &[Option<Fold>], reads: &[Input]) -> Option<Vec<Step>> {
    let first = folds[reads[0].read.id.index()]?;
    let mut steps = Vec::new();
    for arm in p.arms(first.arms) {
        let ctor = arm.ctor;
        let mut bodies = Vec::new();
        let mut child = None;
        let mut seeds = Vec::new();
        for Input { read: r, .. } in reads {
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
    reads: &[Input],
    changed: &mut Vec<FnId>,
) -> Option<(FnId, CtorId)> {
    let mut budget = InlineLimits::for_program(p).per_function;
    // Inlining can leave distinct definitions for the outer list and
    // a nested list. Reuse one worker only when their steps agree.
    for Input { read: r, .. } in reads {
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
    let fields: Vec<_> = reads
        .iter()
        .filter(|r| r.output().is_some())
        .map(|r| p.function(r.read.id).result)
        .collect();
    let ty = p.declare_type("Together");
    p.define_type(ty, &[crate::constructor("Together", &fields)]);
    let ctor = p.ctor_at(ty, 0);
    let mut params = vec![p.params(reads[0].read.id)[0]];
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
    reads: &'a [Input],
    id: FnId,
    ctor: CtorId,
}

fn single(p: &mut Program, e: Expr) -> Body {
    let tail = p.terms.push(e);
    p.terms.store_body(&[], tail)
}

impl Worker<'_> {
    fn define(&self, p: &mut Program, steps: &[Step]) {
        let n = p.params(self.id).len();
        let f = self.folds[self.reads[0].read.id.index()].unwrap();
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

    // For an additive fold, old + child(seed) equals seed + child(old).
    // Send old down so it need not survive the recursive call.
    fn descend(&self, p: &mut Program, s: &mut copy::Scope, step: &Step, xs: Atom) -> Atom {
        let mut args = vec![xs];
        for (input, &seed) in self.reads.iter().zip(&step.seeds) {
            match input.state {
                State::Separate => args.push(copy::push(p, s, Expr::Static(seed))),
                State::Carry => args.push(local(input.index + 1)),
                State::Join => {}
            }
        }
        let args = p.terms.store_atoms(args.into_iter());
        copy::push(p, s, Expr::Call(self.id, args))
    }

    fn arm(&self, p: &mut Program, step: &Step) -> Arm {
        let n = p.params(self.id).len();
        let end = n + 2 + p.fields(step.ctor).len();
        let mut s = copy::Scope::at(end);
        let child = step
            .child
            .map(|field| self.descend(p, &mut s, step, local(n + 2 + field)));
        let mut next: Vec<_> = (0..n).map(local).collect();
        next[0] = local(n + 1);
        for (i, input) in self.reads.iter().enumerate() {
            let slot = input.index + 1;
            if child.is_some() && input.state == State::Carry {
                next[slot] = copy::push(p, &mut s, Expr::Static(step.seeds[i]));
            }
            let item = self.item(p, &mut s, input, step.bodies[i], child, n..end);
            let f = self.folds[input.read.id.index()].unwrap();
            let args = p.terms.store_atoms([next[slot], item].into_iter());
            next[slot] = copy::push(p, &mut s, Expr::Call(f.combine, args));
        }
        let args = p.terms.store_atoms(next.into_iter());
        let result = copy::push(p, &mut s, Expr::Call(self.id, args));
        Arm {
            ctor: step.ctor,
            body: copy::close(p, s, result),
        }
    }

    fn item(
        &self,
        p: &mut Program,
        s: &mut copy::Scope,
        input: &Input,
        body: Body,
        child: Option<Atom>,
        fields: std::ops::Range<usize>,
    ) -> Atom {
        let r = &input.read;
        let f = self.folds[r.id.index()].unwrap();
        let mut locals = vec![local(0)];
        for &c in &r.args[..r.args.len() - 1] {
            locals.push(copy::push(p, s, Expr::Static(c)));
        }
        locals.push(local(input.index + 1));
        locals.extend(fields.map(local));
        copy::into(
            p,
            body,
            locals,
            s,
            Some(&mut |p, s, _, term| {
                if let Expr::Call(id, args) = term
                    && id == f.child
                {
                    return result(p, s.level, child.unwrap(), self.ctor, input.output(), args);
                }
                term
            }),
        )
    }
}

// A joined summand has already contributed to another result. Leave
// its original seed in the expression that consumes the sum.
fn result(
    p: &mut Program,
    level: usize,
    value: Atom,
    ctor: CtorId,
    index: Option<usize>,
    args: Range,
) -> Expr {
    match index {
        Some(i) => projection(p, level, value, ctor, i),
        None => Expr::Atom(*p.atoms(args).last().unwrap()),
    }
}
