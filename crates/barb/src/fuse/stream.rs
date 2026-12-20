//! Stream a fallible append loop into a pure, terminating fold. A stopped
//! fold still drains the producer. Only success exposes the fold answer.
//!
//! The append accumulator starts empty. Replace it with Next(seeds).
//! At each append, a recursive fold call becomes Next(updated) and
//! an early answer becomes Done(answer). At success run the empty
//! arm on Next or unwrap Done. Failure discards either state.
//! The caller still matches the producer result at its original site,
//! including when an effect such as closing a file comes in between.
//!
//! A fold that pushes onto an accumulator and reverses it at the end is
//! copied appending, where its seed is empty: inside the state no later
//! pass sees an accumulator to build forwards.

mod total;
use super::{
    Arm, Atom, Body, ConsumerStep, Expr, ExprId, FnId, Fusion, Local, Program, Scope,
    SequenceOperation, copy, walk,
};
use crate::{
    ConstId, CtorId,
    reversed::Forwards,
    scoped::{self, Origin},
};

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}
struct Site {
    source: ExprId,
    build: FnId,
    matched: ExprId,
    success: CtorId,
    call: ExprId,
    fold: FnId,
    seeds: Vec<ConstId>,
}

impl Fusion<'_> {
    pub(super) fn stream(&mut self, id: FnId) -> Option<Body> {
        let p = &*self.program;
        let body = p.function(id).body()?;
        if self.pure[id.index()] {
            return None;
        }
        let mut found = None;
        scoped::visit(p, body, &mut scoped::parameters(p, id), &mut |e, s| {
            if found.is_none() {
                found = Site::at(p, e, s);
            }
        });
        let site = found?;
        if site.build == id || self.pure[site.build.index()] || !site.unique(p, body, id) {
            return None;
        }
        let producer = site.producer(p, &self.recognised)?;
        let reader = self.consumer(site.fold)?;
        if reader.list != 0 {
            return None;
        }
        let p = &*self.program;
        let step = reader.step;
        let exits = exits(p, &self.recognised, site.fold, step)?;
        let forwards = self.forwards(&site);
        self.pure.push(false);
        let advance = Advance {
            fold: site.fold,
            step,
            exits: &exits,
            forwards: &forwards,
        };
        Some(site.install(self.program, id, body, &producer, &advance))
    }

    /// The fold's body appending to each accumulator the site seeds with an
    /// empty list.
    fn forwards(&mut self, site: &Site) -> Forwards {
        let p = &mut *self.program;
        let defined = p.functions().len();
        let empty: Vec<bool> = site
            .seeds
            .iter()
            .map(|&seed| p.fields(p.constant(seed).constructor()).is_empty())
            .collect();
        let starts_empty = |parameter: usize| parameter > 0 && empty[parameter - 1];
        let forwards = Forwards::of(p, &self.recognised, site.fold, &starts_empty);
        let written = p.functions().len() - defined;
        self.pure.extend(std::iter::repeat_n(true, written));
        forwards
    }
}

fn exits(
    p: &Program,
    known: &crate::facts::Recognised,
    fold: FnId,
    step: ConsumerStep,
) -> Option<Vec<ExprId>> {
    let rest = p.params(fold).len() + step.recursive;
    let mut exits = vec![];
    let mut tails = vec![];
    if !walk::tails(p, step.item.tail, &mut |e| {
        tails.push(e);
        match p.expr(e) {
            Expr::Call(f, args) if f == fold && p.atoms(args)[0] == local(rest) => true,
            Expr::Con(..) | Expr::Static(_) => {
                exits.push(e);
                true
            }
            _ => false,
        }
    }) || walk::calls(p, step.empty, fold)
    {
        return None;
    }
    let calls = walk::within(p, step.item)
        .filter(|&e| matches!(p.expr(e),Expr::Call(f,_) if f==fold))
        .count();
    if calls == 0
        || calls != walk::reads(p, walk::within(p, step.item), rest)
        || !total::proves(p, known, fold)
    {
        return None;
    }
    if !distinct(p, step.item, &tails) || tails.len() != calls + exits.len() {
        return None;
    }
    Some(exits)
}

// Expression IDs may be shared between scopes. An edit keyed by ID
// must name just the occurrence where we proved its preconditions.
fn distinct(p: &Program, b: Body, ids: &[ExprId]) -> bool {
    ids.iter().enumerate().all(|(i, e)| !ids[..i].contains(e))
        && walk::within(p, b).filter(|e| ids.contains(e)).count() == ids.len()
}
struct Producer {
    again: ExprId,
    body: Body,
    append: ExprId,
    ends: Vec<ExprId>,
}
impl Site {
    fn at(p: &Program, e: ExprId, s: &[Origin]) -> Option<Self> {
        let Expr::Call(fold, args) = p.expr(e) else {
            return None;
        };
        let (&head, init) = p.atoms(args).split_first()?;
        let Origin::Field {
            matched,
            ctor: success,
            at: 0,
        } = s[head.0.index()]
        else {
            return None;
        };
        if p.fields(success).len() != 1
            || crate::sequence::sequence(p, p.fields(success)[0]).is_none()
        {
            return None;
        }
        let Expr::Match(on, _) = p.expr(matched) else {
            return None;
        };
        let Origin::Binding(source) = s[on.0.index()] else {
            return None;
        };
        let Expr::Call(build, params) = p.expr(source) else {
            return None;
        };
        let acc = *p.atoms(params).last()?;
        if !scoped::is_empty(p, s, acc) || p.params(build).last() != p.fields(success).first() {
            return None;
        }
        let seeds = Self::seeds(p, s, init)?;
        Some(Self {
            source,
            build,
            matched,
            success,
            call: e,
            fold,
            seeds,
        })
    }
    fn seeds(p: &Program, scope: &[Origin], init: &[Atom]) -> Option<Vec<ConstId>> {
        init.iter()
            .map(|a| {
                let Origin::Binding(b) = scope[a.0.index()] else {
                    return None;
                };
                let Expr::Static(k) = p.expr(b) else {
                    return None;
                };
                Some(k)
            })
            .collect()
    }
    fn unique(&self, p: &Program, b: Body, id: FnId) -> bool {
        let mut reads = 0;
        scoped::visit(p, b, &mut scoped::parameters(p, id), &mut |e, s| {
            for a in walk::operands(p, e) {
                match s[a.0.index()] {
                    Origin::Binding(src) if src == self.source => reads += 1,
                    Origin::Field { matched, ctor, .. }
                        if matched == self.matched && ctor == self.success =>
                    {
                        reads += 1;
                    }
                    _ => {}
                }
            }
        });
        reads == 2 && distinct(p, b, &[self.source, self.matched, self.call])
    }
    fn producer(&self, p: &Program, k: &crate::facts::Recognised) -> Option<Producer> {
        let body = p.function(self.build).body()?;
        let acc = p.params(self.build).len() - 1;
        let mut ends = vec![];
        let mut again = None;
        if !walk::tails(p, body.tail, &mut |e| match p.expr(e) {
            Expr::Con(c, args) if c != self.success || p.atoms(args) == [local(acc)] => {
                ends.push(e);
                true
            }
            Expr::Call(f, _) if f == self.build => again.replace(e).is_none(),
            _ => false,
        }) {
            return None;
        }
        let again = again?;
        let append = self.append(p, k, body, acc, again)?;
        let mut ids = ends.clone();
        ids.extend([again, append]);
        let returns = ends
            .iter()
            .filter(|&&e| matches!(p.expr(e),Expr::Con(c,_) if c==self.success))
            .count();
        (returns > 0
            && walk::reads(p, walk::within(p, body), acc) == returns + 1
            && distinct(p, body, &ids))
        .then_some(Producer {
            again,
            body,
            append,
            ends,
        })
    }
    fn append(
        &self,
        p: &Program,
        k: &crate::facts::Recognised,
        body: Body,
        acc: usize,
        again: ExprId,
    ) -> Option<ExprId> {
        let mut append = None;
        scoped::visit(
            p,
            body,
            &mut scoped::parameters(p, self.build),
            &mut |e, s| {
                if e == again
                    && let Expr::Call(_, args) = p.expr(e)
                    && let Some(a) = p.atoms(args).last()
                    && let Origin::Binding(b) = s[a.0.index()]
                    && let Expr::Call(f, x) = p.expr(b)
                    && k.sequences.get(f.index()) == Some(&Some(SequenceOperation::Append))
                    && p.atoms(x)[0] == local(acc)
                {
                    append = Some((b, a.0.index()));
                }
            },
        );
        let (append, level) = append?;
        let mut uses = 0;
        scoped::visit(
            p,
            body,
            &mut scoped::parameters(p, self.build),
            &mut |e, s| {
                if matches!(s.get(level),Some(Origin::Binding(b)) if *b==append) {
                    uses += walk::operands(p, e)
                        .filter(|a| a.0.index() == level)
                        .count();
                }
            },
        );
        (uses == 1).then_some(append)
    }
    fn install(
        &self,
        p: &mut Program,
        id: FnId,
        body: Body,
        producer: &Producer,
        advance: &Advance<'_>,
    ) -> Body {
        let params = p.params(self.fold)[1..].to_vec();
        let answer = p.function(self.fold).result;
        let state = p.declare_type("FoldState");
        let mut variants = vec![crate::constructor("Next", &params)];
        let stopped = [answer];
        if !advance.exits.is_empty() {
            variants.push(crate::constructor("Done", &stopped));
        }
        p.define_type(state, &variants);
        let next = p.ctor_at(state, 0);
        let old = p.function(self.build).result;
        let ok = p.tag(self.success);
        let output = p.copy_type(old, ".fold", &mut |tag, _, ty, _| {
            if tag == usize::try_from(ok).unwrap() {
                answer
            } else {
                ty
            }
        });
        let mut inputs = p.params(self.build).to_vec();
        let n = inputs.len();
        inputs[n - 1] = state;
        let name = format!(
            "{}+{}",
            p.name(p.function(self.build).name),
            p.name(p.function(self.fold).name)
        );
        let worker = p.declare(&name, &inputs, output);
        advance.define(p, worker, next, producer, output, self.success);
        self.redirect(p, id, body, worker, output, next)
    }
    fn redirect(
        &self,
        p: &mut Program,
        id: FnId,
        body: Body,
        worker: FnId,
        output: crate::TypeId,
        next: CtorId,
    ) -> Body {
        let n = p.params(worker).len();
        let mut edit = |p: &mut Program, s: &mut Scope, e, x| match x {
            Expr::Call(_, args) if e == self.source => {
                let mut args = p.atoms(args).to_vec();
                let seeds = self
                    .seeds
                    .iter()
                    .map(|&k| copy::push(p, s, Expr::Static(k)))
                    .collect::<Vec<_>>();
                let fields = p.terms.store_atoms(seeds.into_iter());
                args[n - 1] = copy::push(p, s, Expr::Con(next, fields));
                Expr::Call(worker, p.terms.store_atoms(args.into_iter()))
            }
            Expr::Call(_, args) if e == self.call => Expr::Atom(p.atoms(args)[0]),
            Expr::Match(a, arms) if e == self.matched => {
                let mut arms = p.arms(arms).to_vec();
                for arm in &mut arms {
                    arm.ctor = p.ctor_at(output, p.tag(arm.ctor));
                }
                Expr::Match(a, p.terms.store_arms(&arms))
            }
            _ => x,
        };
        let n = p.params(id).len();
        copy::body(p, body, (0..n).map(local).collect(), n, Some(&mut edit))
    }
}
struct Advance<'a> {
    fold: FnId,
    step: ConsumerStep,
    exits: &'a [ExprId],
    forwards: &'a Forwards,
}
impl Advance<'_> {
    fn define(
        &self,
        p: &mut Program,
        worker: FnId,
        next: CtorId,
        producer: &Producer,
        output: crate::TypeId,
        success: CtorId,
    ) {
        let n = p.params(worker).len();
        let mut edit = |p: &mut Program, s: &mut Scope, e, x| match x {
            Expr::Call(_, args) if e == producer.append => {
                let [a, item] = p.atoms(args) else {
                    unreachable!()
                };
                self.advance(p, next, s.level, *a, Some(*item))
            }
            Expr::Call(_, args) if e == producer.again => Expr::Call(worker, args),
            Expr::Con(c, args) if producer.ends.contains(&e) => {
                let args = if c == success {
                    let end = self.advance(p, next, s.level, local(n - 1), None);
                    let a = copy::push(p, s, end);
                    p.terms.store_atoms(std::iter::once(a))
                } else {
                    args
                };
                Expr::Con(p.ctor_at(output, p.tag(c)), args)
            }
            _ => x,
        };
        let new = copy::body(
            p,
            producer.body,
            (0..n).map(local).collect(),
            n,
            Some(&mut edit),
        );
        p.replace_body(worker, new);
    }
    fn advance(
        &self,
        p: &mut Program,
        next: CtorId,
        at: usize,
        state: Atom,
        item: Option<Atom>,
    ) -> Expr {
        let Self {
            step,
            exits,
            forwards,
            ..
        } = *self;
        let n = p.fields(next).len();
        let mut args = vec![state];
        args.extend((at..at + n).map(local));
        let mut arms = vec![];
        let done = (!exits.is_empty()).then(|| p.ctor_at(p.ctor(next).owner, 1));
        let body = if let Some(head) = item {
            // The recursive field is read only in the calls we replace.
            // Use a placeholder there regardless of the list's field order.
            args.extend([head, head]);
            let mut edit = |p: &mut Program, s: &mut Scope, e, x| match x {
                Expr::Call(f, fields) if f == self.fold => {
                    let args = p.atoms(fields)[1..].to_vec();
                    Expr::Con(next, p.terms.store_atoms(args.into_iter()))
                }
                _ if exits.contains(&e) => {
                    let answer = copy::push(p, s, x);
                    Expr::Con(done.unwrap(), p.terms.store_atoms(std::iter::once(answer)))
                }
                _ => forwards.written(p, e, x),
            };
            copy::body(p, step.item, args, at + n, Some(&mut edit))
        } else {
            let mut edit = |p: &mut Program, _: &mut Scope, e, x| forwards.written(p, e, x);
            copy::body(p, step.empty, args, at + n, Some(&mut edit))
        };
        arms.push(Arm { ctor: next, body });
        if let Some(ctor) = done {
            let tail = p
                .terms
                .push(Expr::Atom(if item.is_some() { state } else { local(at) }));
            arms.push(Arm {
                ctor,
                body: p.terms.store_body(&[], tail),
            });
        }
        Expr::Match(state, p.terms.store_arms(&arms))
    }
}
