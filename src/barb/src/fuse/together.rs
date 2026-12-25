//! Runs several independent folds over one list in the same loop as its
//! producer.
//!
//! A fold whose step branches goes last, so that the steps of the others aren't
//! copied into each branch.

use super::Producer;
use super::{
    Arm, Atom, Body, Consumer, Expr, FnId, Fusion, Local, OriginalCall, Program, Scope,
    SequenceOperation, TypeShape, UNREAD, copy, walk,
};
use crate::{CtorId, Range};

#[derive(Clone, Copy)]
struct Call {
    at: usize,
    id: FnId,
    args: Range,
}

struct Schedule {
    readers: Vec<Call>,
    run_at: usize,
    crosses_effects: bool,
}

struct Site {
    source: Call,
    producer: Producer,
    readers: Vec<Call>,
    group: FnId,
    run_at: usize,
    seeds: Vec<(usize, crate::ConstId)>,
}

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

impl Fusion<'_> {
    pub(super) fn close(&mut self, scope: Scope, result: Atom) -> Body {
        let base = scope.level - scope.bindings.len();
        let body = copy::close(self.program, scope, result);
        if self.runs.is_some() {
            return body;
        }
        let binding_count = self.program.bindings(body.bindings).len();
        if binding_count < 2 {
            return body;
        }
        let mut counts = None;
        for at in 0..binding_count {
            let binding = self.program.bindings(body.bindings)[at];
            let Expr::Call(id, args) = self.program.expr(binding) else {
                continue;
            };
            let Some(producer) = self.seeded(id, body, base, |p, i| p.atoms(args)[i]) else {
                continue;
            };
            let reads = counts.get_or_insert_with(|| walk::live_reads(self.program, body, base));
            if reads[at] < 2 || at + 1 == binding_count {
                continue;
            }
            let source = Call { at, id, args };
            let Some(site) = self.schedule(body, base, source, producer, reads[at]) else {
                continue;
            };
            return self.replace_reads(body, base, reads, &site);
        }
        body
    }

    fn replace_reads(&mut self, body: Body, base: usize, reads: &[usize], site: &Site) -> Body {
        let mut scope = Scope::at(base);
        let mut locals: Vec<_> = (0..base).map(local).collect();
        let mut bindings = self.program.bindings(body.bindings).to_vec();
        let tail = base + bindings.len();
        bindings.push(body.tail);
        // All the results may become available at the first read. Reserve a
        // slot for each binding, and copy each expression with only the earlier
        // ones in scope.
        locals.resize(tail + 1, UNREAD);
        for (i, expr) in bindings.into_iter().enumerate() {
            if i == site.run_at {
                for &(at, value) in &site.seeds {
                    locals[at] = copy::push(self.program, &mut scope, Expr::Static(value));
                }
                let value = self.run_folds(site, &locals, &mut scope);
                let ctor = self
                    .program
                    .ctor_at(self.program.function(site.group).result, 0);
                for (index, reader) in site.readers.iter().enumerate() {
                    locals[base + reader.at] = field(self.program, &mut scope, value, ctor, index);
                }
            } else if i != site.source.at
                && !site.readers.iter().any(|r| r.at == i)
                && locals[base + i] == UNREAD
                && !(reads.get(i) == Some(&0) && matches!(self.program.expr(expr), Expr::Con(..)))
            {
                locals[base + i] =
                    copy::expr(self.program, expr, &locals[..base + i], &mut scope, None);
            }
        }
        copy::close(self.program, scope, locals[tail])
    }

    fn run_folds(&mut self, site: &Site, locals: &[Atom], scope: &mut Scope) -> Atom {
        let source =
            OriginalCall::mapped(site.source.id, self.program.atoms(site.source.args), locals);
        let mut reader = OriginalCall {
            callee: site.group,
            args: vec![UNREAD],
        };
        for next in &site.readers {
            if self.length(next.id) {
                let ty = self.program.function(next.id).result;
                let zero = self.program.intern_number(ty, 0).expect("a natural");
                reader
                    .args
                    .push(copy::push(self.program, scope, Expr::Static(zero)));
            } else {
                reader.args.extend(
                    self.program.atoms(next.args)[1..]
                        .iter()
                        .map(|v| locals[v.0.index()]),
                );
            }
        }
        self.combine(&source, site.producer, &reader, 0, scope)
            .emit(self.program, scope)
    }

    fn schedule(
        &mut self,
        body: Body,
        base: usize,
        source: Call,
        producer: Producer,
        count: usize,
    ) -> Option<Site> {
        let Schedule {
            mut readers,
            run_at,
            crosses_effects,
        } = self.readers(body, base, source.at, count)?;
        let mut seeds = Vec::new();
        for reader in &readers[1..] {
            // A fold can move past pure arithmetic. It can't move before an
            // effect, because a fold that never returns would then prevent the
            // effect.
            if crosses_effects && !self.length(reader.id) {
                return None;
            }
            for x in &self.program.atoms(reader.args)[1..] {
                let at = x.0.index();
                if at >= base + run_at {
                    let Expr::Static(value) = self
                        .program
                        .expr(self.program.bindings(body.bindings)[at - base])
                    else {
                        return None;
                    };
                    seeds.push((at, value));
                }
            }
        }
        let group = self.group(&mut readers)?;
        Some(Site {
            source,
            producer,
            readers,
            group,
            run_at,
            seeds,
        })
    }

    fn readers(&self, body: Body, base: usize, at: usize, count: usize) -> Option<Schedule> {
        let p = &*self.program;
        let level = base + at;
        let mut readers: Vec<Call> = Vec::new();
        let mut separated = false;
        let mut effects = false;
        let exprs = p.bindings(body.bindings).iter().chain([&body.tail]);
        for (i, &expr) in exprs.enumerate().skip(at + 1) {
            let previous = |x: Atom| readers.iter().any(|r| x == local(base + r.at));
            if let Expr::Call(id, args) = p.expr(expr)
                && p.atoms(args).first() == Some(&local(level))
            {
                if p.atoms(args).iter().copied().any(previous) {
                    return None;
                }
                readers.push(Call { at: i, id, args });
                if readers.len() == count {
                    let run_at = if separated { readers[0].at } else { i };
                    return Some(Schedule {
                        readers,
                        run_at,
                        crosses_effects: effects,
                    });
                }
            } else {
                effects |= walk::nested(p, [expr])
                    .any(|e| matches!(p.expr(e),Expr::Call(id,_) if !self.pure[id.index()]));
                if readers.is_empty() && effects {
                    return None;
                }
                if !readers.is_empty() {
                    separated |= !matches!(p.expr(expr), Expr::Static(_) | Expr::Con(..))
                        || walk::operands(p, expr).any(previous);
                }
            }
        }
        None
    }

    /// Returns a fold that computes the length of its list together with the
    /// result of `fold`.
    pub(super) fn counted(&mut self, fold: FnId, length: FnId) -> Option<FnId> {
        let mut readers = [length, fold].map(|id| Call {
            at: 0,
            id,
            args: Range::EMPTY,
        });
        self.group(&mut readers)
    }

    pub(super) fn length(&self, id: FnId) -> bool {
        self.recognised.sequences.get(id.index()) == Some(&Some(SequenceOperation::Length))
    }

    // Returns the fold whose step goes last, or nothing if the steps of two
    // folds branch.
    fn last_step(&mut self, readers: &[Call]) -> Option<usize> {
        let mut last = None;
        let mut branching = None;
        for (i, reader) in readers.iter().enumerate() {
            if self.length(reader.id) {
                continue;
            }
            let step = self.fold(reader.id)?.step.item;
            if !matches!(self.program.expr(step.tail), Expr::Call(..))
                && branching.replace(i).is_some()
            {
                return None;
            }
            last = Some(i);
        }
        branching.or(last)
    }

    fn group(&mut self, readers: &mut [Call]) -> Option<FnId> {
        let last = self.last_step(readers)?;
        readers[last..].rotate_left(1);
        let ids: Vec<_> = readers.iter().map(|r| r.id).collect();
        if let Some(&id) = self.groups.get(&ids) {
            return Some(id);
        }
        let mut params = vec![self.program.params(ids[0])[0]];
        let mut results = Vec::new();
        let mut steps = Vec::new();
        for &id in &ids {
            let start = params.len();
            let ty = self.program.function(id).result;
            results.push(ty);
            let fold = if self.length(id) {
                params.push(ty);
                None
            } else {
                params.extend_from_slice(&self.program.params(id)[1..]);
                Some(self.fold(id)?)
            };
            steps.push(Step {
                id,
                fold,
                params: start..params.len(),
            });
        }
        let id = define(self.program, &params, &results, &steps);
        self.pure.push(true);
        self.consumer(id)?;
        self.groups.insert(ids, id);
        Some(id)
    }

    pub(super) fn fold(&mut self, id: FnId) -> Option<Consumer> {
        let c = self.consumer(id)?;
        let rest = self.program.params(id).len() + c.step.recursive;
        if c.list != 0 || !exhaustive(self.program, c.step.item, id, rest) {
            return None;
        }
        Some(c)
    }
}

fn exhaustive(p: &Program, body: Body, id: FnId, rest: usize) -> bool {
    match p.expr(body.tail) {
        Expr::Match(_, arms) => p.arms(arms).iter().all(|a| exhaustive(p, a.body, id, rest)),
        Expr::Call(f, args) => f == id && p.atoms(args)[0] == local(rest),
        _ => false,
    }
}

pub(super) fn projection(
    p: &mut Program,
    level: usize,
    value: Atom,
    ctor: CtorId,
    i: usize,
) -> Expr {
    let tail = p.terms.push(Expr::Atom(local(level + i)));
    let body = p.terms.store_body(&[], tail);
    let arms = p.terms.store_arms(&[Arm { ctor, body }]);
    Expr::Match(value, arms)
}

pub(super) fn field(
    p: &mut Program,
    scope: &mut Scope,
    value: Atom,
    ctor: CtorId,
    i: usize,
) -> Atom {
    let expr = projection(p, scope.level, value, ctor, i);
    copy::push(p, scope, expr)
}

struct Step {
    id: FnId,
    fold: Option<Consumer>,
    params: std::ops::Range<usize>,
}

fn define(
    p: &mut Program,
    params: &[crate::TypeId],
    results: &[crate::TypeId],
    steps: &[Step],
) -> FnId {
    let result = p.declare_type("Together");
    p.define_type(result, &[crate::constructor("Together", results)]);
    let id = p.declare("together", params, result);
    let list = crate::sequence::sequence(p, params[0]).expect("a fold reads a sequence");
    let arity = params.len();
    let mut scope = Scope::at(arity);
    let values: Vec<_> = steps
        .iter()
        .map(|step| {
            step.fold.map_or_else(
                || local(step.params.start),
                |fold| copy::into(p, fold.step.empty, step.locals(), &mut scope, None),
            )
        })
        .collect();
    let ctor = p.ctor_at(result, 0);
    let fields = p.terms.store_atoms(values.into_iter());
    let value = copy::push(p, &mut scope, Expr::Con(ctor, fields));
    let empty = copy::close(p, scope, value);
    let item = item(p, id, arity, steps);
    let arms = p.terms.store_arms(&[
        Arm {
            ctor: list.empty,
            body: empty,
        },
        Arm {
            ctor: list.push,
            body: item,
        },
    ]);
    let tail = p.terms.push(Expr::Match(local(0), arms));
    let body = p.terms.store_body(&[], tail);
    p.replace_body(id, body);
    id
}

fn item(p: &mut Program, id: FnId, arity: usize, steps: &[Step]) -> Body {
    let mut scope = Scope::at(arity + 2);
    let fields = [local(arity), local(arity + 1)];
    let (last, prefix) = steps.split_last().expect("at least two readers");
    let fold = last.fold.expect("the last reader is a fold");
    let rest = fields[fold.step.recursive];
    let mut next = vec![rest];
    for step in prefix {
        step.advance(p, &mut scope, fields, &mut next);
    }
    let mut advance = |p: &mut Program, _: &mut Scope, _, expr| {
        if let Expr::Call(f, args) = expr
            && f == last.id
            && p.atoms(args)[0] == rest
        {
            let mut all = next.clone();
            all.extend_from_slice(&p.atoms(args)[1..]);
            return Expr::Call(id, p.terms.store_atoms(all.into_iter()));
        }
        expr
    };
    let mut locals = last.locals();
    locals.extend(fields);
    let value = copy::into(p, fold.step.item, locals, &mut scope, Some(&mut advance));
    copy::close(p, scope, value)
}

impl Step {
    fn locals(&self) -> Vec<Atom> {
        std::iter::once(local(0))
            .chain(self.params.clone().map(local))
            .collect()
    }

    fn advance(&self, p: &mut Program, scope: &mut Scope, fields: [Atom; 2], next: &mut Vec<Atom>) {
        let Some(fold) = self.fold else {
            let TypeShape::Natural { push, .. } = crate::type_shape(p, p.function(self.id).result)
            else {
                unreachable!()
            };
            let n = p
                .terms
                .store_atoms(std::iter::once(local(self.params.start)));
            next.push(copy::push(p, scope, Expr::Con(push, n)));
            return;
        };
        let mut locals = self.locals();
        locals.extend(fields);
        for expr in p.bindings(fold.step.item.bindings).to_vec() {
            let value = copy::expr(p, expr, &locals, scope, None);
            locals.push(value);
        }
        let Expr::Call(_, args) = p.expr(fold.step.item.tail) else {
            unreachable!()
        };
        next.extend(p.atoms(args)[1..].iter().map(|a| locals[a.0.index()]));
    }
}
