//! Two exhaustive folds can share the step of a private producer.
//! Put a straight step before a branching one, so neither is duplicated.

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

struct Site {
    source: Call,
    producer: Producer,
    left: Call,
    right: Call,
    paired: FnId,
    run_at: usize,
    seeds: Vec<(usize, crate::ConstId)>,
}

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

impl Fusion<'_> {
    pub(super) fn close(&mut self, scope: Scope, result: Atom) -> Body {
        let base = scope.level - scope.bindings.len();
        let mut body = copy::close(self.program, scope, result);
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
            if reads[at] == 1
                && let Some(new) = self.replay(body, base, at, producer)
            {
                body = new;
                counts = None;
                continue;
            }
            if reads[at] != 2 || at + 1 == binding_count {
                continue;
            }
            let source = Call { at, id, args };
            let Some(site) = self.schedule(body, base, source, producer) else {
                continue;
            };
            return self.replace_pair(body, base, reads, &site);
        }
        body
    }

    fn replace_pair(&mut self, body: Body, base: usize, reads: &[usize], site: &Site) -> Body {
        let mut scope = Scope::at(base);
        let mut locals: Vec<_> = (0..base).map(local).collect();
        let mut bindings = self.program.bindings(body.bindings).to_vec();
        let tail = base + bindings.len();
        bindings.push(body.tail);
        // Both projections can be ready at the first read. Reserve their
        // slots, but copy each expression with only its own locals in scope.
        locals.resize(tail + 1, UNREAD);
        for (i, expr) in bindings.into_iter().enumerate() {
            if i == site.run_at {
                for &(at, value) in &site.seeds {
                    locals[at] = copy::push(self.program, &mut scope, Expr::Static(value));
                }
                let value = self.run_pair(site, &locals, &mut scope);
                let ctor = self
                    .program
                    .ctor_at(self.program.function(site.paired).result, 0);
                for (index, reader) in [site.left, site.right].into_iter().enumerate() {
                    locals[base + reader.at] = field(self.program, &mut scope, value, ctor, index);
                }
            } else if i != site.source.at
                && i != site.left.at
                && i != site.right.at
                && locals[base + i] == UNREAD
                && !(reads.get(i) == Some(&0) && matches!(self.program.expr(expr), Expr::Con(..)))
            {
                locals[base + i] =
                    copy::expr(self.program, expr, &locals[..base + i], &mut scope, None);
            }
        }
        copy::close(self.program, scope, locals[tail])
    }

    fn run_pair(&mut self, site: &Site, locals: &[Atom], scope: &mut Scope) -> Atom {
        let source =
            OriginalCall::mapped(site.source.id, self.program.atoms(site.source.args), locals);
        let mut reader =
            OriginalCall::mapped(site.paired, self.program.atoms(site.left.args), locals);
        if self.length(site.right.id) {
            let ty = self.program.function(site.right.id).result;
            let zero = self.program.intern_number(ty, 0).expect("a natural");
            reader
                .args
                .push(copy::push(self.program, scope, Expr::Static(zero)));
        } else {
            reader.args.extend(
                self.program.atoms(site.right.args)[1..]
                    .iter()
                    .map(|v| locals[v.0.index()]),
            );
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
    ) -> Option<Site> {
        let (first, second, separated) = self.readers(body, base, source.at)?;
        let run_at = if separated {
            if !self.length(second.id) {
                self.total_fold(second.id)?;
            }
            first.at
        } else {
            second.at
        };
        // A literal seed need not be bound until the second read.
        let mut seeds = Vec::new();
        for x in &self.program.atoms(second.args)[1..] {
            let at = x.0.index();
            if at > base + run_at {
                let Expr::Static(value) = self
                    .program
                    .expr(self.program.bindings(body.bindings)[at - base])
                else {
                    return None;
                };
                seeds.push((at, value));
            }
        }
        let (left, right, paired) = [(first, second), (second, first)]
            .into_iter()
            .find_map(|(left, right)| self.pair(left.id, right.id).map(|id| (left, right, id)))?;
        Some(Site {
            source,
            producer,
            left,
            right,
            paired,
            run_at,
            seeds,
        })
    }

    fn readers(&self, body: Body, base: usize, at: usize) -> Option<(Call, Call, bool)> {
        let p = &*self.program;
        let level = base + at;
        let mut first: Option<Call> = None;
        let mut separated = false;
        for (i, &expr) in p
            .bindings(body.bindings)
            .iter()
            .chain([&body.tail])
            .enumerate()
            .skip(at + 1)
        {
            if let Expr::Call(id, args) = p.expr(expr)
                && p.atoms(args).first() == Some(&local(level))
            {
                let reader = Call { at: i, id, args };
                if let Some(a) = first {
                    if p.atoms(args).contains(&local(base + a.at)) {
                        return None;
                    }
                    return Some((a, reader, separated));
                }
                first = Some(reader);
            } else if let Some(a) = first {
                separated |= !matches!(p.expr(expr), Expr::Static(_) | Expr::Con(..))
                    || walk::operands(p, expr).any(|x| x == local(base + a.at));
            } else if walk::nested(p, [expr])
                .any(|e| matches!(p.expr(e),Expr::Call(id,_) if !self.pure[id.index()]))
            {
                return None;
            }
        }
        None
    }

    fn length(&self, id: FnId) -> bool {
        self.recognised.sequences.get(id.index()) == Some(&Some(SequenceOperation::Length))
    }

    fn pair(&mut self, left: FnId, right: FnId) -> Option<FnId> {
        if let Some(&id) = self.paired.get(&(left, right)) {
            return Some(id);
        }
        let first = self.fold(left)?;
        let second = if self.length(right) {
            None
        } else {
            if !matches!(self.program.expr(first.step.item.tail), Expr::Call(..)) {
                return None;
            }
            Some(self.fold(right)?)
        };
        let program = &mut *self.program;
        let mut params = program.params(left).to_vec();
        let offset = params.len();
        let results = [left, right].map(|id| program.function(id).result);
        if second.is_some() {
            params.extend_from_slice(&program.params(right)[1..]);
        } else {
            params.push(results[1]);
        }
        let result = program.declare_type("Together");
        program.define_type(result, &[crate::constructor("Together", &results)]);
        let id = program.declare("together", &params, result);
        self.pure.push(true);
        let pair = Folds {
            id,
            offset,
            left,
            first,
            second,
            right,
        };
        pair.define(program);
        self.consumer(id)?;
        self.paired.insert((left, right), id);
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

fn field(p: &mut Program, scope: &mut Scope, value: Atom, ctor: CtorId, i: usize) -> Atom {
    let expr = projection(p, scope.level, value, ctor, i);
    copy::push(p, scope, expr)
}

struct Folds {
    id: FnId,
    offset: usize,
    left: FnId,
    first: Consumer,
    second: Option<Consumer>,
    right: FnId,
}

impl Folds {
    fn define(&self, p: &mut Program) {
        let params = p.params(self.id);
        let list = crate::sequence::sequence(p, params[0]).expect("a fold reads a sequence");
        let arity = params.len();
        let mut others = vec![local(0)];
        others.extend((self.offset..arity).map(local));
        let empty = self.empty(p, arity, others.clone());
        let item = self.item(p, arity, others);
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
        p.replace_body(self.id, body);
    }

    fn empty(&self, p: &mut Program, arity: usize, others: Vec<Atom>) -> Body {
        let mut scope = Scope::at(arity);
        let first = copy::into(
            p,
            self.first.step.empty,
            (0..self.offset).map(local).collect(),
            &mut scope,
            None,
        );
        let second = self.second.map_or_else(
            || local(self.offset),
            |fold| copy::into(p, fold.step.empty, others, &mut scope, None),
        );
        let ctor = p.ctor_at(p.function(self.id).result, 0);
        let fields = p.terms.store_atoms([first, second].into_iter());
        let value = copy::push(p, &mut scope, Expr::Con(ctor, fields));
        copy::close(p, scope, value)
    }

    fn item(&self, p: &mut Program, arity: usize, mut others: Vec<Atom>) -> Body {
        let mut scope = Scope::at(arity + 2);
        let fields = [local(arity), local(arity + 1)];
        let mut locals: Vec<_> = (0..self.offset).map(local).collect();
        locals.extend(fields);
        let first = self.first.step.item;
        let rest = fields[self.first.step.recursive];
        let value = if let Some(second) = self.second {
            for expr in p.bindings(first.bindings).to_vec() {
                let value = copy::expr(p, expr, &locals, &mut scope, None);
                locals.push(value);
            }
            let Expr::Call(_, next) = p.expr(first.tail) else {
                unreachable!()
            };
            let step = OriginalCall::mapped(self.id, p.atoms(next), &locals);
            others.extend(fields);
            let mut advance = |p: &mut Program, _: &mut Scope, _, expr| {
                if let Expr::Call(id, args) = expr
                    && id == self.right
                    && p.atoms(args)[0] == rest
                {
                    let mut all = step.args.clone();
                    all.extend_from_slice(&p.atoms(args)[1..]);
                    return Expr::Call(self.id, p.terms.store_atoms(all.into_iter()));
                }
                expr
            };
            copy::into(p, second.step.item, others, &mut scope, Some(&mut advance))
        } else {
            self.counted(p, &mut scope, rest, locals)
        };
        copy::close(p, scope, value)
    }

    fn counted(&self, p: &mut Program, scope: &mut Scope, rest: Atom, locals: Vec<Atom>) -> Atom {
        let TypeShape::Natural { push, .. } = crate::type_shape(p, p.function(self.right).result)
        else {
            unreachable!()
        };
        let mut advance = |p: &mut Program, scope: &mut Scope, _, expr| {
            if let Expr::Call(id, args) = expr
                && id == self.left
                && p.atoms(args)[0] == rest
            {
                let mut all = p.atoms(args).to_vec();
                let n = p.terms.store_atoms(std::iter::once(local(self.offset)));
                all.push(copy::push(p, scope, Expr::Con(push, n)));
                return Expr::Call(self.id, p.terms.store_atoms(all.into_iter()));
            }
            expr
        };
        copy::into(p, self.first.step.item, locals, scope, Some(&mut advance))
    }
}
