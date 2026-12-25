//! Fuses a fold with a walk that builds its list in segments.
//!
//! The walk either joins each segment to the end of its output, or reverses
//! each one onto an accumulator that it reverses once at the end. The fold runs
//! over each segment in turn, and its state is carried from one to the next. A
//! segment that another walk builds is fused with the fold. One that is already
//! a list is folded as it is.
//!
//! The fold must return its state unchanged for an empty list, and each step
//! must pass on all its other arguments unchanged.

use super::{
    Arm, Atom, Body, Deferred, Expr, ExprId, FnId, Fusion, Local, OriginalCall, Pair, Producer,
    Scope, but, copy, walk, walked,
};
use crate::Range;

#[derive(Clone, Copy)]
pub(super) struct Segments {
    pub(super) outer: Producer,
    arms: Range,
    step: Arm,
    segment: Segment,
    prefix: usize,
    /// Set if the walk keeps what its accumulator starts with, in order.
    forward: bool,
}

#[derive(Clone, Copy)]
enum Segment {
    /// The result of another walk, which is fused with the fold.
    Built {
        inner: FnId,
        args: Range,
        producer: Producer,
    },
    /// A list in this local of the step.
    Held(Atom),
}

/// How a walk adds a segment to its output.
#[derive(Clone, Copy)]
enum Join {
    /// This definition reverses the segment onto the front of the accumulator.
    Reversed(FnId),
    /// The segment is joined after the accumulator.
    Concatenated,
}

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

impl Fusion<'_> {
    pub(super) fn segments(&mut self, id: FnId) -> Option<Segments> {
        if let Some(&known) = self.segments.get(&id) {
            return known;
        }
        // A nested segment can lead back to a walk that is still being
        // classified.
        self.segments.insert(id, None);
        let found = self.find_segments(id);
        self.segments.insert(id, found);
        found
    }

    fn find_segments(&mut self, id: FnId) -> Option<Segments> {
        if !self.takes_part(id) {
            return None;
        }
        let p = &*self.program;

        let walk::TopMatch {
            subject: list,
            arms,
        } = walk::top_match(p, p.function(id).body()?)?;
        let input = walked(p, p.params(id)[list])?;
        let [end, step] = walk::split_arms(p, arms, input.empty, input.push)?;
        let (reverse, acc) = self.segment_end(id, end.body)?;
        if acc == list {
            return None;
        }
        let size = p.bindings(step.body.bindings).len();
        let onto_output = match reverse {
            Some(_) => None,
            None => self.forward_segment(id, acc, step),
        };
        let join = reverse.map_or(Join::Concatenated, Join::Reversed);
        // The last one or two bindings of the step build the segment and join
        // it.
        let (segment, joined) = onto_output
            .map(|segment| (segment, 1))
            .or_else(|| self.segment(id, join, acc, step).map(|s| (s, 2)))
            .or_else(|| Some((self.held(id, join, acc, step)?, 1)))?;
        Some(Segments {
            outer: Producer {
                list,
                acc,
                exact: false,
            },
            arms,
            step,
            segment,
            forward: reverse.is_none(),
            prefix: size - joined,
        })
    }

    // After a map is fused into a segmented walk, the inner producer may append
    // directly to the output. It must append and not prepend, because the
    // output may already contain elements.
    fn forward_segment(&mut self, id: FnId, acc: usize, step: Arm) -> Option<Segment> {
        let p = &*self.program;
        let body = step.body;
        let base = p.params(id).len() + p.fields(step.ctor).len();
        let (&last, prefix) = p.bindings(body.bindings).split_last()?;
        let Expr::Call(inner, args) = p.expr(last) else {
            return None;
        };
        let Expr::Call(f, next) = p.expr(body.tail) else {
            return None;
        };
        let result = base + prefix.len();
        if f != id
            || inner == id
            || p.atoms(next)[acc] != local(result)
            || self.reads(body, acc) != 1
            || self.reads_after(body, base, result) != 1
        {
            return None;
        }
        let producer = self.appending(inner)?;
        (self.program.atoms(args)[producer.acc] == local(acc)).then_some(Segment::Built {
            inner,
            args,
            producer,
        })
    }

    // A nested walk keeps the elements already in the output only if every
    // level appends. A walk that reverses its segments starts from an empty
    // list, so it can't.
    fn appending(&mut self, inner: FnId) -> Option<Producer> {
        let Some(producer) = self.producer(inner) else {
            let nested = self.segments(inner)?;
            return nested.forward.then_some(nested.outer);
        };
        if !producer.exact {
            return None;
        }
        let p = &*self.program;
        let input = walked(p, p.params(inner)[producer.list])?;
        let arms = walk::top_match(p, p.function(inner).body()?)?.arms;
        let [_, item] = walk::split_arms(p, arms, input.empty, input.push)?;
        let Expr::Call(again, tail) = p.expr(item.body.tail) else {
            return None;
        };
        let at = p.atoms(tail).get(producer.acc)?.0.index();
        let push = walk::bound(
            p,
            item.body,
            p.params(inner).len() + p.fields(item.ctor).len(),
            at,
        )?;
        (again == inner && self.appends(push)).then_some(producer)
    }

    fn segment_end(&self, id: FnId, end: Body) -> Option<(Option<FnId>, usize)> {
        let p = &*self.program;
        let arity = p.params(id).len();
        if let Expr::Atom(Atom(acc)) = p.expr(end.tail) {
            return (end.bindings.is_empty() && acc.index() < arity).then_some((None, acc.index()));
        }
        let Expr::Call(reverse, args) = p.expr(end.tail) else {
            return None;
        };
        if !self.reversal(reverse) {
            return None;
        }
        let &[Atom(acc), onto] = p.atoms(args) else {
            return None;
        };
        let acc = acc.index();
        let &[nil] = p.bindings(end.bindings) else {
            return None;
        };
        let output = crate::sequence::sequence(p, p.function(id).result)?;
        if acc >= arity || onto != local(arity) || p.constructor_of(nil) != Some(output.empty) {
            return None;
        }
        Some((Some(reverse), acc))
    }

    fn segment(&mut self, id: FnId, join: Join, acc: usize, step: Arm) -> Option<Segment> {
        let p = &*self.program;
        let arity = p.params(id).len();
        let base = arity + p.fields(step.ctor).len();
        let body = step.body;
        let [prefix @ .., inner_call, joining] = p.bindings(body.bindings) else {
            return None;
        };
        let Expr::Call(f, again) = p.expr(body.tail) else {
            return None;
        };
        let segment = base + prefix.len();
        if f != id
            || !self.joins(*joining, join, acc, segment)
            || p.atoms(again)[acc] != local(segment + 1)
            || self.reads(body, acc) != 1
            || self.reads_after(body, base, segment) != 1
            || self.reads_after(body, base, segment + 1) != 1
        {
            return None;
        }
        let Expr::Call(inner, args) = p.expr(*inner_call) else {
            return None;
        };
        // The segment may itself be joined from segments. Each level must start
        // with an empty list, because fusion drops what it starts with.
        let producer = self
            .producer(inner)
            .or_else(|| self.segments(inner).map(|s| s.outer))?;
        self.empty_seed(
            inner,
            producer,
            body,
            base,
            self.program.atoms(args)[producer.acc],
        )?;
        Some(Segment::Built {
            inner,
            args,
            producer,
        })
    }

    /// Finds a segment that is already a list, such as a stored one or the
    /// result of a match.
    fn held(&self, id: FnId, join: Join, acc: usize, step: Arm) -> Option<Segment> {
        let p = &*self.program;
        let base = p.params(id).len() + p.fields(step.ctor).len();
        let body = step.body;
        let (&joining, prefix) = p.bindings(body.bindings).split_last()?;
        let Expr::Call(_, operands) = p.expr(joining) else {
            return None;
        };
        let Expr::Call(again, next) = p.expr(body.tail) else {
            return None;
        };
        let segment = p.atoms(operands).get(match join {
            Join::Reversed(_) => 0,
            Join::Concatenated => 1,
        })?;
        let joined = base + prefix.len();
        (again == id
            && segment.0.index() != acc
            && self.joins(joining, join, acc, segment.0.index())
            && p.atoms(next)[acc] == local(joined)
            && self.reads(body, acc) == 1
            && self.reads_after(body, base, joined) == 1)
            .then_some(Segment::Held(*segment))
    }

    /// Returns whether `expr` joins the segment at level `segment` to the
    /// accumulator.
    fn joins(&self, expr: ExprId, join: Join, acc: usize, segment: usize) -> bool {
        let Expr::Call(joins, operands) = self.program.expr(expr) else {
            return false;
        };
        let (joins, expected) = match join {
            Join::Reversed(reverse) => (joins == reverse, [segment, acc]),
            Join::Concatenated => (self.concatenates(joins), [acc, segment]),
        };
        joins && self.program.atoms(operands) == expected.map(local)
    }

    pub(super) fn reads_segments(
        &mut self,
        call: &Deferred,
        body: Body,
        base: usize,
        level: usize,
    ) -> bool {
        let Some(s) = self.segments(call.callee) else {
            return false;
        };
        let p = &*self.program;
        if self
            .empty_seed(call.callee, s.outer, body, base, call.written[s.outer.acc])
            .is_none()
            || self.reads_after(body, base, level) != 1
        {
            return false;
        }
        let reader = p.bindings(body.bindings)[level + 1 - base..]
            .iter()
            .chain([&body.tail])
            .find_map(|&e| match p.expr(e) {
                Expr::Call(f, args) if p.atoms(args).first() == Some(&local(level)) => Some(f),
                _ => None,
            });
        reader.is_some_and(|id| self.fold_state(id).is_some())
    }

    pub(super) fn fold_state(&mut self, id: FnId) -> Option<usize> {
        let step = self.fold(id)?.step;
        let p = &*self.program;
        let Expr::Atom(Atom(state)) = p.expr(step.empty.tail) else {
            return None;
        };
        let state = state.index();
        if state == 0
            || state >= p.params(id).len()
            || p.bindings(step.empty.bindings)
                .iter()
                .any(|&e| !matches!(p.expr(e), Expr::Con(..) | Expr::Static(_)))
        {
            return None;
        }
        walk::tails(p, step.item.tail, &mut |e| {
            let Expr::Call(_, args) = p.expr(e) else {
                return false;
            };
            p.atoms(args)
                .iter()
                .enumerate()
                .all(|(i, &a)| i == 0 || i == state || a == local(i))
        })
        .then_some(state)
    }

    pub(super) fn join_segments(&mut self, producer: FnId, pair: &Pair) {
        let s = self.segments[&producer].expect("a segmented producer");
        let state = self.fold_state(pair.consumer).expect("an exhaustive fold");
        let mut arms = self.program.arms(s.arms).to_vec();
        for arm in &mut arms {
            arm.body = if arm.ctor == s.step.ctor {
                self.segment_step(pair, s, state)
            } else {
                let tail = self.program.terms.push(Expr::Atom(pair.c_locals[state]));
                self.program.terms.store_body(&[], tail)
            };
        }
        let arms = self.program.terms.store_arms(&arms);
        let tail = self
            .program
            .terms
            .push(Expr::Match(pair.p_locals[pair.list], arms));
        let body = self.program.terms.store_body(&[], tail);
        self.program.replace_body(pair.id, body);
    }

    fn segment_step(&mut self, pair: &Pair, s: Segments, state: usize) -> Body {
        let body = s.step.body;
        let fields = self.program.fields(s.step.ctor).len();
        let mut scope = Scope::at(pair.arity + fields);
        let mut locals = pair.p_locals.clone();
        locals.extend((pair.arity..scope.level).map(local));
        let bindings = self.program.bindings(body.bindings).to_vec();
        for &e in &bindings[..s.prefix] {
            locals.push(copy::expr(self.program, e, &locals, &mut scope, None));
        }
        let mut reader = OriginalCall {
            callee: pair.consumer,
            args: pair.c_locals.clone(),
        };
        let folded = self.fold_segment(s.segment, &reader, &locals, &mut scope);
        reader.args[state] = folded.emit(self.program, &mut scope);
        let Expr::Call(_, again) = self.program.expr(body.tail) else {
            unreachable!()
        };
        let args = but(self.program.atoms(again), pair.acc)
            .map(|a| locals[a.0.index()])
            .chain(but(&reader.args, 0))
            .collect();
        let result = OriginalCall {
            callee: pair.id,
            args,
        }
        .emit(self.program, &mut scope);
        copy::close(self.program, scope, result)
    }

    fn fold_segment(
        &mut self,
        segment: Segment,
        reader: &OriginalCall,
        locals: &[Atom],
        scope: &mut Scope,
    ) -> OriginalCall {
        match segment {
            Segment::Built {
                inner,
                args,
                producer,
            } => {
                let source = OriginalCall::mapped(inner, self.program.atoms(args), locals);
                self.combine(&source, producer, reader, 0, scope)
            }
            Segment::Held(list) => {
                let mut args = reader.args.clone();
                args[0] = locals[list.0.index()];
                OriginalCall {
                    callee: reader.callee,
                    args,
                }
            }
        }
    }
}
