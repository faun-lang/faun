//! A walk can append a whole segment at a time. Reversing each segment
//! onto the accumulator and reversing once at the end concatenates them
//! in order. Feed each segment to the same fold, carrying its answer
//! across boundaries. This requires the empty arm to return the state
//! unchanged and each step to preserve every other fold argument.

use super::{
    Arm, Atom, Body, Deferred, Expr, FnId, Fusion, Local, OriginalCall, Pair, Producer, Scope, but,
    copy, walk, walked,
};
use crate::Range;

#[derive(Clone, Copy)]
pub(super) struct Segments {
    pub(super) outer: Producer,
    arms: Range,
    step: Arm,
    inner: FnId,
    args: Range,
    producer: Producer,
    prefix: usize,
    forward: bool,
}

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

impl Fusion<'_> {
    pub(super) fn segments(&mut self, id: FnId) -> Option<Segments> {
        if let Some(&known) = self.segments.get(&id) {
            return known;
        }
        // Nested segments can call back into a walk being classified.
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
        let outer = Producer {
            list,
            acc,
            exact: false,
        };
        let size = p.bindings(step.body.bindings).len();
        let (inner, args, producer) = match reverse {
            Some(f) => self.segment(id, f, acc, step)?,
            None => self.forward_segment(id, acc, step)?,
        };
        Some(Segments {
            outer,
            arms,
            step,
            inner,
            args,
            producer,
            forward: reverse.is_none(),
            prefix: size - 1 - usize::from(reverse.is_some()),
        })
    }

    // After fusing a map into a segmented walk the inner producer may
    // append directly to the running output. Only append preserves an
    // existing prefix, even when a prepend would work on an empty seed.
    fn forward_segment(
        &mut self,
        id: FnId,
        acc: usize,
        step: Arm,
    ) -> Option<(FnId, Range, Producer)> {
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
        (self.program.atoms(args)[producer.acc] == local(acc)).then_some((inner, args, producer))
    }

    // A nested walk preserves the incoming prefix only if each level
    // appends. A reversed segment starts afresh and cannot do so.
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

    fn segment(
        &mut self,
        id: FnId,
        reverse: FnId,
        acc: usize,
        step: Arm,
    ) -> Option<(FnId, Range, Producer)> {
        let p = &*self.program;
        let arity = p.params(id).len();
        let base = arity + p.fields(step.ctor).len();
        let body = step.body;
        let [prefix @ .., inner_call, join] = p.bindings(body.bindings) else {
            return None;
        };
        let Expr::Call(f, again) = p.expr(body.tail) else {
            return None;
        };
        let Expr::Call(r, joined) = p.expr(*join) else {
            return None;
        };
        let segment = base + prefix.len();
        if f != id
            || r != reverse
            || p.atoms(joined) != [local(segment), local(acc)]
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
        // A segment may itself concatenate segments. Each level has
        // to start empty or we would discard its prefix.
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
        Some((inner, args, producer))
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

    fn fold_state(&mut self, id: FnId) -> Option<usize> {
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
        let source = OriginalCall::mapped(s.inner, self.program.atoms(s.args), &locals);
        let mut reader = OriginalCall {
            callee: pair.consumer,
            args: pair.c_locals.clone(),
        };
        let combined = self.combine(&source, s.producer, &reader, 0, &mut scope);
        reader.args[state] = combined.emit(self.program, &mut scope);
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
}
