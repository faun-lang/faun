//! Rewrites that replace an expression by an equal, cheaper one.
use super::{Again, Atom, Called, Expr, FnId, Rewrite, Scope, Step};
use super::{Budget, FoldLimits};
use crate::float::{Float, Format, Operation};
use crate::sequence::{self, SequenceConstructors};
use crate::{Body, ConstId, ConstantView, Local, Program, SequenceOperation};

impl Rewrite<'_> {
    /// Reverses a list of at most four constructed elements by building the
    /// result directly. The elements are already evaluated, so effects keep
    /// their order.
    pub(super) fn short_reverse(
        &mut self,
        called: FnId,
        args: &[Atom],
        scope: &mut Scope,
    ) -> Option<Atom> {
        let ty = self.program.params(called)[0];
        let (seq, elements) = self.short_sequence(args[0], ty, 4)?;
        let SequenceConstructors {
            push, recursive, ..
        } = seq;
        let mut result = args[1];
        for element in elements {
            let mut fields = [element; 2];
            fields[recursive] = result;
            let fields = self.store_operands(&fields);
            result = self.push(Expr::Con(push, fields), scope);
        }
        Some(result)
    }

    /// Turns a join with a list of one element into an append, which fusion can
    /// follow.
    ///
    /// Two cases stay as they are, because machine IR handles them as well and
    /// computes the size of a run of joins only once. In one, the second list
    /// is known text. In the other, the second list is built here and the first
    /// was itself computed in this definition.
    pub(super) fn one_joined(
        &mut self,
        called: FnId,
        args: &[Atom],
        scope: &mut Scope,
    ) -> Option<Atom> {
        let list = self.program.params(called)[1];
        let element = match self.known(args[1]) {
            Some(known) => self.only_known(known, list, scope)?,
            None if self.wrote(args[0]).is_some() => return None,
            None => *self.short_sequence(args[1], list, 1)?.1.first()?,
        };
        let seq = sequence::sequence(self.program, list)?;
        let ty = self.program.fields(seq.push)[1 - seq.recursive];
        let append =
            self.recognised
                .sequence_over(self.program, SequenceOperation::Append, &[list, ty])?;
        Some(self.emit(append, &[args[0], element], scope))
    }

    /// Returns the element of a known list of length one, unless the list is
    /// text.
    fn only_known(&mut self, list: ConstId, ty: crate::TypeId, scope: &mut Scope) -> Option<Atom> {
        let recursive = sequence::sequence(self.program, ty)?.recursive;
        let constant = self.program.constant(list);
        let ConstantView::Spine(spine) = constant.view() else {
            return None;
        };
        if spine.length() != 1u8.into() || spine.to_bytes().is_some() {
            return None;
        }
        let mut budget = Budget::new(FoldLimits::default());
        let mut fields = constant.parts(&mut budget).ok()?.fields;
        let element = self
            .program
            .intern_owned(&fields.swap_remove(1 - recursive));
        Some(self.push(Expr::Static(element), scope))
    }

    /// Returns a body to inline for a fold over a list of at most eight
    /// constructed elements. Each inlined step reads one of them, and still
    /// counts towards the usual limits on cost and depth.
    pub(super) fn short_fold(&mut self, called: FnId, args: &[Atom]) -> Option<Body> {
        let body = self.program.function(called).body()?;
        let input = crate::walk::top_match(self.program, body)?;
        let ty = self.program.params(called)[input.subject];
        let (seq, _) = self.short_sequence(args[input.subject], ty, 8)?;
        let [done, step] = crate::walk::split_arms(self.program, input.arms, seq.empty, seq.push)?;
        if !done.body.bindings.is_empty()
            || !matches!(self.program.expr(done.body.tail), Expr::Atom(_))
        {
            return None;
        }
        let rest = args.len() + seq.recursive;
        let mut count = 0;
        for id in crate::walk::within(self.program, step.body) {
            if let Expr::Call(f, operands) = self.program.expr(id)
                && f == called
            {
                if self.program.atoms(operands)[input.subject].0.index() != rest {
                    return None;
                }
                count += 1;
            }
        }
        match count {
            1 => Some(body),
            2 => {
                let mut arms = self.program.arms(input.arms).to_vec();
                let arm = arms.iter_mut().find(|a| a.ctor == step.ctor)?;
                arm.body = join_calls(self.program, called, step.body, args.len() + 2)?;
                let arms = self.program.terms.store_arms(&arms);
                let tail = self
                    .program
                    .terms
                    .push(Expr::Match(Atom(Local::at(input.subject)), arms));
                Some(Body { tail, ..body })
            }
            _ => None,
        }
    }

    fn short_sequence(
        &self,
        mut rest: Atom,
        ty: crate::TypeId,
        limit: usize,
    ) -> Option<(SequenceConstructors, Vec<Atom>)> {
        let seq = sequence::sequence(self.program, ty)?;
        let SequenceConstructors {
            push, recursive, ..
        } = seq;

        let mut elements = Vec::new();
        while !self.empty(rest, ty) {
            if elements.len() == limit {
                return None;
            }
            let Expr::Con(ctor, fields) = self.written_as(rest)? else {
                return None;
            };
            if ctor != push {
                return None;
            }
            let fields = self.program.atoms(fields);
            elements.push(fields[1 - recursive]);
            rest = fields[recursive];
        }
        Some((seq, elements))
    }

    fn float_bits(&self, atom: Atom) -> Option<u64> {
        let value = self.program.constant(self.known(atom)?);
        let value = super::super::single_field_constant(self.program, value);
        match value.view() {
            ConstantView::Natural(n) => n.try_u64().ok(),
            _ => None,
        }
    }

    /// Replaces a multiplication by two with an addition. Both round the same
    /// exact result, and they agree on infinities and on the sign of zero.
    pub(super) fn float_double(&self, site: &Called) -> Option<Step> {
        let (called, args) = site.parts();
        let float = self.recognised.floats[called.index()]?;
        if float.operation != Operation::Mul {
            return None;
        }
        let two = match float.format {
            Format::Binary32 => u64::from(2.0f32.to_bits()),
            Format::Binary64 => 2.0f64.to_bits(),
        };
        let value = if self.float_bits(args[0]) == Some(two) {
            args[1]
        } else if self.float_bits(args[1]) == Some(two) {
            args[0]
        } else {
            return None;
        };
        let add = Float {
            operation: Operation::Add,
            ..float
        };
        let function = self
            .recognised
            .floats
            .iter()
            .enumerate()
            .find_map(|(at, found)| {
                let id = FnId::at(at);
                (*found == Some(add)
                    && self.program.params(id) == self.program.params(called)
                    && self.program.function(id).result == self.program.function(called).result)
                    .then_some(id)
            })?;
        Some(Again(Called(function, vec![value, value])))
    }
}

/// Moves the recursive calls in both arms of a match to one call after it. The
/// match then selects the single argument that differs.
///
/// Inlining a call in both arms would double the remaining work at each level.
/// Only the temporary body for inlining is changed.
fn join_calls(program: &mut Program, called: FnId, body: Body, base: usize) -> Option<Body> {
    let Expr::Match(on, arms) = program.expr(body.tail) else {
        return None;
    };
    let level = base + body.bindings.len();
    let mut branches = program.arms(arms).to_vec();
    if let [only] = &mut branches[..] {
        only.body = join_calls(
            program,
            called,
            only.body,
            level + program.fields(only.ctor).len(),
        )?;
        let arms = program.terms.store_arms(&branches);
        let tail = program.terms.push(Expr::Match(on, arms));
        return Some(Body { tail, ..body });
    }
    let [left, right] = &mut branches[..] else {
        return None;
    };
    let args = |body: Body| match program.expr(body.tail) {
        Expr::Call(f, args) if f == called => Some(program.atoms(args)),
        _ => None,
    };
    let mut a = args(left.body)?.to_vec();
    let b = args(right.body)?;
    let (at, other) = varying(&a, b, level)?;
    left.body.tail = program.terms.push(Expr::Atom(a[at]));
    right.body.tail = program.terms.push(Expr::Atom(other));
    let arms = program.terms.store_arms(&branches);
    let mut bindings = program.bindings(body.bindings).to_vec();
    bindings.push(program.terms.push(Expr::Match(on, arms)));
    a[at] = Atom(Local::at(level));
    let args = program.terms.store_atoms(a.into_iter());
    let tail = program.terms.push(Expr::Call(called, args));
    Some(program.terms.store_body(&bindings, tail))
}

fn varying(a: &[Atom], b: &[Atom], level: usize) -> Option<(usize, Atom)> {
    // Two arms can use the same level for different values, so an argument
    // bound inside an arm always counts as different.
    let mut changed = a
        .iter()
        .zip(b)
        .enumerate()
        .filter(|(_, (x, y))| x != y || x.0.index() >= level);
    let (at, (_, &other)) = changed.next()?;
    if changed.next().is_some() {
        return None;
    }
    Some((at, other))
}
