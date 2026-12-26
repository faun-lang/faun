//! Rewrites that replace an expression by an equal, cheaper one.
use super::{Again, Atom, Called, Expr, FnId, Rewrite, Scope, Step};
use super::{Budget, FoldLimits};
use crate::float::{Float, Format, Operation};
use crate::recognised::Meaning;
use crate::sequence::{self, SequenceConstructors};
use crate::{
    Body, ConstId, ConstantView, CtorId, Local, Program, SequenceOperation, TypeShape, type_shape,
};

/// Eight steps and a final case, as for a fold over eight elements.
const MAX_CALLS: usize = 9;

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

    /// Drive a recursive call while its first match is decided. Each recursive
    /// call must take a field of the subject. Count uses, so sharing a subtree
    /// can't turn nine nodes into exponentially many calls.
    pub(super) fn partial(&mut self, called: FnId, args: &[Atom]) -> Option<Body> {
        let body = self.program.function(called).body()?;
        let input = crate::walk::top_match(self.program, body)?;
        let root = self.written_as(args[input.subject])?;
        // Machine IR can price counted loops after lowering. Keep list builders
        // intact for fusion. A fold returns its accumulator at the empty list.
        match type_shape(self.program, self.program.params(called)[input.subject]) {
            TypeShape::Natural { .. } => return None,
            TypeShape::Sequence { empty, push, .. } => {
                let [done, _] = crate::walk::split_arms(self.program, input.arms, empty, push)?;
                if !done.body.bindings.is_empty()
                    || !matches!(self.program.expr(done.body.tail), Expr::Atom(_))
                {
                    return None;
                }
            }
            _ => {}
        }
        self.walk_known(called, args.len(), input, body, root)
    }

    fn parts(&mut self, value: Expr) -> Option<(CtorId, Vec<Option<Expr>>)> {
        match value {
            Expr::Con(ctor, fields) => Some((
                ctor,
                self.program
                    .atoms(fields)
                    .iter()
                    .map(|&a| self.written_as(a))
                    .collect(),
            )),
            Expr::Static(id) => {
                let constant = self.program.constant(id);
                if constant.encoded_len() > crate::budget::SHARED_ABOVE {
                    return None;
                }
                if let ConstantView::Spine(_) = constant.view()
                    && !self.program.fields(constant.constructor()).is_empty()
                {
                    return None;
                }
                let (ctor, fields) = self.known_fields(id)?;
                Some((
                    ctor,
                    fields.into_iter().map(|v| Some(Expr::Static(v))).collect(),
                ))
            }
            _ => None,
        }
    }

    fn walk_known(
        &mut self,
        called: FnId,
        params: usize,
        input: crate::walk::TopMatch,
        mut body: Body,
        root: Expr,
    ) -> Option<Body> {
        let mut pending = vec![root];
        for round in 0..MAX_CALLS {
            let (ctor, fields) = self.parts(pending.pop()?)?;
            let arm = self
                .program
                .arms(input.arms)
                .iter()
                .find(|a| a.ctor == ctor)?
                .body;
            let mut children = Vec::new();
            for id in crate::walk::within(self.program, arm) {
                if let Expr::Call(f, operands) = self.program.expr(id)
                    && f == called
                {
                    let subject = self.program.atoms(operands)[input.subject];
                    let child = subject.0.index().checked_sub(params)?;
                    children.push(child);
                }
            }
            if let [a, b] = children[..]
                && a == b
            {
                if round == 0 {
                    body.tail = self.join_step(called, input, ctor, params + fields.len())?;
                }
                children.pop();
            }
            for child in children {
                pending.push((*fields.get(child)?)?);
            }
            if pending.is_empty() {
                return Some(body);
            }
        }
        None
    }

    // A fold may choose its accumulator in two arms. Join the calls
    // before expanding, so the rest of the fold appears only once.
    fn join_step(
        &mut self,
        called: FnId,
        input: crate::walk::TopMatch,
        ctor: CtorId,
        base: usize,
    ) -> Option<crate::ExprId> {
        let mut arms = self.program.arms(input.arms).to_vec();
        let step = arms.iter_mut().find(|a| a.ctor == ctor)?;
        step.body = join_calls(self.program, called, step.body, base)?;
        let arms = self.program.terms.store_arms(&arms);
        Some(
            self.program
                .terms
                .push(Expr::Match(Atom(Local::at(input.subject)), arms)),
        )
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
        let float = self.recognised.float(called)?;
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
        let result = |id| self.program.function(id).result;
        let function = (self.recognised)
            .over(
                self.program,
                Meaning::Float(add),
                self.program.params(called),
            )
            .find(|&id| result(id) == result(called))?;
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
