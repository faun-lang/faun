//! Rewrites that replace an expression by an equal, cheaper one.
use super::{Again, Atom, Called, Expr, FnId, Rewrite, Scope, Step};
use super::{Budget, FoldLimits};
use crate::float::{Float, Format, Operation};
use crate::recognised::Meaning;
use crate::sequence::{self, SequenceConstructors};
use crate::{
    Body, ConstId, Constant, ConstantView, CtorId, Program, SequenceOperation, TypeShape,
    type_shape, walk,
};

/// Eight steps and a final case, as for a fold over eight elements.
const MAX_CALLS: usize = 9;

struct FoldInput {
    seq: SequenceConstructors,
    length: usize,
    known: bool,
}

fn known_child<'a>(c: Constant<'a>, child: usize, budget: &mut Budget) -> Option<Constant<'a>> {
    if c.encoded_len() > crate::budget::SHARED_ABOVE {
        return None;
    }
    let ConstantView::Constructor(view) = c.view() else {
        return None;
    };
    view.fields_within(budget).ok()?.get(child).copied()
}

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

    /// Unfold a recursive call only if its whole input fits. List walks
    /// have one repeating step, so length suffices even for a packed list.
    pub(super) fn partial(&mut self, called: FnId, args: &[Atom]) -> Option<Body> {
        let mut body = self.program.function(called).body()?;
        let input = walk::top_match(self.program, body)?;
        let ty = self.program.params(called)[input.subject];
        let root = args[input.subject];
        match type_shape(self.program, ty) {
            TypeShape::Natural { .. } => return None,
            TypeShape::Sequence { .. } => {
                let FoldInput { seq, length, known } = self.fold_input(root, ty)?;
                let [done, step] = walk::split_arms(self.program, input.arms, seq.empty, seq.push)?;
                let copies = std::iter::repeat_n(step.body, length.saturating_sub(1));
                if !self.fold_base(done.body, known) || !self.fits_walk(called, length + 1, copies)
                {
                    return None;
                }
                let rest = args.len() + seq.recursive;
                match self.fold_calls(called, step.body, input.subject, rest)? {
                    1 => {}
                    2 => body.tail = self.join_step(called, input, seq.push, args.len() + 2)?,
                    _ => return None,
                }
            }
            _ => {
                let arms = self.walk_known(called, args.len(), input, root)?;
                if !self.fits_walk(called, arms.len(), arms.into_iter().skip(1)) {
                    return None;
                }
            }
        }
        Some(body)
    }

    fn fits_walk(&self, called: FnId, calls: usize, copies: impl Iterator<Item = Body>) -> bool {
        let Some(inlining) = self.inlining.as_ref() else {
            return false;
        };
        inlining.can_unfold(called, self.inline_depth, calls)
            && inlining.fits_helpers(self.program, &self.recognised, copies)
    }

    /// Returns the shape of a short list and whether each element is known.
    /// A constant must also be small enough for `known_fields` to open it.
    fn fold_input(&self, list: Atom, ty: crate::TypeId) -> Option<FoldInput> {
        const LIMIT: usize = MAX_CALLS - 1;
        if let Some(value) = self.known(list) {
            let constant = self.program.constant(value);
            let ConstantView::Spine(spine) = constant.view() else {
                return None;
            };
            let length = usize::try_from(spine.length()).ok()?;
            if constant.encoded_len() > super::LONG_REST || length > LIMIT {
                return None;
            }
            return Some(FoldInput {
                seq: sequence::sequence(self.program, ty)?,
                length,
                known: true,
            });
        }
        let (seq, elements) = self.short_sequence(list, ty, LIMIT)?;
        let length = elements.len();
        let known = elements.into_iter().all(|element| {
            self.known(element).is_some()
                || self.wrote(element).and_then(|id| self.tag(id)).is_some()
        });
        Some(FoldInput { seq, length, known })
    }

    /// A fold returns its accumulator. A search can instead build a result
    /// such as `Error(Missing)`. Expand that case only for known elements,
    /// so tests on each element can simplify.
    fn fold_base(&self, body: Body, known_elements: bool) -> bool {
        if body.bindings.is_empty() && matches!(self.program.expr(body.tail), Expr::Atom(_)) {
            return true;
        }
        known_elements
            && self
                .program
                .expressions(body)
                .all(|id| walk::builds_value(self.program, id))
    }

    /// Every recursive call must consume the tail. If another operation
    /// reads it too, expanding the fold may also expand a walk over each
    /// remaining suffix.
    fn fold_calls(&self, called: FnId, step: Body, subject: usize, rest: usize) -> Option<usize> {
        let mut calls = 0;
        let mut reads = 0;
        for id in walk::within(self.program, step) {
            reads += walk::operands(self.program, id)
                .filter(|a| a.0.index() == rest)
                .count();
            if let Expr::Call(f, operands) = self.program.expr(id)
                && f == called
            {
                if self.program.atoms(operands)[subject].0.index() != rest {
                    return None;
                }
                calls += 1;
            }
        }
        (reads == calls).then_some(calls)
    }

    /// Count each use of a shared subtree. Every recursive call must
    /// descend into a field of the matched constructor.
    fn walk_known(
        &mut self,
        called: FnId,
        params: usize,
        input: walk::TopMatch,
        root: Atom,
    ) -> Option<Vec<Body>> {
        enum Node<'a> {
            Built(CtorId, &'a [Atom]),
            Known(Constant<'a>),
        }

        // Borrow the fields. A rejected walk leaves no decoded constants
        // or new expressions in the program.
        let p = &*self.program;
        let node = |expr| match expr {
            Expr::Con(tag, fields) => Some(Node::Built(tag, p.atoms(fields))),
            Expr::Static(id) => Some(Node::Known(p.constant(id))),
            _ => None,
        };
        let mut pending = vec![node(self.written_as(root)?)?];
        let mut visited = vec![];
        while let Some(value) = pending.pop() {
            let ctor = match value {
                Node::Built(tag, _) => tag,
                Node::Known(c) => c.constructor(),
            };
            let arm = p.arms(input.arms).iter().find(|a| a.ctor == ctor)?.body;
            visited.push(arm);
            for id in walk::within(p, arm) {
                if let Expr::Call(f, operands) = p.expr(id)
                    && f == called
                {
                    if visited.len() + pending.len() >= MAX_CALLS {
                        return None;
                    }
                    let subject = p.atoms(operands)[input.subject];
                    let child = subject.0.index().checked_sub(params)?;
                    pending.push(match value {
                        Node::Built(_, fields) => node(self.written_as(*fields.get(child)?)?)?,
                        Node::Known(c) => Node::Known(known_child(c, child, &mut self.budget)?),
                    });
                }
            }
        }
        Some(visited)
    }

    // A fold may choose its accumulator in two arms. Join the calls
    // before expanding, so the rest of the fold appears only once.
    fn join_step(
        &mut self,
        called: FnId,
        input: walk::TopMatch,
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
                .push(Expr::Match(Atom::at(input.subject), arms)),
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
            let (ctor, fields) = self.written_as(rest)?.construction()?;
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
    let (on, arms) = program.expr(body.tail).matched()?;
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
    a[at] = Atom::at(level);
    let args = program.terms.store_atoms(a);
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
