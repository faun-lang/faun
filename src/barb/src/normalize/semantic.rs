//! Rewrites that replace an expression by an equal, cheaper one.
use super::{Again, Atom, Called, Expr, FnId, Rewrite, Scope, Step};
use super::{Budget, FoldLimits};
use crate::float::{Float, Format, Operation};
use crate::partial;
use crate::recognised::Meaning;
use crate::sequence;
use crate::{
    Body, ConstId, Constant, ConstantView, CtorId, Program, SequenceOperation, TypeShape,
    type_shape, walk,
};

/// Eight steps and a final case, as for a fold over eight elements.
const MAX_CALLS: usize = 9;

struct FoldInput {
    length: usize,
    known: bool,
}

fn packed_length(value: Constant<'_>) -> Option<u64> {
    let ConstantView::Spine(spine) = value.view() else {
        return None;
    };
    u64::try_from(spine.length()).ok()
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
        let seq = sequence::sequence(self.program, list)?;
        let element = match self.written_as(args[1])? {
            Expr::Static(id) => self.only_known(id, seq.recursive, scope)?,
            Expr::Con(ctor, fields) if ctor == seq.push && self.wrote(args[0]).is_none() => {
                let fields = self.program.atoms(fields);
                self.empty(fields[seq.recursive], list)
                    .then_some(fields[1 - seq.recursive])?
            }
            _ => return None,
        };
        let ty = self.program.fields(seq.push)[1 - seq.recursive];
        let append =
            self.recognised
                .sequence_over(self.program, SequenceOperation::Append, &[list, ty])?;
        Some(self.emit(append, &[args[0], element], scope))
    }

    /// Returns the element of a known list of length one, unless the list is
    /// text.
    fn only_known(&mut self, list: ConstId, recursive: usize, scope: &mut Scope) -> Option<Atom> {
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
            TypeShape::Sequence {
                empty,
                push,
                recursive,
                ..
            } => {
                let FoldInput { length, known } = self.fold_input(root, empty, push, recursive)?;
                let [done, step] = walk::split_arms(self.program, input.arms, empty, push)?;
                if !self.fold_base(done.body, known) {
                    return None;
                }
                let plan =
                    partial::Step::fold(self.program, called, step, input.subject, recursive)?;
                let copies = std::iter::repeat_n(&plan.helpers, length.saturating_sub(1));
                if !self.fits_walk(called, length + 1, copies.flatten().copied()) {
                    return None;
                }
                match plan.children.len() {
                    1 => {}
                    2 => body.tail = self.join_step(called, input, push, args.len() + 2)?,
                    _ => return None,
                }
            }
            _ => {
                self.walk_known(called, input, root)?;
            }
        }
        Some(body)
    }

    fn fits_walk(&self, called: FnId, calls: usize, copies: impl Iterator<Item = FnId>) -> bool {
        let Some(inlining) = self.inlining.as_ref() else {
            return false;
        };
        inlining.can_unfold(called, self.inline_depth, calls)
            && inlining.fits_helpers(&self.recognised, copies)
    }

    /// A packed list already has a length. For a constructed prefix,
    /// require the whole list to fit the short walk, so a large tail
    /// cannot hide a length overflow when we remove the construction.
    pub(super) fn list_length(&self, list: Atom) -> Option<u64> {
        match self.written_as(list)? {
            Expr::Static(id) => {
                let value = crate::single_field_constant(self.program, self.program.constant(id));
                packed_length(value)
            }
            Expr::Con(ctor, _) => {
                let seq = sequence::sequence(self.program, self.program.ctor(ctor).owner)?;
                let input = self.fold_input(list, seq.empty, seq.push, seq.recursive)?;
                u64::try_from(input.length).ok()
            }
            _ => None,
        }
    }

    /// Count the constructed prefix without collecting its elements. A
    /// constant tail must be small enough for `known_fields` to open it.
    fn fold_input(
        &self,
        mut list: Atom,
        empty: CtorId,
        push: CtorId,
        recursive: usize,
    ) -> Option<FoldInput> {
        let mut known = true;
        for length in 0..MAX_CALLS {
            match self.written_as(list)? {
                Expr::Con(ctor, _) if ctor == empty => return Some(FoldInput { length, known }),
                Expr::Con(ctor, fields) if ctor == push => {
                    let fields = self.program.atoms(fields);
                    let element = fields[1 - recursive];
                    known = known
                        && (self.known(element).is_some()
                            || self.wrote(element).and_then(|id| self.tag(id)).is_some());
                    list = fields[recursive];
                }
                Expr::Static(value) => {
                    let constant = self.program.constant(value);
                    if constant.encoded_len() > super::LONG_REST {
                        return None;
                    }
                    let tail = usize::try_from(packed_length(constant)?).ok()?;
                    let length = length.checked_add(tail)?;
                    return (length < MAX_CALLS).then_some(FoldInput { length, known });
                }
                _ => return None,
            }
        }
        None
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

    /// Count each use of a shared subtree. Every recursive call must
    /// descend into a field of the matched constructor.
    fn walk_known(&mut self, called: FnId, input: walk::TopMatch, root: Atom) -> Option<()> {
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
        let mut calls = 0;
        let mut helpers = vec![];
        while let Some(value) = pending.pop() {
            let ctor = match value {
                Node::Built(tag, _) => tag,
                Node::Known(c) => c.constructor(),
            };
            let arm = *p.arms(input.arms).iter().find(|a| a.ctor == ctor)?;
            // The rewriter selects a match on a known nullary field.
            // Only its selected arm can add recursive calls or helpers.
            let tag = |at: usize| match value {
                Node::Built(_, fields) => self.tag(self.wrote(fields[at])?),
                Node::Known(_) => None,
            };
            let step = partial::Step::tree(p, called, arm, input.subject, tag)?;
            calls += 1;
            if calls + pending.len() + step.children.len() > MAX_CALLS {
                return None;
            }
            if calls > 1 {
                helpers.extend(step.helpers);
            }
            for child in step.children {
                pending.push(match value {
                    Node::Built(_, fields) => node(self.written_as(*fields.get(child)?)?)?,
                    Node::Known(c) => Node::Known(known_child(c, child, &mut self.budget)?),
                });
            }
        }
        self.fits_walk(called, calls, helpers.into_iter())
            .then_some(())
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
        Some(Again(Called::binary(function, value, value)))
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
