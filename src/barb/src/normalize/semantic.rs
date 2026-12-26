//! Rewrites that replace an expression by an equal, cheaper one.
use super::{Again, Atom, Called, Expr, FnId, Rewrite, Scope, Step};
use super::{Budget, FoldLimits};
use crate::float::{Float, Format, Operation};
use crate::partial::{self, Input};
use crate::recognised::Meaning;
use crate::sequence::{self, SequenceConstructors as Sequence};
use crate::{
    Body, ConstId, Constant, ConstantView, CtorId, Program, SequenceOperation, TypeShape,
    type_shape, walk,
};

/// Eight steps and a final case, as for a fold over eight elements.
const MAX_CALLS: usize = 9;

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
    pub(super) fn partial(&mut self, called: FnId, args: &[Atom], limit: usize) -> Option<Body> {
        if limit == 0 {
            return None;
        }
        let limit = limit.min(MAX_CALLS);
        let p = &*self.program;
        let body = p.function(called).body()?;
        let input = walk::top_match(p, body)?;
        let subject = input.subject;
        let ty = p.params(called)[subject];
        let root = args[subject];
        let Some(seq) = sequence::sequence(p, ty) else {
            if matches!(type_shape(p, ty), TypeShape::Natural { .. }) {
                return None;
            }
            self.walk_known(called, input, root, limit)?;
            return Some(body);
        };
        let [done, step] = walk::split_arms(p, input.arms, seq.empty, seq.push)?;
        // A fold returns its accumulator. A search may build a result such
        // as Error(Missing), but then we must know the elements to simplify it.
        let returns_arg =
            done.body.bindings.is_empty() && matches!(p.expr(done.body.tail), Expr::Atom(_));
        if !returns_arg && !p.expressions(done.body).all(|id| walk::builds_value(p, id)) {
            return None;
        }
        let length = self.short_list(root, seq, !returns_arg, limit)?;
        let mut charge = self.inlining.as_ref()?.helpers(&self.recognised);
        let fold = Input::Fold(seq.recursive);
        let children = partial::step(p, called, subject, step, fold, |f| {
            charge(f, length.saturating_sub(1))
        })?;
        match children.len() {
            1 => Some(body),
            2 => join_calls(self.program, called, body, args.len(), Some(seq.push)),
            _ => None,
        }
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
                u64::try_from(self.short_list(list, seq, false, MAX_CALLS)?).ok()
            }
            _ => None,
        }
    }

    /// Count the constructed prefix without collecting its elements. A
    /// constant tail must be small enough for `known_fields` to open it.
    fn short_list(
        &self,
        mut list: Atom,
        seq: Sequence,
        require_known: bool,
        limit: usize,
    ) -> Option<usize> {
        for length in 0..limit {
            match self.written_as(list)? {
                Expr::Con(ctor, _) if ctor == seq.empty => return Some(length),
                Expr::Con(ctor, fields) if ctor == seq.push => {
                    let fields = self.program.atoms(fields);
                    let head = fields[1 - seq.recursive];
                    if require_known && self.known(head).is_none() {
                        self.tag(self.wrote(head)?)?;
                    }
                    list = fields[seq.recursive];
                }
                Expr::Static(value) => {
                    let constant = self.program.constant(value);
                    if constant.encoded_len() > super::LONG_REST {
                        return None;
                    }
                    let tail = usize::try_from(packed_length(constant)?).ok()?;
                    let length = length.checked_add(tail)?;
                    return (length < limit).then_some(length);
                }
                _ => return None,
            }
        }
        None
    }

    /// A direct construction can always be opened by the rewriter.
    /// For a constant, avoid assuming that its payload fits the decode budget.
    fn field_tag(&self, field: Atom) -> Option<CtorId> {
        let id = self.wrote(field)?;
        match self.program.expr(id) {
            Expr::Con(ctor, _) => Some(ctor),
            _ => self.tag(id),
        }
    }

    /// Count each use of a shared subtree. Every recursive call must
    /// descend into a field of the matched constructor.
    fn walk_known(
        &mut self,
        called: FnId,
        input: walk::TopMatch,
        root: Atom,
        limit: usize,
    ) -> Option<()> {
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
        let mut charge = self.inlining.as_ref()?.helpers(&self.recognised);
        // Reserve the root. Every subsequent visit copies its helpers.
        let mut left = limit - 1;
        let mut copies = 0;
        while let Some(value) = pending.pop() {
            let ctor = match value {
                Node::Built(tag, _) => tag,
                Node::Known(c) => c.constructor(),
            };
            let arm = *p.arm(input.arms, ctor)?;
            let tag = |at: usize| match value {
                Node::Built(_, fields) => self.field_tag(fields[at]),
                Node::Known(_) => None,
            };
            let tree = Input::Tree(&tag);
            let children =
                partial::step(p, called, input.subject, arm, tree, |f| charge(f, copies))?;
            left = left.checked_sub(children.len())?;
            copies = 1;
            for child in children {
                pending.push(match value {
                    Node::Built(_, fields) => node(self.written_as(*fields.get(child)?)?)?,
                    Node::Known(c) => Node::Known(known_child(c, child, &mut self.budget)?),
                });
            }
        }
        Some(())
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
fn join_calls(
    program: &mut Program,
    called: FnId,
    body: Body,
    base: usize,
    through: Option<CtorId>,
) -> Option<Body> {
    let (on, arms) = program.expr(body.tail).matched()?;
    let level = base + body.bindings.len();
    let mut branches = program.arms(arms).to_vec();
    // Follow the list step and any single-constructor matches inside it.
    let next = match (through, &mut branches[..]) {
        (Some(ctor), arms) => Some(arms.iter_mut().find(|arm| arm.ctor == ctor)?),
        (None, [only]) => Some(only),
        _ => None,
    };
    if let Some(arm) = next {
        let base = level + program.fields(arm.ctor).len();
        arm.body = join_calls(program, called, arm.body, base, None)?;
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
    let at = varying(&a, b, level)?;
    let other = b[at];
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

fn varying(a: &[Atom], b: &[Atom], level: usize) -> Option<usize> {
    // Two arms can use the same level for different values, so an argument
    // bound inside an arm always counts as different.
    let mut changed = (0..a.len()).filter(|&i| a[i] != b[i] || a[i].0.index() >= level);
    let at = changed.next()?;
    changed.next().is_none().then_some(at)
}
