//! Storage for expressions, bodies and arms.
//!
//! A range refers to consecutive entries, and an `ExprId` stays valid as
//! entries are added. Replacing the arena makes them all invalid, so `Program`
//! must update the root of each function too. An ID doesn't record which arena
//! it belongs to, and nothing here checks that references and scopes are valid.

use super::places::{PlaceId, Places};
use super::program::Derived;
use super::{Arm, Atom, Body, Expr, ExprId, Range};
use crate::index::{Pool, append_range};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct TermArena {
    exprs: Pool<ExprId, Expr>,
    atoms: Vec<Atom>,
    bindings: Vec<ExprId>,
    arms: Vec<Arm>,
    /// The source location of each expression, if it is known. Expressions past
    /// the end have none, so a program without locations stores nothing.
    placed: Derived<Vec<Option<PlaceId>>>,
    /// The source location of the code being written. New expressions get it
    /// unless they have a location of their own.
    writing: Derived<Option<PlaceId>>,
    places: Derived<Places>,
}

impl TermArena {
    /// Returns an empty arena for a program with these source locations.
    pub(super) fn of(places: Places) -> Self {
        Self {
            places: Derived(places),
            ..Self::default()
        }
    }

    /// Layout specialization rewrites every body, reusing the operand ranges.
    /// Keep the buffers for the new terms and discard their old IDs.
    pub(super) fn clear_bodies(&mut self) {
        self.exprs.clear();
        self.bindings.clear();
        self.arms.clear();
        self.placed.0.clear();
    }

    pub(super) const fn places(&self) -> &Places {
        &self.places.0
    }

    /// Sets the source location of the code written next, inside the current
    /// one. Returns the previous location, which must be passed to
    /// [`Self::resume`] afterwards.
    pub(super) fn write_at(&mut self, place: Option<PlaceId>) -> Option<PlaceId> {
        let outer = self.writing.0;
        self.writing.0 = self.places.0.join(place, outer);
        outer
    }

    /// Clears the source location for the code written next, such as a new
    /// definition. Returns the previous location, which must be passed to
    /// [`Self::resume`] afterwards.
    pub(super) const fn write_anew(&mut self) -> Option<PlaceId> {
        self.writing.0.take()
    }

    pub(super) const fn resume(&mut self, outer: Option<PlaceId>) {
        self.writing.0 = outer;
    }

    /// Returns the source location of `id`. It has none if the pass that wrote
    /// it didn't set one.
    pub(super) fn place(&self, id: ExprId) -> Option<PlaceId> {
        self.placed.0.get(id.index()).copied().flatten()
    }

    pub(super) fn set_place(&mut self, id: ExprId, place: Option<PlaceId>) {
        let placed = &mut self.placed.0;
        if place.is_some() && placed.len() <= id.index() {
            placed.resize(id.index() + 1, None);
        }
        if let Some(known) = placed.get_mut(id.index()) {
            *known = place;
        }
    }

    pub(super) fn place_within(&mut self, body: Body, around: PlaceId) {
        fn push(terms: &TermArena, pending: &mut Vec<ExprId>, body: Body) {
            pending.push(body.tail);
            pending.extend(terms.bindings(body.bindings).iter().rev().copied());
        }
        let mut pending = Vec::with_capacity(body.bindings.len() + 1);
        push(self, &mut pending, body);
        while let Some(id) = pending.pop() {
            let place = self.places.0.join(self.place(id), Some(around));
            self.set_place(id, place);
            if let Expr::Match(_, arms) = self.expr(id) {
                for arm in self.arms(arms).iter().rev() {
                    push(self, &mut pending, arm.body);
                }
            }
        }
    }

    /// Adds an expression that replaces one at the location `place`.
    pub(super) fn push_at(&mut self, expr: Expr, place: Option<PlaceId>) -> ExprId {
        let id = self.exprs.push(expr);
        self.set_place(id, self.places.0.join(place, self.writing.0));
        id
    }

    pub(super) fn expr(&self, id: ExprId) -> Expr {
        self.exprs[id]
    }

    pub(super) const fn exprs_count(&self) -> usize {
        self.exprs.len()
    }

    pub(super) fn write(&mut self, id: ExprId, expr: Expr) {
        self.exprs[id] = expr;
    }

    pub(super) fn atoms(&self, range: Range) -> &[Atom] {
        &self.atoms[range.range()]
    }

    pub(super) fn bindings(&self, range: Range) -> &[ExprId] {
        &self.bindings[range.range()]
    }

    pub(super) fn arms(&self, range: Range) -> &[Arm] {
        &self.arms[range.range()]
    }

    // These return copies, so the caller can change the arena while it goes
    // through a range.
    pub(super) fn binding(&self, at: usize) -> ExprId {
        self.bindings[at]
    }

    pub(super) fn arm(&self, at: usize) -> Arm {
        self.arms[at]
    }

    pub(super) fn push(&mut self, expr: Expr) -> ExprId {
        self.push_at(expr, None)
    }

    /// Stores arguments from an iterator, which saves collecting them first. If
    /// the iterator panics, the entries that it added stay in the arena.
    pub(super) fn store_atoms(&mut self, atoms: impl IntoIterator<Item = Atom>) -> Range {
        let start = self.atoms.len();
        self.atoms.extend(atoms);
        Range::of(start, self.atoms.len() - start)
    }

    /// Append a renamed copy without allocating a temporary argument list.
    pub(super) fn map_atoms(&mut self, source: Range, rename: impl Fn(Atom) -> Atom) -> Range {
        let range = Range::of(self.atoms.len(), source.len());
        self.atoms.reserve(source.len());
        for at in source.range() {
            self.atoms.push(rename(self.atoms[at]));
        }
        range
    }

    pub(super) fn store_body(&mut self, bindings: &[ExprId], tail: ExprId) -> Body {
        self.body_from(bindings.iter().copied(), tail)
    }

    pub(super) fn body_from(
        &mut self,
        bindings: impl Iterator<Item = ExprId>,
        tail: ExprId,
    ) -> Body {
        let start = self.bindings.len();
        self.bindings.extend(bindings);
        Body {
            bindings: Range::of(start, self.bindings.len() - start),
            tail,
        }
    }

    pub(super) fn store_arms(&mut self, arms: &[Arm]) -> Range {
        append_range(&mut self.arms, arms)
    }
}

/// Sets one entry of a run. The first change copies the run, because other
/// bodies may still use the original.
fn replace<T: Copy>(pool: &mut Vec<T>, original: Range, run: &mut Range, at: usize, value: T) {
    if *run == original {
        *run = Range::of(pool.len(), original.len());
        pool.extend_from_within(original.range());
    }
    pool[run.range().start + at] = value;
}

type Edit<'a> = dyn FnMut(&mut TermArena, ExprId) -> Option<Expr> + 'a;

impl TermArena {
    /// Replaces the expressions for which `edit` returns a new one. The levels
    /// of locals don't change. Only the edited expressions and the matches
    /// around them get new IDs.
    pub(super) fn rewrite(&mut self, body: Body, edit: &mut Edit<'_>) -> Body {
        let mut bindings = body.bindings;
        for (at, slot) in body.bindings.range().enumerate() {
            let old = self.binding(slot);
            let new = self.rewrite_expr(old, edit);
            if new != old {
                replace(&mut self.bindings, body.bindings, &mut bindings, at, new);
            }
        }
        Body {
            bindings,
            tail: self.rewrite_expr(body.tail, edit),
        }
    }

    fn rewrite_expr(&mut self, id: ExprId, edit: &mut Edit<'_>) -> ExprId {
        if let Some(expr) = edit(self, id) {
            return self.push_at(expr, self.place(id));
        }
        let Expr::Match(on, arms) = self.expr(id) else {
            return id;
        };
        let mut changed = arms;
        for (at, slot) in arms.range().enumerate() {
            let arm = self.arm(slot);
            let body = self.rewrite(arm.body, edit);
            if body != arm.body {
                replace(&mut self.arms, arms, &mut changed, at, Arm { body, ..arm });
            }
        }
        if changed == arms {
            id
        } else {
            self.push_at(Expr::Match(on, changed), self.place(id))
        }
    }
}

#[test]
fn editing_one_arm_preserves_shared_terms_and_unrelated_ids() {
    use super::CtorId;

    let mut terms = TermArena::default();
    let on = Atom::at(0);
    let same = terms.push(Expr::Atom(on));
    let old = terms.push(Expr::Atom(on));
    let left = terms.store_body(&[same, old, old], same);
    let right = terms.store_body(&[], same);
    let arms = terms.store_arms(&[
        Arm {
            ctor: CtorId::at(0),
            body: left,
        },
        Arm {
            ctor: CtorId::at(1),
            body: right,
        },
    ]);
    let tail = terms.push(Expr::Match(on, arms));
    let body = terms.store_body(&[same], tail);
    let before = terms.exprs_count();
    assert_eq!(terms.rewrite(body, &mut |_, _| None), body);
    assert_eq!(terms.exprs_count(), before);

    let new = terms.rewrite(body, &mut |_, id| {
        (id == old).then_some(Expr::Atom(Atom::at(1)))
    });
    assert_eq!(new.bindings, body.bindings);
    let Expr::Match(_, changed) = terms.expr(new.tail) else {
        panic!("expected a match")
    };
    assert_eq!(terms.arms(changed)[1].body, right);
    let bindings = terms.bindings(terms.arms(changed)[0].body.bindings);
    assert_eq!(bindings[0], same);
    assert_ne!(bindings[1], old);
    assert_ne!(bindings[2], old);
    assert_eq!(terms.bindings(left.bindings), &[same, old, old]);
    assert_eq!(terms.arms(arms)[0].body, left);
}
