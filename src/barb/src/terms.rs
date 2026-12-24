//! Storage for terms, independent of declarations and rewrite policy.
//!
//! Runs remain contiguous and expressions keep stable IDs while appending.
//! Replacing the arena invalidates those IDs and ranges; Program coordinates
//! replacement with the remapped function roots. IDs remain unbranded, and
//! construction still assumes well-formed references and lexical scopes.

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
    /// Where source wrote each expression, for those it is known of. An
    /// expression past the end has no place, so a program that recorded none
    /// stores none.
    placed: Derived<Vec<Option<PlaceId>>>,
    /// Where source wrote what is being written now: the place of each
    /// expression pushed without one of its own.
    writing: Derived<Option<PlaceId>>,
    places: Derived<Places>,
}

/// How much an arena held: see [`TermArena::rewind`].
#[derive(Clone, Copy)]
pub(super) struct TermMark {
    exprs: usize,
    atoms: usize,
    bindings: usize,
    arms: usize,
}

impl TermArena {
    /// An empty arena for the program whose places are `places`.
    pub(super) fn of(places: Places) -> Self {
        Self {
            places: Derived(places),
            ..Self::default()
        }
    }

    pub(super) const fn places(&self) -> &Places {
        &self.places.0
    }

    pub(super) const fn mark(&self) -> TermMark {
        TermMark {
            exprs: self.exprs.len(),
            atoms: self.atoms.len(),
            bindings: self.bindings.len(),
            arms: self.arms.len(),
        }
    }

    /// Drop every term written since `mark`, which nothing may still name.
    pub(super) fn rewind(&mut self, mark: TermMark) {
        self.exprs.truncate(mark.exprs);
        self.atoms.truncate(mark.atoms);
        self.bindings.truncate(mark.bindings);
        self.arms.truncate(mark.arms);
        self.placed.0.truncate(mark.exprs);
    }

    /// Write what follows in place of what source wrote at `place`, within
    /// whatever was being written. Returns what to pass [`Self::resume`]
    /// afterwards.
    pub(super) fn write_at(&mut self, place: Option<PlaceId>) -> Option<PlaceId> {
        let outer = self.writing.0;
        self.writing.0 = self.places.0.join(place, outer);
        outer
    }

    /// Write what follows in place of nothing source wrote, as a definition
    /// written whole is. Returns what to pass [`Self::resume`] afterwards.
    pub(super) const fn write_anew(&mut self) -> Option<PlaceId> {
        self.writing.0.take()
    }

    pub(super) const fn resume(&mut self, outer: Option<PlaceId>) {
        self.writing.0 = outer;
    }

    /// Where source wrote the expression `id` came from. A pass that writes
    /// an expression without saying so leaves it with none.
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

    /// [`Self::push`], for an expression that stands where one at `place` did.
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

    // Mutating walks copy one stable slot before appending or rewriting.
    pub(super) fn binding(&self, at: usize) -> ExprId {
        self.bindings[at]
    }

    pub(super) fn arm(&self, at: usize) -> Arm {
        self.arms[at]
    }

    pub(super) fn push(&mut self, expr: Expr) -> ExprId {
        self.push_at(expr, None)
    }

    /// Accept copied or mapped arguments without requiring a temporary vector.
    /// Check the run before writing; a panicking iterator is not rolled back.
    pub(super) fn store_atoms(&mut self, atoms: impl ExactSizeIterator<Item = Atom>) -> Range {
        let range = Range::of(self.atoms.len(), atoms.len());
        self.atoms.extend(atoms);
        range
    }

    pub(super) fn store_body(&mut self, bindings: &[ExprId], tail: ExprId) -> Body {
        Body {
            bindings: append_range(&mut self.bindings, bindings),
            tail,
        }
    }

    pub(super) fn store_arms(&mut self, arms: &[Arm]) -> Range {
        append_range(&mut self.arms, arms)
    }
}

/// Copy a run only on its first edit. Other bodies may still refer to the original.
fn replace<T: Copy>(pool: &mut Vec<T>, original: Range, run: &mut Range, at: usize, value: T) {
    if *run == original {
        *run = Range::of(pool.len(), original.len());
        pool.extend_from_within(original.range());
    }
    pool[run.range().start + at] = value;
}

type Edit<'a> = dyn FnMut(&mut TermArena, ExprId) -> Option<Expr> + 'a;

impl TermArena {
    /// Replace expressions without changing local levels. Keep the IDs of
    /// untouched siblings and copy only paths from edits to the root.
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
    use super::{CtorId, Local};

    let mut terms = TermArena::default();
    let on = Atom(Local::at(0));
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
        (id == old).then_some(Expr::Atom(Atom(Local::at(1))))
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
