//! Abstract state and constructor facts shared across numeric walks.

use std::rc::Rc;

use crate::Bounds;
use crate::octagon::{Constraint, Domain, Sign, node};
use crate::packs::PackPosition;

use super::{Thresholds, settle};

/// What holds of every value in scope: each one's bounds, and each pack's
/// domain, kept closed and agreeing with the bounds of the values in it. A
/// pack is shared until an arm changes it, so taking a state into an arm
/// copies only what the arm says something of.
#[derive(Debug)]
pub(super) struct State<D> {
    pub(super) values: Vec<Bounds>,
    /// Where each value is in a pack, where it is in one.
    pub(super) places: Vec<Option<PackPosition>>,
    pub(super) packs: Vec<Rc<D>>,
    /// Which value each place of each pack is, where one in scope is.
    pub(super) members: Vec<Vec<usize>>,
    /// Whether each value is related to nothing yet, but by its bounds.
    pub(super) fresh: Vec<bool>,
    /// The values narrowed since this was last emptied, which what they
    /// were evaluated from may learn from during backward propagation.
    pub(super) narrowed: Vec<usize>,
    /// Constant shifts from local guards, which the order packs project away.
    pub(super) shifts: Vec<Constraint>,
}

impl<D> Clone for State<D> {
    fn clone(&self) -> Self {
        Self {
            values: self.values.clone(),
            places: self.places.clone(),
            packs: self.packs.clone(),
            members: self.members.clone(),
            fresh: self.fresh.clone(),
            narrowed: self.narrowed.clone(),
            shifts: self.shifts.clone(),
        }
    }

    /// A match restores the state before each arm, so this keeps the buffers.
    fn clone_from(&mut self, source: &Self) {
        self.values.clone_from(&source.values);
        self.places.clone_from(&source.places);
        self.packs.clone_from(&source.packs);
        self.members.clone_from(&source.members);
        self.fresh.clone_from(&source.fresh);
        self.narrowed.clone_from(&source.narrowed);
        self.shifts.clone_from(&source.shifts);
    }
}

impl<D: Domain> State<D> {
    /// Narrow each value of `pack` in scope to what its domain says of it.
    /// Answers whether every one can still be something.
    pub(super) fn sync(&mut self, pack: usize) -> bool {
        for at in 0..self.members[pack].len() {
            let level = self.members[pack][at];
            let Some(&stored) = self.values.get(level) else {
                continue;
            };
            if self.places[level] != Some(PackPosition { pack, slot: at }) || stored.is_nothing() {
                continue;
            }
            let narrowed = stored.and(self.packs[pack].bounds(at));
            if narrowed.is_nothing() {
                return false;
            }
            if narrowed != stored {
                self.values[level] = narrowed;
                self.narrowed.push(level);
            }
        }
        true
    }

    pub(super) fn keep_shift(&mut self, constraint: Constraint) {
        let (x, y) = constraint.variables();
        if constraint.bound < -1
            && constraint.from == node(x, Sign::Positive)
            && constraint.to == node(y, Sign::Positive)
            && !self.shifts.contains(&constraint)
        {
            self.shifts.push(constraint);
        }
    }

    pub(super) fn truncate(&mut self, level: usize) {
        self.values.truncate(level);
        self.places.truncate(level);
        self.fresh.truncate(level);
        self.shifts.retain(|shift| {
            let (x, y) = shift.variables();
            x < level && y < level
        });
    }

    /// What either of two states holds, of the values both have.
    pub(super) fn join(&mut self, other: &Self) {
        self.shifts.retain(|shift| other.shifts.contains(shift));
        for (stored, other) in self.values.iter_mut().zip(&other.values) {
            *stored = stored.or(*other);
        }
        for (stored, other) in self.packs.iter_mut().zip(&other.packs) {
            if !Rc::ptr_eq(stored, other) {
                Rc::make_mut(stored).join(other);
            }
        }
    }

    pub(super) fn pack(&mut self, pack: usize) -> &mut D {
        Rc::make_mut(&mut self.packs[pack])
    }
}

/// What is known of what a definition's answer, or a parameter, was built
/// as: nothing yet, a record, or that some way it is made is not seen.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) enum Shape {
    #[default]
    Unseen,
    Seen(Rc<Record>),
    Unknown,
}

impl Shape {
    /// The record, where every way the value is made was seen.
    pub(super) fn record(&self) -> Option<Rc<Record>> {
        match self {
            Self::Seen(record) => Some(Rc::clone(record)),
            Self::Unseen | Self::Unknown => None,
        }
    }

    /// Take in one more way the value is made, `found` (nothing where it is
    /// not seen), widening fields that grow where `widen` says. Answers
    /// whether anything grew.
    pub(super) fn take(&mut self, found: Option<&Rc<Record>>, widen: Option<&Thresholds>) -> bool {
        let next = match (&*self, found) {
            (Self::Unknown, _) => return false,
            (_, None) => Self::Unknown,
            (Self::Unseen, Some(found)) => Self::Seen(Rc::clone(found)),
            (Self::Seen(stored), Some(found)) => Self::Seen(Rc::new(stored.widened(found, widen))),
        };
        let grew = next != *self;
        *self = next;
        grew
    }

    /// Take in every way `other` says the value is made. Answers whether
    /// anything grew.
    pub(super) fn join(&mut self, other: &Self) -> bool {
        match other {
            Self::Unseen => false,
            Self::Seen(record) => self.take(Some(record), None),
            Self::Unknown => self.take(None, None),
        }
    }
}

/// What a value was built as, every way it is made: each constructor, with
/// what each of its fields was built with. A value made some way not seen
/// -- passed in, answered by a call, read out of a field -- has none, and
/// its fields are what was built into their slots anywhere.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Record(Vec<(usize, Vec<Bounds>)>);

impl Record {
    pub(super) const fn empty() -> Self {
        Self(Vec::new())
    }

    pub(super) fn of(ctor: usize, fields: Vec<Bounds>) -> Self {
        Self(vec![(ctor, fields)])
    }

    /// What the value's fields were built with where it is `ctor`; nothing
    /// where it never is.
    pub(super) fn fields(&self, ctor: usize) -> Option<&[Bounds]> {
        self.0
            .iter()
            .find(|&&(constructor, _)| constructor == ctor)
            .map(|(_, fields)| fields.as_slice())
    }

    /// Either this or `other`, each field that grows widened where `widen`
    /// says, as [`settle`] widens a bound.
    fn widened(&self, other: &Self, widen: Option<&Thresholds>) -> Self {
        let mut joined = self.0.clone();
        for (ctor, fields) in &other.0 {
            if let Some((_, stored)) = joined
                .iter_mut()
                .find(|(constructor, _)| constructor == ctor)
            {
                for (stored, &field) in stored.iter_mut().zip(fields) {
                    let mut kept = Some(*stored);
                    settle(&mut kept, field, widen);
                    *stored = kept.unwrap_or(*stored);
                }
            } else {
                joined.push((*ctor, fields.clone()));
            }
        }
        // In order of constructor, so two records of the same are equal.
        joined.sort_unstable_by_key(|&(ctor, _)| ctor);
        Self(joined)
    }

    /// Either this or `other`.
    fn join(&self, other: &Self) -> Self {
        let mut joined = self.0.clone();
        for (ctor, fields) in &other.0 {
            if let Some((_, stored)) = joined
                .iter_mut()
                .find(|(constructor, _)| constructor == ctor)
            {
                for (stored, &field) in stored.iter_mut().zip(fields) {
                    *stored = stored.or(field);
                }
            } else {
                joined.push((*ctor, fields.clone()));
            }
        }
        joined.sort_unstable_by_key(|&(ctor, _)| ctor);
        Self(joined)
    }
}

/// What every arm a match reaches answers was built as, while each says.
pub(super) struct Joined {
    record: Option<Rc<Record>>,
    seen: bool,
}

impl Default for Joined {
    fn default() -> Self {
        Self {
            record: None,
            seen: true,
        }
    }
}

impl Joined {
    /// One more arm, answering what was built as `record`, where it says.
    pub(super) fn take(&mut self, record: Option<Rc<Record>>) {
        match (record, &mut self.record) {
            (Some(built), Some(stored)) => *stored = Rc::new(stored.join(&built)),
            (Some(built), None) if self.seen => self.record = Some(built),
            _ => {
                self.seen = false;
                self.record = None;
            }
        }
    }

    /// What the match answers was built as, given what it answers: nothing
    /// built where no arm is reached.
    pub(super) fn result_shape(self, computed: Option<Bounds>) -> Option<Rc<Record>> {
        if computed.is_none_or(Bounds::is_nothing) {
            Some(Rc::new(Record::empty()))
        } else {
            self.record
        }
    }
}
