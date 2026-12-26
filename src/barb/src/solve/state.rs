//! Abstract state and constructor facts shared across numeric walks.

use std::rc::Rc;

use crate::Bounds;
use crate::domain::{Constraint, Orders};
use crate::numeric::Payload;
use crate::packs::{Layout, PackPosition};

use super::shared::Shared;
use super::{Thresholds, settle};

/// Slots in a pack follow binding order. Sibling arms can reuse the
/// slots they release, but cannot change the places of enclosing values.
#[derive(Clone, Default)]
pub(super) struct Scope {
    places: Vec<Option<PackPosition>>,
    members: Vec<Vec<usize>>,
}

impl Scope {
    pub(super) fn new(layout: &Layout, params: usize) -> Self {
        if layout.sizes.is_empty() {
            return Self::default();
        }
        let mut scope = Self {
            places: Vec::with_capacity(params),
            members: layout
                .sizes
                .iter()
                .map(|&size| Vec::with_capacity(size))
                .collect(),
        };
        for at in 0..params {
            scope.push(layout.place(at));
        }
        scope
    }

    pub(super) fn push(&mut self, place: Option<PackPosition>) {
        if let Some(PackPosition { pack, slot }) = place {
            debug_assert_eq!(self.members[pack].len(), slot);
            self.members[pack].push(self.places.len());
        }
        self.places.push(place);
    }

    pub(super) fn truncate(&mut self, level: usize) {
        if self.members.is_empty() {
            return;
        }
        for position in self.places.drain(level..).rev().flatten() {
            self.members[position.pack].pop();
        }
    }

    pub(super) fn place(&self, level: usize) -> Option<PackPosition> {
        self.places.get(level).copied().flatten()
    }

    pub(super) fn members(&self, pack: usize) -> &[usize] {
        &self.members[pack]
    }
}

/// What a branch proved of field `at` of a value where it is `ctor`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct CaseField {
    pub(super) value: usize,
    pub(super) ctor: usize,
    /// The tag of a value that is `ctor`, where it has others.
    pub(super) tag: Option<u64>,
    pub(super) at: usize,
    pub(super) bounds: Bounds,
}

impl CaseField {
    /// Whether both are of one field.
    pub(super) fn is_with(&self, other: &Self) -> bool {
        (self.value, self.ctor, self.at) == (other.value, other.ctor, other.at)
    }

    /// Whether a value with a tag in `tags` is never this case.
    pub(super) fn is_ruled_out(&self, tags: Bounds) -> bool {
        self.tag
            .is_some_and(|tag| tags.and(Bounds::at(tag)).is_nothing())
    }
}

/// What holds of every value in scope: each one's bounds, and each pack's
/// domain, kept closed and agreeing with the bounds of the values in it. A
/// pack is shared until an arm changes it, so taking a state into an arm
/// copies only what the arm says something of.
#[derive(Debug)]
pub(super) struct State {
    pub(super) values: Shared<Bounds>,
    pub(super) packs: Vec<Rc<Orders>>,
    /// Whether each value is related to nothing yet, but by its bounds.
    pub(super) fresh: Vec<bool>,
    /// The values narrowed since this was last emptied, which what they
    /// were evaluated from may learn from during backward propagation.
    pub(super) narrowed: Vec<usize>,
    /// Constant shifts from local guards, which the order packs project away.
    pub(super) shifts: Vec<Constraint>,
    /// Shared by the states it holds in.
    pub(super) cases: Rc<Vec<CaseField>>,
}

impl Clone for State {
    fn clone(&self) -> Self {
        Self {
            values: self.values.clone(),
            packs: self.packs.clone(),
            fresh: self.fresh.clone(),
            narrowed: self.narrowed.clone(),
            shifts: self.shifts.clone(),
            cases: self.cases.clone(),
        }
    }

    /// A match restores the state before each arm, so this keeps the buffers.
    fn clone_from(&mut self, source: &Self) {
        self.values.clone_from(&source.values);
        self.packs.clone_from(&source.packs);
        self.fresh.clone_from(&source.fresh);
        self.narrowed.clone_from(&source.narrowed);
        self.shifts.clone_from(&source.shifts);
        self.cases.clone_from(&source.cases);
    }
}

impl State {
    /// Narrow each value of `pack` in scope to what its domain has come to
    /// say of it. Answers whether every one can still be something.
    pub(super) fn sync(&mut self, pack: usize, scope: &Scope) -> bool {
        if self.packs[pack].is_settled() {
            return true;
        }
        let members = scope.members(pack);
        for at in self.packs[pack].moved() {
            let Some(&level) = members.get(at) else {
                break;
            };
            let stored = self.values[level];
            if stored.is_nothing() {
                continue;
            }
            let narrowed = stored.and(self.packs[pack].bounds(at));
            if narrowed.is_nothing() {
                return false;
            }
            if narrowed != stored {
                self.values.set(level, narrowed);
                self.narrowed.push(level);
            }
        }
        self.pack(pack).settle();
        true
    }

    pub(super) fn keep_shift(&mut self, constraint: Constraint) {
        if constraint.bound < -1 && !self.shifts.contains(&constraint) {
            self.shifts.push(constraint);
        }
    }

    pub(super) fn keep_case(&mut self, field: CaseField) {
        let cases = Rc::make_mut(&mut self.cases);
        match cases.iter_mut().find(|kept| kept.is_with(&field)) {
            Some(kept) => kept.bounds = kept.bounds.and(field.bounds),
            None => cases.push(field),
        }
    }

    /// `stored`, for field `at` of `value` where it is `ctor`, and what
    /// branches proved of it.
    pub(super) fn case_field(
        &self,
        (value, ctor, at): (usize, usize, usize),
        stored: Bounds,
    ) -> Bounds {
        self.cases
            .iter()
            .find(|kept| (kept.value, kept.ctor, kept.at) == (value, ctor, at))
            .map_or(stored, |kept| stored.and(kept.bounds))
    }

    pub(super) fn truncate(&mut self, level: usize) {
        if self.cases.iter().any(|field| field.value >= level) {
            Rc::make_mut(&mut self.cases).retain(|field| field.value < level);
        }
        self.values.truncate(level);
        self.fresh.truncate(level);
        self.shifts
            .retain(|shift| shift.x < level && shift.y < level);
    }

    /// What either of two states holds, of the values both have.
    pub(super) fn join(&mut self, other: &Self) {
        self.shifts.retain(|shift| other.shifts.contains(shift));
        self.join_cases(other);
        self.values.merge(&other.values, Bounds::or);
        for (stored, other) in self.packs.iter_mut().zip(&other.packs) {
            if !Rc::ptr_eq(stored, other) {
                Rc::make_mut(stored).join(other);
            }
        }
    }

    /// Keep what both states say of a field, and what one says of a case
    /// the other rules out.
    fn join_cases(&mut self, other: &Self) {
        if Rc::ptr_eq(&self.cases, &other.cases) {
            return;
        }
        let kept = |field: &CaseField, of: &Self| {
            if field.is_ruled_out(of.values[field.value]) {
                return Some(*field);
            }
            let same = of.cases.iter().find(|other| other.is_with(field))?;
            Some(CaseField {
                bounds: field.bounds.or(same.bounds),
                ..*field
            })
        };
        let ours = self.cases.iter().filter_map(|field| kept(field, other));
        let mut both: Vec<_> = ours.collect();
        for field in other.cases.iter().filter_map(|field| kept(field, self)) {
            if !both.iter().any(|kept| kept.is_with(&field)) {
                both.push(field);
            }
        }
        self.cases = Rc::new(both);
    }

    pub(super) fn pack(&mut self, pack: usize) -> &mut Orders {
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
            (Self::Seen(stored), Some(found)) if stored == found => return false,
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
pub(super) struct Record {
    cases: Option<Vec<Case>>,
    /// One interval covering every number (or every inner length) in a list.
    /// An empty list contributes NOTHING. An unknown source gives None.
    pub(super) elements: Option<Bounds>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Case {
    payload: Option<Payload>,
    ctor: usize,
    fields: Vec<Bounds>,
    elements: Vec<Option<Bounds>>,
}

impl Record {
    pub(super) const fn empty() -> Self {
        Self {
            cases: Some(Vec::new()),
            elements: None,
        }
    }

    pub(super) fn of(ctor: usize, fields: Vec<Bounds>) -> Self {
        Self::of_fields(ctor, fields, Vec::new())
    }

    pub(super) fn of_fields(
        ctor: usize,
        fields: Vec<Bounds>,
        elements: Vec<Option<Bounds>>,
    ) -> Self {
        Self {
            cases: Some(vec![Case {
                payload: None,
                ctor,
                fields,
                elements,
            }]),
            elements: None,
        }
    }

    pub(super) const fn list(elements: Bounds) -> Self {
        Self {
            cases: None,
            elements: Some(elements),
        }
    }

    pub(super) fn unknown_cases(cases: &[(usize, usize)]) -> Self {
        let cases = cases
            .iter()
            .map(|&(ctor, count)| Case {
                payload: None,
                ctor,
                fields: vec![Bounds::ANY; count],
                elements: Vec::new(),
            })
            .collect();
        Self {
            cases: Some(cases),
            elements: None,
        }
    }

    pub(super) fn narrow_field(&mut self, ctor: usize, at: usize, bounds: Bounds) {
        if let Some(case) = self
            .cases
            .iter_mut()
            .flatten()
            .find(|case| case.ctor == ctor)
        {
            case.fields[at] = case.fields[at].and(bounds);
        }
    }

    /// What the value's fields were built with where it is `ctor`; nothing
    /// where it never is.
    pub(super) fn fields(&self, ctor: usize) -> Option<&[Bounds]> {
        self.case(ctor).map(|case| case.fields.as_slice())
    }

    pub(super) fn set_payload(&mut self, payload: Option<Payload>) {
        if let Some([case]) = self.cases.as_deref_mut() {
            case.payload = payload;
        }
    }

    pub(super) fn unary(&self) -> Option<Payload> {
        let [case] = self.cases.as_deref()? else {
            return None;
        };
        let [field] = case.fields.as_slice() else {
            return None;
        };
        Some(Payload {
            ctor: case.ctor,
            field: *field,
        })
    }

    pub(super) fn payload(&self, ctor: usize) -> Option<Rc<Self>> {
        let Payload { ctor: inner, field } = self.case(ctor)?.payload?;
        Some(Rc::new(Self::of(inner, vec![field])))
    }

    pub(super) fn field_elements(&self, ctor: usize, at: usize) -> Option<Bounds> {
        self.case(ctor)?.elements.get(at).copied().flatten()
    }

    fn case(&self, ctor: usize) -> Option<&Case> {
        self.cases.as_ref()?.iter().find(|case| case.ctor == ctor)
    }

    /// Either this or `other`, each field that grows widened where `widen`
    /// says, as [`settle`] widens a bound.
    fn widened(&self, other: &Self, widen: Option<&Thresholds>) -> Self {
        if self.cases.as_ref().is_some_and(Vec::is_empty) {
            return other.clone();
        }
        if other.cases.as_ref().is_some_and(Vec::is_empty) {
            return self.clone();
        }
        let cases = widen_cases(self.cases.as_ref(), other.cases.as_ref(), widen);
        let elements = widen_elements(self.elements, other.elements, widen);
        Self { cases, elements }
    }

    /// Either this or `other`.
    fn join(&self, other: &Self) -> Self {
        self.widened(other, None)
    }
}

fn widen_cases(
    cases: Option<&Vec<Case>>,
    other: Option<&Vec<Case>>,
    widen: Option<&Thresholds>,
) -> Option<Vec<Case>> {
    let mut joined = cases?.clone();
    for case in other? {
        if let Some(stored) = joined.iter_mut().find(|stored| stored.ctor == case.ctor) {
            stored.widen(case, widen);
        } else {
            joined.push(case.clone());
        }
    }
    // In order of constructor, so two records of the same are equal.
    joined.sort_unstable_by_key(|case| case.ctor);
    Some(joined)
}

impl Case {
    fn widen(&mut self, other: &Self, widen: Option<&Thresholds>) {
        for (stored, &field) in self.fields.iter_mut().zip(&other.fields) {
            let mut kept = Some(*stored);
            settle(&mut kept, field, widen);
            *stored = kept.unwrap_or(*stored);
        }
        self.payload = match (self.payload, other.payload) {
            (Some(a), Some(b)) if a.ctor == b.ctor => {
                widen_elements(Some(a.field), Some(b.field), widen).map(|field| Payload {
                    ctor: a.ctor,
                    field,
                })
            }
            _ => None,
        };
        if other.elements.is_empty() {
            self.elements.clear();
        }
        for (stored, &incoming) in self.elements.iter_mut().zip(&other.elements) {
            *stored = widen_elements(*stored, incoming, widen);
        }
    }
}

fn widen_elements(
    prior: Option<Bounds>,
    incoming: Option<Bounds>,
    widen: Option<&Thresholds>,
) -> Option<Bounds> {
    let mut bounds = Some(prior?);
    settle(&mut bounds, incoming?, widen);
    bounds
}

/// A match keeps a constructor fact only if every returning arm supplies one.
pub(super) struct Joined {
    pub(super) bounds: Bounds,
    record: Option<Rc<Record>>,
}

impl Default for Joined {
    fn default() -> Self {
        Self {
            bounds: Bounds::NOTHING,
            record: None,
        }
    }
}

impl Joined {
    pub(super) fn take(&mut self, bounds: Bounds, record: Option<Rc<Record>>) {
        if !bounds.is_nothing() {
            self.record = if self.bounds.is_nothing() {
                record
            } else {
                self.record
                    .as_ref()
                    .zip(record)
                    .map(|(stored, built)| Rc::new(stored.join(&built)))
            };
        }
        self.bounds = self.bounds.or(bounds);
    }

    pub(super) fn result_shape(self) -> Option<Rc<Record>> {
        if self.bounds.is_nothing() {
            Some(Rc::new(Record::empty()))
        } else {
            self.record
        }
    }
}
