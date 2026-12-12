//! Bind type variables and widen result rows.
//!
//! Row unification follows Rémy: shared entries unify and flexible tails absorb
//! the other row's extra entries.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cell::RefCell;

use super::render::{TypeNames, show};
use super::ty::{TagList, Ty, View};
use crate::Symbol;
use crate::diagnostic::counted;

/// Represent a record field as a row entry with one type.
pub(super) type Tag = (Symbol, &'static [Ty]);

pub(super) type Tags = Vec<Tag>;

struct Row<E> {
    entries: E,
    tail: Option<Ty>,
}

impl<E> Row<E> {
    const fn new(entries: E, tail: Option<Ty>) -> Self {
        Self { entries, tail }
    }
}

pub(super) struct Instantiation {
    pub(super) ty: Ty,
    pub(super) replacements: HashMap<u32, Ty>,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum BindingMode {
    #[default]
    Commit,
    Probe,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Variance {
    Covariant,
    Contravariant,
}

impl Variance {
    pub(super) const fn reversed(self) -> Self {
        match self {
            Self::Covariant => Self::Contravariant,
            Self::Contravariant => Self::Covariant,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Former {
    Tags,
    Fields,
}

impl Former {
    pub(super) fn build(self, entries: &[Tag], tail: Option<Ty>) -> Ty {
        match self {
            Self::Tags => Ty::variants(
                entries
                    .iter()
                    .map(|&(name, fields)| (name, fields.to_vec()))
                    .collect(),
                tail,
            ),
            Self::Fields => Ty::record(
                entries
                    .iter()
                    .map(|&(name, fields)| (name, fields[0]))
                    .collect(),
                tail,
            ),
        }
    }
}

pub(super) fn entries(fields: &'static [(Symbol, Ty)]) -> Tags {
    fields
        .iter()
        .map(|(name, ty)| (*name, std::slice::from_ref(ty)))
        .collect()
}

pub(super) fn tags(tags: TagList) -> Tags {
    tags.iter()
        .map(|(name, fields)| (*name, &**fields))
        .collect()
}

#[derive(Clone, Debug)]
pub(super) enum Mismatch {
    Reason(&'static str),
    /// The same tag appears with two arities.
    Fields(usize, usize),
    /// The other row lacks these tags and has no tail that can absorb them.
    NotAmong {
        tags: Vec<Symbol>,
        row: Ty,
    },
}

impl Mismatch {
    pub(super) fn describe(&self, names: &TypeNames<'_>) -> String {
        let symbols = names.symbols;
        match self {
            Self::Reason(reason) => (*reason).to_owned(),
            Self::Fields(one, other) => {
                format!(
                    "a tag has {} in one type and {other} in the other",
                    counted(*one, "field")
                )
            }
            Self::NotAmong { tags: fields, row } if matches!(row.view(), View::Record(..)) => {
                let mut fields = fields.clone();
                fields.sort_by(|a, b| symbols.order(*a, *b));
                let fields: Vec<_> = fields
                    .iter()
                    .map(|field| format!("`{}`", symbols.text(*field)))
                    .collect();
                format!(
                    "`{}` has no field {}",
                    show(*row, names),
                    fields.join(" or ")
                )
            }
            Self::NotAmong { tags, row } => {
                let mut tags = tags.clone();
                tags.sort_by(|a, b| symbols.order(*a, *b));
                let tags: Vec<_> = tags
                    .iter()
                    .map(|tag| format!("`{}`", symbols.spelling(*tag)))
                    .collect();
                format!("`{}` has no tag {}", show(*row, names), tags.join(" or "))
            }
        }
    }

    /// A signature's explicit tail belongs to the caller, so the body cannot
    /// name its tags.
    pub(super) fn written_rest(&self) -> bool {
        let Self::NotAmong { row, .. } = self else {
            return false;
        };
        matches!(row.view(), View::Variants(_, Some(tail))
            if matches!(tail.view(), View::Rigid(rest) if rest & IMPLIED == 0))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Scheme {
    pub(super) variables: Vec<u32>,
    pub(super) ty: Ty,
}

/// A resolved snapshot needs only the next variable IDs to resume inference.
#[derive(Debug, Default)]
pub(super) struct Infer {
    /// Cache resolved links so a chain is walked once.
    links: RefCell<Vec<Option<Ty>>>,
    next_rigid: u32,
    /// Row tails that only callers could fill: each ends a row that some
    /// expression built, so the value has none but the tags already there.
    produced: HashSet<u32>,
    /// Row tails standing for a signature's implied rest in a value the body
    /// built, each with that rest. The body's values hold none of the
    /// caller's tags, so each tail becomes the rest, or closes where the
    /// body needs the row closed and the value is widened where returned.
    body_rests: HashMap<u32, Ty>,
    /// Whether a variable bound now takes a body's rest for an implied one.
    subsuming: bool,
    /// Roll back bindings made during the outermost probe.
    trail: Vec<u32>,
    /// Row tails marked produced or given a body's rest during a probe, so
    /// that ending it forgets them without a walk of every tail ever marked.
    marked: Vec<u32>,
    mode: BindingMode,
}

/// How a value meets the type a result expects.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Subsumption {
    Exact,
    /// Its closed row is rebuilt in the expected one.
    Widened,
    /// Its row has a body's rest, so whether it is widened is known only
    /// once the body is checked.
    Undecided,
}

#[derive(Clone, Copy)]
struct BodyRest {
    tail: u32,
    rest: Ty,
}

/// One side of two rows being unified.
struct Side<'a> {
    entries: &'a [Tag],
    tail: Option<Ty>,
    /// The entries the other row lacks.
    extra: Tags,
}

impl<'a> Side<'a> {
    const fn new(entries: &'a [Tag], tail: Option<Ty>, extra: Tags) -> Self {
        Self {
            entries,
            tail,
            extra,
        }
    }
}

impl Infer {
    /// Run a trial and undo its changes without cloning the unifier.
    pub(super) fn probe<T>(&mut self, trial: impl FnOnce(&mut Self) -> T) -> T {
        let variables = self.links.get_mut().len();
        let (bound, marked, outer) = (self.trail.len(), self.marked.len(), self.mode);
        self.mode = BindingMode::Probe;
        let result = trial(self);
        for id in self.trail.drain(bound..) {
            self.links.get_mut()[index(id)] = None;
        }
        self.links.get_mut().truncate(variables);
        self.forget_marked_since(marked, variables);
        if outer == BindingMode::Commit {
            self.marked.clear();
        }
        self.mode = outer;
        result
    }

    /// A later variable reuses a probe's number, so a tail made in the probe
    /// is no longer produced or a body's rest. The tails made before it stay
    /// marked for an outer probe to forget.
    fn forget_marked_since(&mut self, start: usize, variables: usize) {
        let mut kept = start;
        for at in start..self.marked.len() {
            let id = self.marked[at];
            if index(id) < variables {
                self.marked[kept] = id;
                kept += 1;
            } else {
                self.produced.remove(&id);
                self.body_rests.remove(&id);
            }
        }
        self.marked.truncate(kept);
    }

    fn mark(&mut self, id: u32) {
        if self.mode == BindingMode::Probe {
            self.marked.push(id);
        }
    }

    fn bind(&mut self, id: u32, ty: Ty) {
        if self.mode == BindingMode::Probe {
            self.trail.push(id);
        }
        self.links.get_mut()[index(id)] = Some(ty);
    }

    pub(super) fn fresh(&mut self) -> Ty {
        let links = self.links.get_mut();
        let id = u32::try_from(links.len()).expect("fewer than 2^32 inference variables");
        links.push(None);
        Ty::var(id)
    }

    pub(super) fn fresh_produced(&mut self) -> Ty {
        let tail = self.fresh();
        self.mark_produced(tail);
        tail
    }

    fn mark_produced(&mut self, tail: Ty) {
        if let View::Var(id) = tail.view() {
            self.produced.insert(id);
            self.mark(id);
        }
    }

    pub(super) fn is_produced(&self, tail: u32) -> bool {
        self.produced.contains(&tail)
    }

    pub(super) fn resolve(&self, ty: impl Into<Ty>) -> Ty {
        let ty = ty.into();
        if !ty.flexible() {
            return ty;
        }
        match ty.view() {
            View::Var(id) => {
                let Some(link) = self.links.borrow()[index(id)] else {
                    return ty;
                };
                let resolved = self.resolve(link);
                // Do not cache a link resolved through temporary bindings.
                if self.mode == BindingMode::Commit && resolved != link {
                    self.links.borrow_mut()[index(id)] = Some(resolved);
                }
                resolved
            }
            View::Rigid(_) => ty,
            View::Named(name, arguments) => changed(arguments, |part| self.resolve(part))
                .map_or(ty, |args| Ty::named(name, args)),
            View::Function(parameters, result) => {
                map_function(ty, parameters, result, |part| self.resolve(part))
            }
            // Flatten a linked tail into the row so only an unbound tail can
            // remain.
            View::Variants(tags, tail) => {
                let mut tags: Vec<_> = tags
                    .iter()
                    .map(|(name, fields)| {
                        (
                            *name,
                            fields.iter().map(|field| self.resolve(*field)).collect(),
                        )
                    })
                    .collect();
                let tail = tail.map(|tail| self.resolve(tail));
                let tail = match tail.map(Ty::view) {
                    Some(View::Variants(more, rest)) => {
                        tags.extend(more.iter().map(|(name, fields)| (*name, fields.to_vec())));
                        rest
                    }
                    _ => tail,
                };
                Ty::variants(tags, tail)
            }
            View::Record(fields, tail) => {
                let mut fields: Vec<_> = fields
                    .iter()
                    .map(|(name, field)| (*name, self.resolve(*field)))
                    .collect();
                let tail = tail.map(|tail| self.resolve(tail));
                let tail = match tail.map(Ty::view) {
                    Some(View::Record(more, rest)) => {
                        fields.extend_from_slice(more);
                        rest
                    }
                    _ => tail,
                };
                Ty::record(fields, tail)
            }
            View::Tuple(members) => {
                changed(members, |part| self.resolve(part)).map_or(ty, Ty::tuple)
            }
        }
    }

    pub(super) fn unify(
        &mut self,
        left: impl Into<Ty>,
        right: impl Into<Ty>,
    ) -> Result<(), Mismatch> {
        let (left, right) = (self.resolve(left), self.resolve(right));
        if left == right {
            return Ok(());
        }
        match (left.view(), right.view()) {
            (View::Var(id), _) => self.bind_checked(id, right),
            (_, View::Var(id)) => self.bind_checked(id, left),
            (View::Named(a, aa), View::Named(b, ba)) if a == b && aa.len() == ba.len() => {
                self.unify_all(aa, ba)
            }
            (View::Function(ap, ar), View::Function(bp, br)) if ap.len() == bp.len() => {
                self.unify_all(ap, bp)?;
                self.unify(ar, br)
            }
            (View::Variants(a, at), View::Variants(b, bt)) => {
                self.unify_rows(Former::Tags, Row::new(&tags(a), at), Row::new(&tags(b), bt))
            }
            (View::Record(a, at), View::Record(b, bt)) => self.unify_rows(
                Former::Fields,
                Row::new(&entries(a), at),
                Row::new(&entries(b), bt),
            ),
            (View::Tuple(a), View::Tuple(b)) if a.len() == b.len() => self.unify_all(a, b),
            _ => Err(Mismatch::Reason(INCOMPATIBLE)),
        }
    }

    fn unify_all(&mut self, left: &[Ty], right: &[Ty]) -> Result<(), Mismatch> {
        for (&a, &b) in left.iter().zip(right) {
            self.unify(a, b)?;
        }
        Ok(())
    }

    fn bind_checked(&mut self, id: u32, ty: Ty) -> Result<(), Mismatch> {
        let ty = if self.subsuming {
            self.with_body_rests(ty)
        } else {
            ty
        };
        if contains(ty, id) {
            Err(Mismatch::Reason(CONTAINS_ITSELF))
        } else {
            self.bind(id, ty);
            Ok(())
        }
    }

    /// Check a result and report any widening its value needs.
    ///
    /// For `f : [A] -> [A]`, `f(x) -> x` widens the closed parameter into the
    /// caller's result row. A row this gives the signature's implied rest
    /// takes a body's rest instead, which [`Self::settle_body_rests`]
    /// decides.
    pub(super) fn subsume(
        &mut self,
        actual: impl Into<Ty>,
        expected: impl Into<Ty>,
    ) -> Result<Subsumption, Mismatch> {
        let (rests, outer) = (self.body_rests.len(), self.subsuming);
        self.subsuming = true;
        let widened = self.widens(actual, expected);
        self.subsuming = outer;
        let widened = widened?;
        Ok(if self.body_rests.len() > rests {
            Subsumption::Undecided
        } else if widened {
            Subsumption::Widened
        } else {
            Subsumption::Exact
        })
    }

    /// [`Self::subsume`] with each row's rest decided: whether the value
    /// must be widened.
    pub(super) fn widens(
        &mut self,
        actual: impl Into<Ty>,
        expected: impl Into<Ty>,
    ) -> Result<bool, Mismatch> {
        let actual = self.resolve(actual);
        let expected = self.resolve(expected);
        match (actual.view(), expected.view()) {
            (View::Named(a, aa), View::Named(b, ba)) if a == b && aa.len() == ba.len() => {
                self.subsume_all(aa, ba)
            }
            (View::Tuple(a), View::Tuple(b)) if a.len() == b.len() => self.subsume_all(a, b),
            (View::Record(a, a_tail), View::Record(b, b_tail)) => {
                let mut widened = false;
                for (name, field) in a {
                    if let Some((_, other)) = b.iter().find(|(found, _)| found == name) {
                        widened |= self.widens(*field, *other)?;
                    }
                }
                // Take the expected types for fields already unified.
                let settled: Tags = a
                    .iter()
                    .map(|(name, ty)| {
                        let shared = b.iter().find(|(found, _)| found == name);
                        (*name, std::slice::from_ref(shared.map_or(ty, |(_, ty)| ty)))
                    })
                    .collect();
                self.unify_rows(
                    Former::Fields,
                    Row::new(&settled, a_tail),
                    Row::new(&entries(b), b_tail),
                )?;
                Ok(widened)
            }
            (View::Variants(a, a_tail), View::Variants(b, b_tail)) => {
                self.subsume_rows(Row::new(a, a_tail), Row::new(b, b_tail), expected)
            }
            _ => self.unify(actual, expected).map(|()| false),
        }
    }

    fn subsume_all(&mut self, actual: &[Ty], expected: &[Ty]) -> Result<bool, Mismatch> {
        let mut widened = false;
        for (&a, &b) in actual.iter().zip(expected) {
            widened |= self.widens(a, b)?;
        }
        Ok(widened)
    }

    fn subsume_rows(
        &mut self,
        Row {
            entries: a,
            tail: a_tail,
        }: Row<TagList>,
        Row {
            entries: b,
            tail: b_tail,
        }: Row<TagList>,
        expected: Ty,
    ) -> Result<bool, Mismatch> {
        let mut widened = false;
        for (name, fields) in a {
            if let Some((_, other)) = b.iter().find(|(found, _)| found == name) {
                if fields.len() != other.len() {
                    return Err(Mismatch::Fields(fields.len(), other.len()));
                }
                widened |= self.subsume_all(fields, other)?;
            }
        }
        // Take the expected types for shared tags before comparing row
        // membership.
        let settled =
            |tags: &'static [(Symbol, Box<[Ty]>)], other: &[(Symbol, Box<[Ty]>)]| -> Tags {
                tags.iter()
                    .map(|(name, fields)| {
                        let shared = other.iter().any(|(found, _)| found == name);
                        (*name, if shared { &[][..] } else { &**fields })
                    })
                    .collect()
            };
        let (left, right) = (settled(a, b), settled(b, a));
        let tail = b_tail.map(Ty::view);
        match self.unify_rows(
            Former::Tags,
            Row::new(&left, a_tail),
            Row::new(&right, b_tail),
        ) {
            Ok(()) => Ok(widened),
            Err(_)
                if a_tail.is_none()
                    && matches!(tail, Some(View::Rigid(_)))
                    && a.iter()
                        .all(|(name, _)| b.iter().any(|(found, _)| found == name)) =>
            {
                Ok(true)
            }
            // A flexible join absorbs extra tags and the closed value is
            // rebuilt in the resulting row.
            Err(_) if a_tail.is_none() && matches!(tail, Some(View::Var(_))) => {
                let open = self.fresh();
                self.unify_rows(
                    Former::Tags,
                    Row::new(&left, Some(open)),
                    Row::new(&right, b_tail),
                )?;
                Ok(true)
            }
            Err(_) if a_tail.is_none() && matches!(tail, Some(View::Rigid(_))) => {
                Err(Mismatch::NotAmong {
                    tags: a
                        .iter()
                        .filter(|(name, _)| !b.iter().any(|(found, _)| found == name))
                        .map(|(name, _)| *name)
                        .collect(),
                    row: expected,
                })
            }
            Err(mismatch) => Err(mismatch),
        }
    }

    /// Flexible tails absorb entries from the opposite row. Closed rows and
    /// rigid tails cannot absorb them.
    fn unify_rows(
        &mut self,
        former: Former,
        Row {
            entries: left,
            tail: left_tail,
        }: Row<&[Tag]>,
        Row {
            entries: right,
            tail: right_tail,
        }: Row<&[Tag]>,
    ) -> Result<(), Mismatch> {
        for (name, fields) in left {
            if let Some((_, other)) = right.iter().find(|(found, _)| found == name) {
                if fields.len() != other.len() {
                    return Err(Mismatch::Fields(fields.len(), other.len()));
                }
                self.unify_all(fields, other)?;
            }
        }
        let only = |from: &[Tag], other: &[Tag]| -> Tags {
            from.iter()
                .filter(|(name, _)| !other.iter().any(|(found, _)| found == name))
                .copied()
                .collect()
        };
        let (only_left, only_right) = (only(left, right), only(right, left));
        match (self.body_rest(left_tail), self.body_rest(right_tail)) {
            (None, None) => {}
            (Some(body), _) => {
                let (this, other) = (
                    Side::new(left, left_tail, only_left),
                    Side::new(right, right_tail, only_right),
                );
                return self.unify_body_rest(former, body, &this, &other);
            }
            (None, Some(body)) => {
                let (this, other) = (
                    Side::new(right, right_tail, only_right),
                    Side::new(left, left_tail, only_left),
                );
                return self.unify_body_rest(former, body, &this, &other);
            }
        }
        let not_among = |extra: &Tags, tags: &[Tag], tail: Option<Ty>| Mismatch::NotAmong {
            tags: extra.iter().map(|(name, _)| *name).collect(),
            row: former.build(tags, tail),
        };
        match (left_tail.map(Ty::view), right_tail.map(Ty::view)) {
            (None, None) if only_left.is_empty() && only_right.is_empty() => Ok(()),
            (None, None) if only_left.is_empty() => Err(not_among(&only_right, left, None)),
            (None, None) => Err(not_among(&only_left, right, None)),
            (Some(View::Var(v)), None) => {
                if !only_left.is_empty() {
                    return Err(not_among(&only_left, right, None));
                }
                self.unify(Ty::var(v), former.build(&only_right, None))
            }
            (None, Some(View::Var(v))) => {
                if !only_right.is_empty() {
                    return Err(not_among(&only_right, left, None));
                }
                self.unify(Ty::var(v), former.build(&only_left, None))
            }
            (Some(View::Var(v)), Some(View::Var(w))) => {
                if v == w {
                    return if only_left.is_empty() && only_right.is_empty() {
                        Ok(())
                    } else {
                        Err(Mismatch::Reason(
                            "two rows with the same rest have different entries",
                        ))
                    };
                }
                let rest = if self.is_produced(v) && self.is_produced(w) {
                    self.fresh_produced()
                } else {
                    self.fresh()
                };
                self.unify(Ty::var(v), former.build(&only_right, Some(rest)))?;
                self.unify(Ty::var(w), former.build(&only_left, Some(rest)))
            }
            (Some(View::Var(v)), Some(View::Rigid(_))) => {
                if !only_left.is_empty() {
                    return Err(not_among(&only_left, right, right_tail));
                }
                self.unify(Ty::var(v), former.build(&only_right, right_tail))
            }
            (Some(View::Rigid(_)), Some(View::Var(v))) => {
                if !only_right.is_empty() {
                    return Err(not_among(&only_right, left, left_tail));
                }
                self.unify(Ty::var(v), former.build(&only_left, left_tail))
            }
            (Some(View::Rigid(a)), Some(View::Rigid(b)))
                if a == b && only_left.is_empty() && only_right.is_empty() =>
            {
                Ok(())
            }
            (Some(View::Rigid(_)), Some(View::Rigid(_))) => Err(Mismatch::Reason(OTHER_REST)),
            _ => Err(Mismatch::Reason(
                "the caller chooses what `*` stands for, and the other type has none",
            )),
        }
    }

    fn body_rest(&self, tail: Option<Ty>) -> Option<BodyRest> {
        if self.body_rests.is_empty() {
            return None;
        }
        let View::Var(tail) = tail?.view() else {
            return None;
        };
        let rest = *self.body_rests.get(&tail)?;
        Some(BodyRest { tail, rest })
    }

    pub(super) fn is_body_rest(&self, tail: u32) -> bool {
        self.body_rests.contains_key(&tail)
    }

    /// A body's rest takes no tags: it is the signature's rest or none.
    fn unify_body_rest(
        &mut self,
        former: Former,
        body: BodyRest,
        this: &Side<'_>,
        other: &Side<'_>,
    ) -> Result<(), Mismatch> {
        let not_among = |extra: &Tags, tags: &[Tag], tail: Option<Ty>| Mismatch::NotAmong {
            tags: extra.iter().map(|(name, _)| *name).collect(),
            row: former.build(tags, tail),
        };
        if !other.extra.is_empty() {
            return Err(not_among(&other.extra, this.entries, Some(body.rest)));
        }
        if let Some(that) = self.body_rest(other.tail) {
            if !this.extra.is_empty() {
                return Err(not_among(&this.extra, other.entries, Some(that.rest)));
            }
            if that.tail == body.tail {
                return Ok(());
            }
            if that.rest != body.rest {
                return Err(Mismatch::Reason(OTHER_REST));
            }
            self.bind(body.tail, Ty::var(that.tail));
            return Ok(());
        }
        match other.tail.map(Ty::view) {
            Some(View::Var(open)) => self.unify(
                Ty::var(open),
                former.build(&this.extra, Some(Ty::var(body.tail))),
            ),
            _ if !this.extra.is_empty() => Err(not_among(&this.extra, other.entries, other.tail)),
            None => {
                self.bind(body.tail, former.build(&[], None));
                Ok(())
            }
            Some(_) if other.tail == Some(body.rest) => {
                self.bind(body.tail, body.rest);
                Ok(())
            }
            Some(_) => Err(Mismatch::Reason(OTHER_REST)),
        }
    }

    /// `ty` with each implied rest replaced by a new body's rest.
    fn with_body_rests(&mut self, ty: Ty) -> Ty {
        let mut implied = Vec::new();
        implied_rests(ty, &mut implied);
        if implied.is_empty() {
            return ty;
        }
        let replacements: HashMap<u32, Ty> = implied
            .into_iter()
            .map(|rest| {
                let tail = self.fresh();
                if let View::Var(id) = tail.view() {
                    self.body_rests.insert(id, Ty::rigid(rest));
                    self.mark(id);
                }
                (rest, tail)
            })
            .collect();
        replaced(ty, &|leaf| match leaf.view() {
            View::Rigid(rest) => replacements.get(&rest).copied(),
            _ => None,
        })
    }

    /// Make each body's rest that nothing closed the signature's rest.
    pub(super) fn settle_body_rests(&mut self) {
        for (tail, rest) in std::mem::take(&mut self.body_rests) {
            if let View::Var(open) = self.resolve(Ty::var(tail)).view() {
                self.bind(open, rest);
            }
        }
    }

    pub(super) fn instantiate(&mut self, scheme: &Scheme) -> Ty {
        self.instantiated(scheme).ty
    }

    pub(super) fn instantiated(&mut self, scheme: &Scheme) -> Instantiation {
        let replacements: HashMap<_, _> = scheme
            .variables
            .iter()
            .map(|variable| (*variable, self.fresh()))
            .collect();
        for rest in returned_rests(scheme.ty) {
            if let Some(&tail) = replacements.get(&rest) {
                self.mark_produced(tail);
            }
        }
        Instantiation {
            ty: substitute(scheme.ty, &replacements),
            replacements,
        }
    }

    /// Mark the rigid tail in an output position as implicit so diagnostics can
    /// omit it.
    pub(super) fn skolemize(&mut self, scheme: &Scheme) -> Instantiation {
        let mut implied = Vec::new();
        given_rests(scheme.ty, Variance::Covariant, &mut implied);
        let replacements: HashMap<_, _> = scheme
            .variables
            .iter()
            .map(|variable| {
                let rigid = self.next_rigid;
                self.next_rigid = self
                    .next_rigid
                    .checked_add(1)
                    .filter(|next| *next < IMPLIED)
                    .expect("fewer than 2^31 rigid type variables");
                let marked = if implied.contains(variable) {
                    rigid | IMPLIED
                } else {
                    rigid
                };
                (*variable, Ty::rigid(marked))
            })
            .collect();
        Instantiation {
            ty: substitute(scheme.ty, &replacements),
            replacements,
        }
    }
}

fn index(id: u32) -> usize {
    usize::try_from(id).expect("u32 fits usize")
}

/// Marks a rigid tail that the signature leaves implicit.
pub(super) const IMPLIED: u32 = 1 << 31;

/// Collect tag tails flowing out of a definition. Function parameters reverse
/// variance.
fn given_rests(ty: Ty, variance: Variance, rests: &mut Vec<u32>) {
    if let View::Function(parameters, result) = ty.view() {
        for parameter in parameters {
            given_rests(*parameter, variance.reversed(), rests);
        }
        given_rests(result, variance, rests);
        return;
    }
    if variance == Variance::Covariant
        && let View::Variants(_, Some(tail)) = ty.view()
        && let View::Var(rest) = tail.view()
    {
        rests.push(rest);
    }
    for part in ty.parts() {
        given_rests(part, variance, rests);
    }
}

fn implied_rests(ty: Ty, rests: &mut Vec<u32>) {
    if !ty.has_variables() {
        return;
    }
    match ty.view() {
        View::Rigid(rest) if rest & IMPLIED != 0 && !rests.contains(&rest) => rests.push(rest),
        _ => {
            for part in ty.parts() {
                implied_rests(part, rests);
            }
        }
    }
}

/// Collect the tails of rows a definition returns that its parameters do not
/// share.
fn returned_rests(ty: Ty) -> Vec<u32> {
    let mut rests = Vec::new();
    let (parameters, result) = match ty.view() {
        View::Function(parameters, result) => (parameters, result),
        _ => (&[][..], ty),
    };
    given_rests(result, Variance::Covariant, &mut rests);
    rests.retain(|rest| !parameters.iter().any(|ty| contains(*ty, *rest)));
    rests
}

pub(super) fn contains(ty: impl Into<Ty>, variable: u32) -> bool {
    let ty = ty.into();
    ty.flexible()
        && (ty == Ty::var(variable) || ty.parts().into_iter().any(|ty| contains(ty, variable)))
}

pub(super) fn substitute(ty: impl Into<Ty>, replacements: &HashMap<u32, Ty>) -> Ty {
    let ty = ty.into();
    replaced(ty, &|leaf| match leaf.view() {
        View::Var(id) => replacements.get(&id).copied(),
        _ => None,
    })
}

/// Interned types already own their parts. Copy only when a part changes,
/// visiting each part once even when substitutions allocate fresh variables.
fn changed(types: &[Ty], mut apply: impl FnMut(Ty) -> Ty) -> Option<Vec<Ty>> {
    let mut result = None;
    for (at, &ty) in types.iter().enumerate() {
        let next = apply(ty);
        if next != ty {
            result.get_or_insert_with(|| types.to_vec())[at] = next;
        }
    }
    result
}

fn map_function(ty: Ty, parameters: &[Ty], result: Ty, apply: impl Fn(Ty) -> Ty) -> Ty {
    let args = changed(parameters, &apply);
    let mapped = apply(result);
    if args.is_none() && mapped == result {
        return ty;
    }
    Ty::function(
        args.unwrap_or_else(|| parameters.to_vec()),
        ty.arrow(),
        mapped,
    )
}

pub(super) fn replaced(ty: impl Into<Ty>, leaf: &impl Fn(Ty) -> Option<Ty>) -> Ty {
    let ty = ty.into();
    if !ty.has_variables() {
        return ty;
    }
    let replace = |ty| replaced(ty, leaf);
    match ty.view() {
        View::Var(_) | View::Rigid(_) => leaf(ty).unwrap_or(ty),
        View::Named(name, arguments) => {
            changed(arguments, replace).map_or(ty, |args| Ty::named(name, args))
        }
        View::Function(parameters, result) => map_function(ty, parameters, result, replace),
        View::Variants(tags, tail) => Ty::variants(
            tags.iter()
                .map(|(name, fields)| (*name, fields.iter().copied().map(replace).collect()))
                .collect(),
            tail.map(replace),
        ),
        View::Record(fields, tail) => Ty::record(
            fields
                .iter()
                .map(|(name, ty)| (*name, replaced(*ty, leaf)))
                .collect(),
            tail.map(replace),
        ),
        View::Tuple(members) => changed(members, replace).map_or(ty, Ty::tuple),
    }
}

impl Serialize for Infer {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        debug_assert!(
            self.trail.is_empty() && self.mode == BindingMode::Commit,
            "a snapshot is taken between probes"
        );
        (self.links.borrow().len(), self.next_rigid).serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for Infer {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (variables, next_rigid) = <(usize, u32)>::deserialize(deserializer)?;
        Ok(Self {
            links: RefCell::new(vec![None; variables]),
            next_rigid,
            trail: Vec::new(),
            marked: Vec::new(),
            mode: BindingMode::Commit,
            produced: HashSet::default(),
            body_rests: HashMap::default(),
            subsuming: false,
        })
    }
}

pub(super) fn free_variables(ty: impl Into<Ty>) -> Vec<u32> {
    fn collect(ty: Ty, output: &mut Vec<u32>) {
        if !ty.flexible() {
            return;
        }
        if let View::Var(variable) = ty.view()
            && !output.contains(&variable)
        {
            output.push(variable);
        }
        for part in ty.parts() {
            collect(part, output);
        }
    }
    let mut output = Vec::new();
    collect(ty.into(), &mut output);
    output
}

pub(super) fn free_scheme(scheme: &Scheme) -> HashSet<u32> {
    free_variables(scheme.ty)
        .into_iter()
        .filter(|variable| !scheme.variables.contains(variable))
        .collect()
}

/// Test homeomorphic embedding, caching each pair of subtrees.
pub(super) fn ty_embeds(small: impl Into<Ty>, large: impl Into<Ty>) -> bool {
    TyEmbedding::default().embeds(small.into(), large.into())
}

#[derive(Default)]
struct TyEmbedding {
    known: HashMap<(Ty, Ty), bool>,
}

impl TyEmbedding {
    fn embeds(&mut self, small: Ty, large: Ty) -> bool {
        if let Some(&found) = self.known.get(&(small, large)) {
            return found;
        }
        let found = self.couples(small, large)
            || large
                .parts()
                .into_iter()
                .any(|part| self.embeds(small, part));
        self.known.insert((small, large), found);
        found
    }

    fn all(&mut self, small: &[Ty], large: &[Ty]) -> bool {
        small.len() == large.len() && small.iter().zip(large).all(|(a, b)| self.embeds(*a, *b))
    }

    fn tails(&mut self, small: Option<Ty>, large: Option<Ty>) -> bool {
        match (small, large) {
            (None, None) => true,
            (Some(a), Some(b)) => self.embeds(a, b),
            _ => false,
        }
    }

    fn couples(&mut self, small: Ty, large: Ty) -> bool {
        match (small.view(), large.view()) {
            (View::Var(a), View::Var(b)) | (View::Rigid(a), View::Rigid(b)) => a == b,
            (View::Named(a, xs), View::Named(b, ys)) => a == b && self.all(xs, ys),
            (View::Function(xs, x), View::Function(ys, y)) => self.all(xs, ys) && self.embeds(x, y),
            (View::Tuple(xs), View::Tuple(ys)) => self.all(xs, ys),
            (View::Variants(xs, x), View::Variants(ys, y)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((a, xs), (b, ys))| a == b && self.all(xs, ys))
                    && self.tails(x, y)
            }
            (View::Record(xs, x), View::Record(ys, y)) => {
                xs.len() == ys.len()
                    && xs
                        .iter()
                        .zip(ys)
                        .all(|((a, x), (b, y))| a == b && self.embeds(*x, *y))
                    && self.tails(x, y)
            }
            _ => false,
        }
    }
}

pub(super) const CONTAINS_ITSELF: &str = "the unknown type `_` would contain itself";

pub(super) const INCOMPATIBLE: &str = "incompatible types";

/// Explain why independently quantified rigid tails cannot unify.
pub(super) const OTHER_REST: &str =
    "each `*` in a signature stands for a different rest, which the caller chooses";

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn substitutions_visit_unchanged_and_changed_parts_once_in_order() {
        use crate::ast::Arrow;
        let args = vec![Ty::var(0), Ty::var(1), Ty::var(2)];
        let ty = Ty::function(args.clone(), Arrow::Pure, Ty::var(3));
        let visited = RefCell::new(Vec::new());
        let mapped = replaced(ty, &|leaf| {
            visited.borrow_mut().push(leaf);
            (leaf == Ty::var(1)).then_some(Ty::rigid(5))
        });
        assert_eq!(
            *visited.borrow(),
            [Ty::var(0), Ty::var(1), Ty::var(2), Ty::var(3)]
        );
        assert_eq!(
            mapped,
            Ty::function(
                vec![Ty::var(0), Ty::rigid(5), Ty::var(2)],
                Arrow::Pure,
                Ty::var(3)
            )
        );
        let result_only = replaced(ty, &|leaf| (leaf == Ty::var(3)).then_some(Ty::rigid(6)));
        assert_eq!(result_only, Ty::function(args, Arrow::Pure, Ty::rigid(6)));
    }

    fn produced_id(infer: &mut Infer) -> u32 {
        match infer.fresh_produced().view() {
            View::Var(id) => id,
            _ => unreachable!("a fresh tail is a variable"),
        }
    }

    #[test]
    fn probe_forgets_only_its_own_produced_tails() {
        let mut unifier = Infer::default();
        let before = produced_id(&mut unifier);
        let (outer, nested) = unifier.probe(|trial| {
            let outer = produced_id(trial);
            let nested = trial.probe(produced_id);
            assert!(trial.is_produced(outer));
            assert!(!trial.is_produced(nested));
            (outer, nested)
        });
        assert!(unifier.is_produced(before));
        assert!(!unifier.is_produced(outer));
        assert!(!unifier.is_produced(nested));
    }
}
