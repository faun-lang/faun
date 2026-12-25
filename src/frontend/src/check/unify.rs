//! Bind type variables and widen result rows.
//!
//! Row unification follows Rémy: shared entries unify and flexible tails absorb
//! the other row's extra entries.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cell::RefCell;

use super::labels::Labels;
use super::render::{TypeNames, show};
use super::ty::{TagList, Ty, View};
use crate::Symbol;
use crate::diagnostic::Message;
use faun_diagnostics::types::{self, Conflict};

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
    Conflict(Conflict),
    /// The other row lacks these tags and has no tail that can absorb them.
    NotAmong {
        tags: Vec<Symbol>,
        row: Ty,
    },
}

impl Mismatch {
    pub(super) fn message(&self, names: &TypeNames<'_>) -> Message {
        let symbols = names.symbols;
        match self {
            Self::Conflict(conflict) => types::conflict(*conflict),
            Self::NotAmong { tags, row } => {
                let mut tags = tags.clone();
                tags.sort_by(|a, b| symbols.order(*a, *b));
                let row_shown = show(*row, names);
                if matches!(row.view(), View::Record(..)) {
                    let fields: Vec<_> = tags.iter().map(|field| symbols.text(*field)).collect();
                    types::no_field(&row_shown, &fields)
                } else {
                    let tags: Vec<_> = tags.iter().map(|tag| symbols.spelling(*tag)).collect();
                    types::no_tag(&row_shown, &tags)
                }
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
            if matches!(tail.view(), View::Rigid(_)))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(super) struct Scheme {
    pub(super) variables: Vec<u32>,
    pub(super) ty: Ty,
}

/// What each variable is bound to. Those of a library read from a snapshot are
/// generic, so nothing binds them and they have no place here.
#[derive(Debug, Default)]
struct Links {
    generic: usize,
    links: Vec<Option<Ty>>,
}

impl Links {
    const fn len(&self) -> usize {
        self.generic + self.links.len()
    }

    fn get(&self, id: u32) -> Option<Ty> {
        self.links[index(id).checked_sub(self.generic)?]
    }

    fn set(&mut self, id: u32, link: Option<Ty>) {
        self.links[index(id) - self.generic] = link;
    }
}

/// A resolved snapshot needs only the next variable IDs to resume inference.
#[derive(Debug, Default)]
pub(super) struct Infer {
    /// Cache resolved links so a chain is walked once.
    links: RefCell<Links>,
    next_rigid: u32,
    /// Row tails that only callers could fill: each ends a row that some
    /// expression built, so the value has none but the tags already there.
    produced: HashSet<u32>,
    /// Roll back bindings made during the outermost probe.
    trail: Vec<u32>,
    /// Row tails marked produced during a probe, so
    /// that ending it forgets them without a walk of every tail ever marked.
    marked: Vec<u32>,
    mode: BindingMode,
    pub(super) labels: Option<Box<Labels>>,
}

impl Infer {
    /// Run a trial and undo its changes without cloning the unifier.
    pub(super) fn probe<T>(&mut self, trial: impl FnOnce(&mut Self) -> T) -> T {
        let variables = self.links.get_mut().len();
        let (bound, marked, outer) = (self.trail.len(), self.marked.len(), self.mode);
        let merged = self.labels.as_ref().map(|labels| labels.merged.len());
        self.mode = BindingMode::Probe;
        let result = trial(self);
        for id in self.trail.drain(bound..) {
            self.links.get_mut().set(id, None);
        }
        let links = self.links.get_mut();
        links.links.truncate(variables - links.generic);
        self.forget_marked_since(marked, variables);
        if let (Some(labels), Some(merged)) = (&mut self.labels, merged) {
            labels.merged.truncate(merged);
        }
        if outer == BindingMode::Commit {
            self.marked.clear();
        }
        self.mode = outer;
        result
    }

    /// A later variable reuses a probe's number, so a tail made in the probe
    /// is no longer produced. The tails made before it stay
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
        self.links.get_mut().set(id, Some(ty));
    }

    pub(super) fn fresh(&mut self) -> Ty {
        let links = self.links.get_mut();
        let id = u32::try_from(links.len()).expect("fewer than 2^32 inference variables");
        links.links.push(None);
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
                let Some(link) = self.links.borrow().get(id) else {
                    return ty;
                };
                let resolved = self.resolve(link);
                // Do not cache a link resolved through temporary bindings.
                if self.mode == BindingMode::Commit && resolved != link {
                    self.links.borrow_mut().set(id, Some(resolved));
                }
                resolved
            }
            View::Rigid(_) => ty,
            View::Named(name, arguments) => {
                let resolved = self.resolve_all(arguments);
                resolved.map_or(ty, |resolved| Ty::named(name, resolved))
            }
            View::Function(parameters, result) => {
                let resolved = self.resolve_all(parameters);
                let resolved_result = self.resolve(result);
                if resolved.is_none() && resolved_result == result {
                    return ty;
                }
                let resolved = resolved.unwrap_or_else(|| parameters.to_vec());
                Ty::function(resolved, ty.arrow(), resolved_result)
            }
            // Flatten a linked tail into the row so only an unbound tail can
            // remain.
            View::Variants(tags, tail) => {
                let resolved_tail = tail.map(|tail| self.resolve(tail));
                let resolved = tags.iter().map(|(_, fields)| self.resolve_all(fields));
                let resolved: Vec<_> = resolved.collect();
                if resolved_tail == tail && resolved.iter().all(Option::is_none) {
                    return ty;
                }
                let mut tags: Vec<_> = tags
                    .iter()
                    .zip(resolved)
                    .map(|((name, fields), resolved)| {
                        (*name, resolved.unwrap_or_else(|| fields.to_vec()))
                    })
                    .collect();
                let tail = match resolved_tail.map(Ty::view) {
                    Some(View::Variants(more, rest)) => {
                        tags.extend(more.iter().map(|(name, fields)| (*name, fields.to_vec())));
                        rest
                    }
                    _ => resolved_tail,
                };
                Ty::variants(tags, tail)
            }
            View::Record(fields, tail) => {
                let resolved_tail = tail.map(|tail| self.resolve(tail));
                let resolved = fields
                    .iter()
                    .map(|(name, field)| (*name, self.resolve(*field)));
                let resolved: Vec<_> = resolved.collect();
                if resolved_tail == tail && resolved == fields {
                    return ty;
                }
                let mut fields = resolved;
                let tail = match resolved_tail.map(Ty::view) {
                    Some(View::Record(more, rest)) => {
                        fields.extend_from_slice(more);
                        rest
                    }
                    _ => resolved_tail,
                };
                Ty::record(fields, tail)
            }
            View::Tuple(members) => self.resolve_all(members).map_or(ty, Ty::tuple),
        }
    }

    /// The types resolved, unless they all are already.
    fn resolve_all(&self, types: &[Ty]) -> Option<Vec<Ty>> {
        let mut resolved: Option<Vec<Ty>> = None;
        for (at, &old) in types.iter().enumerate() {
            let new = self.resolve(old);
            if new != old && resolved.is_none() {
                let mut before = Vec::with_capacity(types.len());
                before.extend_from_slice(&types[..at]);
                resolved = Some(before);
            }
            if let Some(resolved) = &mut resolved {
                resolved.push(new);
            }
        }
        resolved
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
            _ if self.merge_labels(left, right) => Ok(()),
            _ => Err(Mismatch::Conflict(Conflict::Incompatible)),
        }
    }

    fn unify_all(&mut self, left: &[Ty], right: &[Ty]) -> Result<(), Mismatch> {
        for (&a, &b) in left.iter().zip(right) {
            self.unify(a, b)?;
        }
        Ok(())
    }

    fn bind_checked(&mut self, id: u32, ty: Ty) -> Result<(), Mismatch> {
        if contains(ty, id) {
            Err(Mismatch::Conflict(Conflict::ContainsItself))
        } else {
            self.bind(id, ty);
            Ok(())
        }
    }

    /// Check a value answered where `expected` is: its closed rows may hold
    /// fewer tags, and specialization rebuilds them in the expected ones.
    /// For `f : [A] -> [A, B]`, `f(x) -> x` answers the closed parameter
    /// in the written result row.
    pub(super) fn subsume(
        &mut self,
        actual: impl Into<Ty>,
        expected: impl Into<Ty>,
    ) -> Result<(), Mismatch> {
        let actual = self.resolve(actual);
        let expected = self.resolve(expected);
        match (actual.view(), expected.view()) {
            (View::Named(a, aa), View::Named(b, ba)) if a == b && aa.len() == ba.len() => {
                self.subsume_all(aa, ba)
            }
            (View::Tuple(a), View::Tuple(b)) if a.len() == b.len() => self.subsume_all(a, b),
            (View::Record(a, a_tail), View::Record(b, b_tail)) => {
                for (name, field) in a {
                    if let Some((_, other)) = b.iter().find(|(found, _)| found == name) {
                        self.subsume(*field, *other)?;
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
                )
            }
            (View::Variants(a, a_tail), View::Variants(b, b_tail)) => {
                self.subsume_rows(Row::new(a, a_tail), Row::new(b, b_tail), expected)
            }
            _ => self.unify(actual, expected),
        }
    }

    fn subsume_all(&mut self, actual: &[Ty], expected: &[Ty]) -> Result<(), Mismatch> {
        for (&a, &b) in actual.iter().zip(expected) {
            self.subsume(a, b)?;
        }
        Ok(())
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
    ) -> Result<(), Mismatch> {
        for (name, fields) in a {
            if let Some((_, other)) = b.iter().find(|(found, _)| found == name) {
                if fields.len() != other.len() {
                    return Err(Mismatch::Conflict(Conflict::TagFields(
                        fields.len(),
                        other.len(),
                    )));
                }
                self.subsume_all(fields, other)?;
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
            Ok(()) => Ok(()),
            Err(_)
                if a_tail.is_none()
                    && matches!(tail, None | Some(View::Rigid(_)))
                    && a.iter()
                        .all(|(name, _)| b.iter().any(|(found, _)| found == name)) =>
            {
                Ok(())
            }
            // A flexible join absorbs extra tags and the closed value is
            // rebuilt in the resulting row.
            Err(_) if a_tail.is_none() && matches!(tail, Some(View::Var(_))) => {
                let open = self.fresh();
                self.unify_rows(
                    Former::Tags,
                    Row::new(&left, Some(open)),
                    Row::new(&right, b_tail),
                )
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
                    return Err(Mismatch::Conflict(Conflict::TagFields(
                        fields.len(),
                        other.len(),
                    )));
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
                        Err(Mismatch::Conflict(Conflict::SameRest))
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
            (Some(View::Rigid(_)), Some(View::Rigid(_))) => {
                Err(Mismatch::Conflict(Conflict::OtherRest))
            }
            _ => Err(Mismatch::Conflict(Conflict::NoRest)),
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

    const fn new_rigid(&mut self) -> u32 {
        let rigid = self.next_rigid;
        self.next_rigid = self
            .next_rigid
            .checked_add(1)
            .expect("fewer than 2^32 rigid type variables");
        rigid
    }

    /// `ty` with each row's `*` made a rigid rest of its own, which the body
    /// cannot join with another or fill, with the rests made.
    pub(super) fn rigid_rests(&mut self, ty: Ty) -> (Ty, Vec<u32>) {
        let mut tails = Vec::new();
        row_tails(ty, &mut tails);
        let mut rests = Vec::with_capacity(tails.len());
        let mut replacements = HashMap::default();
        for tail in tails {
            let rest = self.new_rigid();
            rests.push(rest);
            replacements.insert(tail, Ty::rigid(rest));
        }
        (substitute(ty, &replacements), rests)
    }

    /// Each of the scheme's variables made rigid, as the body sees them.
    pub(super) fn skolemize(&mut self, scheme: &Scheme) -> Instantiation {
        let replacements: HashMap<_, _> = scheme
            .variables
            .iter()
            .map(|variable| (*variable, Ty::rigid(self.new_rigid())))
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

/// Collect the tails of the tag rows in a result.
fn given_rests(ty: Ty, rests: &mut Vec<u32>) {
    if let View::Variants(_, Some(tail)) = ty.view()
        && let View::Var(rest) = tail.view()
    {
        rests.push(rest);
    }
    for part in ty.parts() {
        given_rests(part, rests);
    }
}

/// Collect the variables that end rows.
fn row_tails(ty: Ty, tails: &mut Vec<u32>) {
    if let View::Variants(_, Some(tail)) | View::Record(_, Some(tail)) = ty.view()
        && let View::Var(tail) = tail.view()
        && !tails.contains(&tail)
    {
        tails.push(tail);
    }
    for part in ty.parts() {
        row_tails(part, tails);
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
    given_rests(result, &mut rests);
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

pub(super) fn replaced(ty: impl Into<Ty>, leaf: &impl Fn(Ty) -> Option<Ty>) -> Ty {
    let ty = ty.into();
    if !ty.has_variables() {
        return ty;
    }
    let all = |types: &[Ty]| -> Vec<Ty> { types.iter().map(|ty| replaced(*ty, leaf)).collect() };
    match ty.view() {
        View::Var(_) | View::Rigid(_) => leaf(ty).unwrap_or(ty),
        View::Named(name, arguments) => Ty::named(name, all(arguments)),
        View::Function(parameters, result) => {
            Ty::function(all(parameters), ty.arrow(), replaced(result, leaf))
        }
        View::Variants(tags, tail) => Ty::variants(
            tags.iter()
                .map(|(name, fields)| (*name, all(fields)))
                .collect(),
            tail.map(|tail| replaced(tail, leaf)),
        ),
        View::Record(fields, tail) => Ty::record(
            fields
                .iter()
                .map(|(name, ty)| (*name, replaced(*ty, leaf)))
                .collect(),
            tail.map(|tail| replaced(tail, leaf)),
        ),
        View::Tuple(members) => Ty::tuple(all(members)),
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
        let (generic, next_rigid) = <(usize, u32)>::deserialize(deserializer)?;
        Ok(Self {
            links: RefCell::new(Links {
                generic,
                links: Vec::new(),
            }),
            next_rigid,
            trail: Vec::new(),
            marked: Vec::new(),
            mode: BindingMode::Commit,
            labels: None,
            produced: HashSet::default(),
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

/// Test homeomorphic embedding, caching each pair of subtrees. No type embeds
/// in a smaller one.
pub(super) fn ty_embeds(small: impl Into<Ty>, large: impl Into<Ty>) -> bool {
    TyEmbedding::default().embeds(small.into(), large.into())
}

#[derive(Default)]
struct TyEmbedding {
    known: HashMap<(Ty, Ty), bool>,
}

impl TyEmbedding {
    fn embeds(&mut self, small: Ty, large: Ty) -> bool {
        if small.size() > large.size() {
            return false;
        }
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

#[cfg(test)]
mod tests {
    use super::*;

    fn produced_id(infer: &mut Infer) -> u32 {
        match infer.fresh_produced().view() {
            View::Var(id) => id,
            _ => unreachable!("a fresh tail is a variable"),
        }
    }

    /// A derived method is required of each type within a nested one in turn.
    #[test]
    fn a_larger_type_is_not_compared_with_those_within_it() {
        let name = crate::Symbols::default().intern("List");
        let mut nested = vec![Ty::tuple(Vec::new())];
        for depth in 0..50 {
            nested.push(Ty::named(name, vec![nested[depth]]));
        }
        let mut embedding = TyEmbedding::default();
        assert!(!embedding.embeds(nested[50], nested[49]));
        assert!(embedding.known.is_empty());
        assert!(embedding.embeds(nested[49], nested[50]));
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
