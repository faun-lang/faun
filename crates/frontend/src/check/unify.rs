//! The unifier that binds a type's variables.
//!
//! [`Infer`] holds what each variable is bound to; unification binds them,
//! and subsumption lets a closed tag row stand where a wider one is
//! wanted. Rows unify as Rémy's: shared entries unify, and an open side's
//! tail takes what only the other holds.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cell::RefCell;

use super::ty::{TagList, Ty, View};
use crate::{Symbol, Symbols};

/// A tag of a row, with its fields; or a record's field, as a one-type
/// tag, where a row unification treats both alike.
pub(super) type Tag = (Symbol, &'static [Ty]);

/// The tags of a row, each with its fields.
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

/// Which kind of row a row unification builds: a tag row, whose entries
/// are tags and their fields, or a record, whose entries are fields each
/// held as a one-type entry.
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

/// A record's fields as row entries.
pub(super) fn entries(fields: &'static [(Symbol, Ty)]) -> Tags {
    fields
        .iter()
        .map(|(name, ty)| (*name, std::slice::from_ref(ty)))
        .collect()
}

/// A tag row's tags as row entries.
pub(super) fn tags(tags: TagList) -> Tags {
    tags.iter()
        .map(|(name, fields)| (*name, &**fields))
        .collect()
}

/// Why two types do not unify.
#[derive(Clone, Debug)]
pub(super) enum Mismatch {
    Reason(&'static str),
    /// One tag written with two numbers of fields.
    Fields(usize, usize),
    /// Tags a row holds that `row` -- closed, or a caller's to widen --
    /// cannot take.
    NotAmong {
        tags: Vec<Symbol>,
        row: Ty,
    },
}

impl Mismatch {
    pub(super) fn describe(&self, symbols: &Symbols) -> String {
        match self {
            Self::Reason(reason) => (*reason).to_owned(),
            Self::Fields(one, other) => {
                format!("one tag is written with {one} and with {other} fields")
            }
            Self::NotAmong { tags: fields, row } if matches!(row.view(), View::Record(..)) => {
                let mut fields = fields.clone();
                fields.sort_by(|a, b| symbols.order(*a, *b));
                let fields: Vec<_> = fields
                    .iter()
                    .map(|field| format!("`{}`", symbols.text(*field)))
                    .collect();
                format!(
                    "the record `{}` has no field {}",
                    show(*row, symbols),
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
                let (subject, verb) = if tags.len() == 1 {
                    (tags[0].clone(), "is not a tag")
                } else {
                    (tags.join(" and "), "are not tags")
                };
                let others = if self.written_rest() {
                    ": its `*` permits tags chosen by the caller"
                } else {
                    ""
                };
                format!("{subject} {verb} of `{}`{others}", show(*row, symbols))
            }
        }
    }

    /// Whether this is a tag missing from a row whose `*` a signature
    /// wrote: its other tags are a caller's, which the body cannot name.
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

/// What inference holds. A snapshot, taken once every type it holds
/// elsewhere is resolved, needs none of its bindings: only how many
/// variables there are and how many rigid ones, so the checking after it
/// numbers its own as it would have.
#[derive(Debug, Default)]
pub(super) struct Infer {
    /// What each variable is bound to. Resolving one stores back what it
    /// resolved to, so a chain of variables is walked once: interior, as
    /// resolving only reads what inference holds.
    links: RefCell<Vec<Option<Ty>>>,
    next_rigid: u32,
    /// The variables bound since the outermost open probe began, which it
    /// unbinds when it ends.
    trail: Vec<u32>,
    mode: BindingMode,
}

impl Infer {
    /// What `trial` answers, with every variable it made or bound undone:
    /// a probe costs what it does, not what inference holds.
    pub(super) fn probe<T>(&mut self, trial: impl FnOnce(&mut Self) -> T) -> T {
        let variables = self.links.get_mut().len();
        let (bound, outer) = (self.trail.len(), self.mode);
        self.mode = BindingMode::Probe;
        let result = trial(self);
        for id in self.trail.drain(bound..) {
            self.links.get_mut()[index(id)] = None;
        }
        self.links.get_mut().truncate(variables);
        self.mode = outer;
        result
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

    /// `ty` with every bound variable in it replaced by what it is bound
    /// to, rows flattened. A type holding no variable a binding could
    /// replace is resolved already, as most a program writes are.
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
                // A probe's bindings are undone, so what it resolves is
                // not kept.
                if self.mode == BindingMode::Commit && resolved != link {
                    self.links.borrow_mut()[index(id)] = Some(resolved);
                }
                resolved
            }
            View::Rigid(_) => ty,
            View::Named(name, arguments) => {
                let resolved = self.resolve_all(arguments);
                if resolved == arguments {
                    return ty;
                }
                Ty::named(name, resolved)
            }
            View::Function(parameters, result) => {
                let (resolved, resolved_result) =
                    (self.resolve_all(parameters), self.resolve(result));
                if resolved == parameters && resolved_result == result {
                    return ty;
                }
                Ty::function(resolved, resolved_result)
            }
            // A row is resolved flat: a tail bound to a row gives up its
            // tags, so what comes back ends in an unbound tail or none.
            View::Variants(tags, tail) => {
                let mut tags: Vec<_> = tags
                    .iter()
                    .map(|(name, fields)| (*name, self.resolve_all(fields)))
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
                let resolved = self.resolve_all(members);
                if resolved == members {
                    return ty;
                }
                Ty::tuple(resolved)
            }
        }
    }

    fn resolve_all(&self, types: &[Ty]) -> Vec<Ty> {
        types.iter().map(|ty| self.resolve(*ty)).collect()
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
            _ => Err(Mismatch::Reason("incompatible types")),
        }
    }

    fn unify_all(&mut self, left: &[Ty], right: &[Ty]) -> Result<(), Mismatch> {
        for (&a, &b) in left.iter().zip(right) {
            self.unify(a, b)?;
        }
        Ok(())
    }

    /// Bind `id` to `ty`, unless `ty` holds it.
    fn bind_checked(&mut self, id: u32, ty: Ty) -> Result<(), Mismatch> {
        if contains(ty, id) {
            Err(Mismatch::Reason("a type would contain itself"))
        } else {
            self.bind(id, ty);
            Ok(())
        }
    }

    /// Unify what a body answers with what its signature says it answers,
    /// except that a closed tag row may stand where the signature's row is
    /// one a caller may widen, if it holds none of the caller's tags. That
    /// takes a widening where the value is answered, which this says.
    ///
    /// Unification alone would refuse `f : [A] -> [A]` written `f(x) -> x`:
    /// the parameter is closed, and the result's rest is the caller's.
    pub(super) fn subsume(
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
                        widened |= self.subsume(*field, *other)?;
                    }
                }
                // The shared fields are settled, so the left takes the
                // right's types for them; what remains is which fields each
                // record has.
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
            widened |= self.subsume(a, b)?;
        }
        Ok(widened)
    }

    /// [`Self::subsume`] of one tag row by another, `expected` the second.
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
        // The shared tags' fields are settled; what remains is which tags
        // each row holds.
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
            // A closed row answered where the row is still being worked
            // out joins it, as Ori's rows join: the open row takes the tags
            // only this one holds, and this value is rebuilt in it where it
            // is answered.
            Err(_) if a_tail.is_none() && matches!(tail, Some(View::Var(_))) => {
                let open = self.fresh();
                self.unify_rows(
                    Former::Tags,
                    Row::new(&left, Some(open)),
                    Row::new(&right, b_tail),
                )?;
                Ok(true)
            }
            // A closed row holding tags the signature's lacks is refused
            // for those tags, which is the whole of it.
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

    /// Row unification, for tag rows and record rows alike: entries both
    /// rows hold unify, and each open side's tail takes the tags only the
    /// other holds. A closed row takes nothing, and neither does a rigid
    /// tail, which stands for tags only a caller knows.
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
                            "rows that share a rest must contain the same entries",
                        ))
                    };
                }
                let rest = self.fresh();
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
                "a `*` a signature writes is a rest its caller chooses, so a row with it is not a closed one",
            )),
        }
    }

    pub(super) fn instantiate(&mut self, scheme: &Scheme) -> Ty {
        self.instantiated(scheme).ty
    }

    /// A scheme instantiated, with the variable each of its own became.
    pub(super) fn instantiated(&mut self, scheme: &Scheme) -> Instantiation {
        let replacements: HashMap<_, _> = scheme
            .variables
            .iter()
            .map(|variable| (*variable, self.fresh()))
            .collect();
        Instantiation {
            ty: substitute(scheme.ty, &replacements),
            replacements,
        }
    }

    /// `scheme` with each of its variables rigid, as the body it types
    /// sees them. The rest of a tag row the definition gives, its result's
    /// or a callback's parameter's, is the one a written row there always
    /// has, so it is marked [`IMPLIED`] and a message leaves it out.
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

/// The bit a rigid variable carries where it is the rest of a tag row a
/// definition gives, which a signature need not write.
const IMPLIED: u32 = 1 << 31;

/// The variables that are the tails of tag rows in `ty` that flow out of
/// the definition it types, `given` saying whether `ty` itself does: a
/// function's result does as the function does, its parameters the other
/// way.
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

/// `ty` with each variable, flexible or rigid, that `leaf` answers for
/// replaced by what it answers.
pub(super) fn replaced(ty: impl Into<Ty>, leaf: &impl Fn(Ty) -> Option<Ty>) -> Ty {
    let ty = ty.into();
    if !ty.has_variables() {
        return ty;
    }
    let all = |types: &[Ty]| -> Vec<Ty> { types.iter().map(|ty| replaced(*ty, leaf)).collect() };
    match ty.view() {
        View::Var(_) | View::Rigid(_) => leaf(ty).unwrap_or(ty),
        View::Named(name, arguments) => Ty::named(name, all(arguments)),
        View::Function(parameters, result) => Ty::function(all(parameters), replaced(result, leaf)),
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
        let (variables, next_rigid) = <(usize, u32)>::deserialize(deserializer)?;
        Ok(Self {
            links: RefCell::new(vec![None; variables]),
            next_rigid,
            trail: Vec::new(),
            mode: BindingMode::Commit,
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

/// Whether `small` is `large` with parts left out, as specialization asks
/// of its keys: each part of `small` found in `large`, in its place. Each
/// pair of parts is compared once.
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

/// Why rows whose rests are two rigid tails do not unify, each the rest a
/// caller chooses for a `*` of its own.
pub(super) const OTHER_REST: &str = "each `*` a signature writes is a rest of its own, which its caller chooses, so a row with one `*` is not a row with another";

pub(super) fn show(ty: impl Into<Ty>, symbols: &Symbols) -> String {
    render(ty.into(), symbols, None)
}

/// `expected` and `found` shown so that they read apart. Where they would
/// show alike, they differ only in a rest a caller chooses, which [`show`]
/// leaves out: then each such rest shows as `*`, numbered where there are
/// several, so that which differs is seen.
pub(super) fn format_type_pair(
    expected: impl Into<Ty>,
    found: impl Into<Ty>,
    symbols: &Symbols,
) -> (String, String) {
    let (expected, found) = (expected.into(), found.into());
    let (shown_expected, shown_found) = (show(expected, symbols), show(found, symbols));
    if shown_expected != shown_found {
        return (shown_expected, shown_found);
    }
    let mut rests = Vec::new();
    rigid_rests(expected, &mut rests);
    rigid_rests(found, &mut rests);
    (
        render(expected, symbols, Some(&rests)),
        render(found, symbols, Some(&rests)),
    )
}

/// Whether the first row in `ty` with a rest a caller chooses is a tag
/// row, rather than a record.
pub(super) fn rests_tags(ty: impl Into<Ty>) -> bool {
    fn first(ty: Ty) -> Option<bool> {
        match ty.view() {
            View::Variants(_, Some(tail)) if matches!(tail.view(), View::Rigid(_)) => Some(true),
            View::Record(_, Some(tail)) if matches!(tail.view(), View::Rigid(_)) => Some(false),
            _ => ty.parts().into_iter().find_map(first),
        }
    }
    first(ty.into()).unwrap_or(false)
}

/// The rigid tails of the rows in `ty`, each once, in the order met.
fn rigid_rests(ty: Ty, rests: &mut Vec<u32>) {
    let tail = match ty.view() {
        View::Variants(_, tail) | View::Record(_, tail) => tail,
        _ => None,
    };
    if let Some(View::Rigid(rest)) = tail.map(Ty::view)
        && !rests.contains(&rest)
    {
        rests.push(rest);
    }
    for part in ty.parts() {
        rigid_rests(part, rests);
    }
}

/// `ty` as a signature writes it. A row's rigid tail shows as `*`, unless
/// it is the rest of a row its definition gives, which a signature need
/// not write; where `rests` lists them, the tails it lists show, numbered
/// by their places there where it lists several.
fn render(ty: Ty, symbols: &Symbols, rests: Option<&[u32]>) -> String {
    let show = |ty: Ty, symbols: &Symbols| render(ty, symbols, rests);
    let rest = |tail: Option<Ty>| match (tail.map(Ty::view), rests) {
        (Some(View::Var(_)), _) => Some("*".to_owned()),
        (Some(View::Rigid(rest)), None) => (rest & IMPLIED == 0).then(|| "*".to_owned()),
        (Some(View::Rigid(rest)), Some(rests)) => {
            let at = rests.iter().position(|listed| *listed == rest)?;
            Some(if rests.len() == 1 {
                "*".to_owned()
            } else {
                format!("*{}", at + 1)
            })
        }
        _ => None,
    };
    match ty.view() {
        // A type not yet known is shown as a signature writes one to be
        // inferred: its number is the checker's, and says nothing.
        View::Var(_) => "_".to_owned(),
        View::Rigid(variable) => format!("'a{variable}"),
        View::Named(name, []) => symbols.spelling(name).to_owned(),
        View::Named(name, arguments) => format!(
            "{}({})",
            symbols.spelling(name),
            arguments
                .iter()
                .map(|ty| show(*ty, symbols))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        // One parameter needs no parentheses, unless it is a tuple or a
        // function, whose own would be read as the list's.
        View::Function(parameters, result) => match parameters {
            [one] if !matches!(one.view(), View::Tuple(_) | View::Function(..)) => {
                format!("{} -> {}", show(*one, symbols), show(result, symbols))
            }
            _ => format!(
                "({}) -> {}",
                parameters
                    .iter()
                    .map(|ty| show(*ty, symbols))
                    .collect::<Vec<_>>()
                    .join(", "),
                show(result, symbols)
            ),
        },
        // An open row shows its rest as `*`: the tags a caller may add.
        // A row's tags and a record's fields show in the order of their
        // names, whatever order checking holds them in.
        View::Variants(tags, tail) => {
            let mut tags: Vec<_> = tags.iter().map(|(name, fields)| (*name, fields)).collect();
            symbols.sort_named(&mut tags);
            let mut shown: Vec<_> = tags
                .into_iter()
                .map(|(name, fields)| {
                    if fields.is_empty() {
                        symbols.spelling(name).to_owned()
                    } else {
                        let fields: Vec<_> = fields.iter().map(|ty| show(*ty, symbols)).collect();
                        format!("{}({})", symbols.spelling(name), fields.join(", "))
                    }
                })
                .collect();
            // A rigid rest is a caller's. Where the definition gives the
            // row, its body may answer only the tags shown, which is how a
            // signature writes it, so its rest shows only to tell it apart.
            shown.extend(rest(tail));
            format!("[{}]", shown.join(", "))
        }
        View::Record(fields, tail) => {
            let mut fields: Vec<_> = fields.iter().map(|(name, ty)| (*name, ty)).collect();
            symbols.sort_named(&mut fields);
            let mut shown: Vec<_> = fields
                .into_iter()
                .map(|(name, ty)| format!("{}: {}", symbols.text(name), show(*ty, symbols)))
                .collect();
            shown.extend(rest(tail));
            format!("{{{}}}", shown.join(", "))
        }
        View::Tuple(members) => format!(
            "({})",
            members
                .iter()
                .map(|ty| show(*ty, symbols))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}
