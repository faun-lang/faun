//! Finds which written labels are the same label, for an editor. A label is the
//! name of a record's field or a tag.
//!
//! [`crate::resolve::labels`] gives each written label an identity and puts it
//! into the types that hold the label. If inference has to make two identities
//! equal, they belong to one label. The pair is recorded here, and inference
//! continues without an error.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::unify::{Infer, Scheme};
use super::{Checker, Environment, FieldImpl, PassError, PendingMethod, Ty, View, h};
use crate::resolve::labels::{Label, UNWRITTEN, beside};
use crate::{Symbol, Symbols};

/// The labels, present only if an editor asks about them.
#[derive(Debug, Default)]
pub(crate) struct Labels {
    identities: HashSet<Symbol>,
    sites: HashMap<h::SiteId, Label>,
    /// Pairs of identities that belong to the same label.
    pub(crate) merged: Vec<(Symbol, Symbol)>,
    /// Whether a field was read whose label has no known place.
    pub(crate) is_missed: bool,
}

impl Labels {
    pub(crate) fn new(
        identities: impl IntoIterator<Item = Symbol>,
        sites: HashMap<h::SiteId, Label>,
    ) -> Self {
        Self {
            identities: identities.into_iter().collect(),
            sites,
            ..Self::default()
        }
    }
}

impl Infer {
    /// Records that two types are the same label, if both are identities.
    /// Returns whether they are.
    pub(super) fn merge_labels(&mut self, left: Ty, right: Ty) -> bool {
        let Some(labels) = &mut self.labels else {
            return false;
        };
        let (View::Named(left, []), View::Named(right, [])) = (left.view(), right.view()) else {
            return false;
        };
        let are_labels = labels.identities.contains(&left) && labels.identities.contains(&right);
        if are_labels {
            labels.merged.push((left, right));
        }
        are_labels
    }

    pub(super) fn is_label(&self, ty: Ty) -> bool {
        self.labels.as_ref().is_some_and(|labels| {
            matches!(ty.view(), View::Named(name, []) if labels.identities.contains(&name))
        })
    }

    pub(super) fn identity_at(&self, site: h::SiteId) -> Option<Ty> {
        let label = self.label_at(site)?;
        Some(Ty::named(label.identity, Vec::new()))
    }

    /// Returns whether every field and tag in `types` has an identity.
    ///
    /// If only one side of a unification has an identity, an open row absorbs
    /// it. The labels would then be taken for two different ones.
    pub(super) fn are_labelled(&self, types: impl IntoIterator<Item = Ty>) -> bool {
        let mut waiting: Vec<_> = types.into_iter().collect();
        let mut seen = HashSet::default();
        while let Some(ty) = waiting.pop() {
            let ty = self.resolve(ty);
            if !seen.insert(ty) {
                continue;
            }
            let is_labelled = match ty.view() {
                View::Record(fields, _) => {
                    let identities = fields.iter().filter(|(_, ty)| self.is_label(*ty));
                    2 * identities.count() == fields.len()
                }
                View::Variants(tags, _) => (tags.iter())
                    .all(|(_, values)| values.last().is_some_and(|last| self.is_label(*last))),
                _ => true,
            };
            if !is_labelled {
                return false;
            }
            waiting.extend(ty.parts());
        }
        true
    }

    /// The label that the expression at `site` writes.
    fn label_at(&self, site: h::SiteId) -> Option<Label> {
        self.labels.as_ref()?.sites.get(&site).copied()
    }
}

impl Environment {
    /// Adds the identities of labels to the checked types. The labels in the
    /// part of the program that was checked before have no known places, so
    /// they all get the same identity.
    pub(crate) fn identify(&mut self, mut labels: Labels, symbols: &mut Symbols) {
        let unwritten = symbols.intern(UNWRITTEN);
        let mut identified = |ty: &mut Ty| *ty = with_identities(*ty, unwritten, symbols);
        for scheme in (self.values.values_mut())
            .chain(self.constructors.values_mut())
            .chain((self.methods.values_mut().flatten()).map(|method| &mut method.scheme))
            .chain((self.fields.values_mut().flatten()).map(|field| &mut field.scheme))
        {
            identified(&mut scheme.ty);
        }
        for bound in self.bounds.values_mut().flatten() {
            identified(&mut bound.owner);
            identified(&mut bound.ty);
        }
        let identity = Ty::named(unwritten, Vec::new());
        for (name, mut fields) in self.fields.clone() {
            for FieldImpl { scheme, .. } in &mut fields {
                if let View::Function(record, _) = scheme.ty.view() {
                    scheme.ty = Ty::function(record.to_vec(), scheme.ty.arrow(), identity);
                }
            }
            self.fields.insert(beside(name, symbols), fields);
        }
        labels.identities.insert(unwritten);
        let constructors = labels.identities.iter().map(|&identity| {
            let ty = Ty::named(identity, Vec::new());
            let variables = Vec::new();
            (identity, Scheme { variables, ty })
        });
        self.constructors.extend(constructors);
        self.infer.labels = Some(Box::new(labels));
    }
}

fn with_identities(ty: Ty, identity: Symbol, symbols: &mut Symbols) -> Ty {
    let mut each = |types: &[Ty]| -> Vec<Ty> {
        let types = types.iter();
        types
            .map(|&ty| with_identities(ty, identity, symbols))
            .collect()
    };
    let own = Ty::named(identity, Vec::new());
    match ty.view() {
        View::Var(_) | View::Rigid(_) => ty,
        View::Named(name, arguments) => Ty::named(name, each(arguments)),
        View::Tuple(members) => Ty::tuple(each(members)),
        View::Function(parameters, result) => {
            let parameters = each(parameters);
            let result = with_identities(result, identity, symbols);
            Ty::function(parameters, ty.arrow(), result)
        }
        View::Variants(tags, tail) => {
            let tags = tags.iter().map(|(name, values)| {
                let mut values = each(values);
                values.push(own);
                (*name, values)
            });
            Ty::variants(tags.collect(), tail)
        }
        View::Record(fields, tail) => {
            let mut identified = Vec::with_capacity(2 * fields.len());
            for &(name, field) in fields {
                identified.push((name, with_identities(field, identity, symbols)));
                identified.push((beside(name, symbols), own));
            }
            Ty::record(identified, tail)
        }
    }
}

impl Checker<'_> {
    /// Unifies the label of a field read with the label of that field in the
    /// record.
    pub(super) fn merge_read(&mut self, pending: &PendingMethod) -> Result<(), PassError> {
        let label = pending.site.and_then(|site| self.env.infer.label_at(site));
        let Some(label) = label else {
            if let Some(labels) = &mut self.env.infer.labels {
                labels.is_missed = true;
            }
            return Ok(());
        };
        let identity = Ty::named(label.identity, Vec::new());
        let receiver = self.env.infer.resolve(pending.receiver);
        let held = if let View::Named(owner, _) = receiver.view() {
            let mut fields = self.env.fields.get(&label.beside).into_iter().flatten();
            let field = fields.find(|field| field.owner == owner);
            field.and_then(|field| match field.scheme.ty.view() {
                View::Function(_, held) => Some((held, identity)),
                _ => None,
            })
        } else {
            let rest = self.env.infer.fresh();
            let read = Ty::record(vec![(label.beside, identity)], Some(rest));
            Some((receiver, read))
        };
        held.map_or(Ok(()), |(held, read)| {
            self.unify_at(pending.module, pending.span, &held, &read)
        })
    }
}
