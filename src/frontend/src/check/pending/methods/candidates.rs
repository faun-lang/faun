//! Finds the fields and methods that a pending method call can mean.
//!
//! The receiver's type usually decides it. If that type is still unknown, the
//! candidates are the bounds in scope and, when a numeral decides the type, the
//! methods of the numeral types.

use crate::Symbol;
use crate::ast::Arrow;
use crate::check::pending::apply_signature;
use crate::check::unify::Scheme;
use crate::check::{
    Checker, MethodImpl, MethodSource, NumeralOperation, PendingMethod, Reach, Ty, View,
};

/// The length of the longest method chain that is followed back to a numeral.
const NUMERAL_CHAIN: usize = 8;

impl Checker<'_> {
    /// Returns the methods that `pending` can call. If the type has exactly one
    /// method of the name and `may_misfit` is set, that one is returned even if
    /// it does not fit, so that the error is about the arguments.
    pub(super) fn method_candidates(
        &mut self,
        pending: &PendingMethod,
        may_misfit: bool,
    ) -> Vec<MethodImpl> {
        let mut owned = self.owned_methods(pending);
        if owned.len() != 1 || !may_misfit {
            owned.retain(|implementation| self.fits(pending, implementation));
        }
        owned
    }

    pub(super) fn field_candidates(&mut self, pending: &PendingMethod) -> Vec<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return Vec::new();
        }
        let receiver = self.env.infer.resolve(pending.receiver);
        if let View::Record(fields, tail) = receiver.view() {
            let has = tail.is_some() || fields.iter().any(|(name, _)| *name == pending.name);
            return if has {
                vec![Self::projection(pending.name)]
            } else {
                Vec::new()
            };
        }
        // If the receiver's type is unknown, a declared type with such a field is
        // not evidence for that type.
        let View::Named(owner, _) = receiver.view() else {
            return Vec::new();
        };
        // A sealed field cannot be read from another module. `apply_field`
        // returns the error for that.
        if self.sealed_record(receiver, pending.reader()).is_some() {
            return Vec::new();
        }
        let Some(fields) = self.env.fields.get(&pending.name) else {
            return Vec::new();
        };
        fields
            .iter()
            .filter(|field| field.owner == owner)
            .filter(|field| {
                self.env.infer.probe(|trial| {
                    apply_signature(trial, pending, &field.scheme, &self.names).is_ok()
                })
            })
            .map(|field| field.scheme.clone())
            .collect()
    }

    pub(super) fn declared_field(&self, pending: &PendingMethod) -> Option<Scheme> {
        if pending.reach != Reach::Bare || !pending.arguments.is_empty() {
            return None;
        }
        self.declared_field_of(pending.name, pending.receiver)
    }

    /// Returns the field of the type whose block `pending` is written in.
    pub(super) fn block_field(&self, pending: &PendingMethod) -> Option<Scheme> {
        let block = pending.block?;
        let fields = self.env.fields.get(&pending.name)?;
        let field = fields.iter().find(|field| field.owner == block)?;
        Some(field.scheme.clone())
    }

    /// Returns the type of a function that reads `name` from any record with that
    /// field.
    pub(super) fn projection(name: Symbol) -> Scheme {
        let (field, rest) = (u32::MAX, u32::MAX - 1);
        Scheme {
            variables: vec![field, rest],
            ty: Ty::function(
                vec![Ty::record(
                    vec![(name, Ty::var(field))],
                    Some(Ty::var(rest)),
                )],
                Arrow::Pure,
                Ty::var(field),
            ),
        }
    }

    fn owned_methods(&self, pending: &PendingMethod) -> Vec<MethodImpl> {
        if pending.reach == Reach::Bare {
            return Vec::new();
        }
        let implementations = self
            .env
            .methods
            .get(&pending.name)
            .map_or(&[][..], Vec::as_slice);
        let receiver = self.env.infer.resolve(pending.receiver);
        // An unknown receiver can still turn out to have the type variable of a
        // bound.
        let bounded = self
            .work
            .current
            .iter()
            .filter(|bound| {
                bound.member == pending.name
                    && (bound.reach == Reach::Type) == (pending.reach == Reach::Type)
                    && match receiver.view() {
                        View::Rigid(_) => self.env.infer.resolve(bound.owner) == receiver,
                        View::Var(_) => true,
                        _ => false,
                    }
            })
            .map(|bound| MethodImpl {
                owner: pending.name,
                target: pending.name,
                scheme: Scheme {
                    variables: Vec::new(),
                    ty: bound.ty,
                },
                source: MethodSource::Bound,
            });
        let owners = match receiver.view() {
            View::Named(owner, _) => vec![owner],
            View::Var(_) => self.numeral_types(receiver),
            _ => Vec::new(),
        };
        implementations
            .iter()
            .filter(|implementation| owners.contains(&implementation.owner))
            .cloned()
            .chain(bounded)
            .collect()
    }

    /// Returns the types that the unknown type `ty` can be if a numeral decides
    /// it. `ty` can be the type of a numeral, as in `2.pow(3)`, or the result of a
    /// method of one, as in `(-2).abs().pow(3)`. Returns nothing for any other
    /// type.
    fn numeral_types(&self, ty: Ty) -> Vec<Symbol> {
        self.numeral_types_within(ty, NUMERAL_CHAIN)
    }

    fn numeral_types_within(&self, ty: Ty, depth: usize) -> Vec<Symbol> {
        let work = &self.work;
        let written = work
            .held_numerals
            .iter()
            .copied()
            .chain(work.component_numerals..work.pending_numerals.len())
            .map(|index| &work.pending_numerals[index])
            .find(|numeral| !numeral.resolved && self.env.infer.resolve(numeral.ty) == ty)
            .map(|numeral| numeral.scale.is_some());
        let methods = || {
            work.held_methods
                .iter()
                .copied()
                .chain(work.component_methods..work.pending_methods.len())
                .map(|index| &work.pending_methods[index])
        };
        let required = || {
            methods()
                .filter(|pending| {
                    !pending.resolved && self.env.infer.resolve(pending.receiver) == ty
                })
                .find_map(|pending| match pending.numeral {
                    Some(NumeralOperation::Natural) => Some(false),
                    Some(NumeralOperation::Decimal) => Some(true),
                    Some(NumeralOperation::Negation) | None => None,
                })
        };
        match written.or_else(required) {
            Some(true) => return self.prelude.floats.iter().map(|float| float.ty).collect(),
            Some(false) => {
                return [self.prelude.nat, self.prelude.int]
                    .into_iter()
                    .chain(self.prelude.words.iter().map(|word| word.ty))
                    .collect();
            }
            None => {}
        }
        let Some(depth) = depth.checked_sub(1) else {
            return Vec::new();
        };
        let Some(call) = methods().find(|pending| {
            !pending.resolved
                && pending.reach == Reach::Called
                && self.env.infer.resolve(pending.result) == ty
        }) else {
            return Vec::new();
        };
        let owners = self.numeral_types_within(self.env.infer.resolve(call.receiver), depth);
        let mut results: Vec<Symbol> = self
            .env
            .methods
            .get(&call.name)
            .into_iter()
            .flatten()
            .filter(|implementation| owners.contains(&implementation.owner))
            .filter_map(|implementation| match implementation.scheme.ty.view() {
                View::Function(_, result) => match result.view() {
                    View::Named(owner, _) => Some(owner),
                    _ => None,
                },
                _ => None,
            })
            .collect();
        results.sort_unstable();
        results.dedup();
        results
    }

    fn fits(&mut self, pending: &PendingMethod, implementation: &MethodImpl) -> bool {
        let names = &self.names;
        self.env
            .infer
            .probe(|trial| apply_signature(trial, pending, &implementation.scheme, names).is_ok())
    }
}
