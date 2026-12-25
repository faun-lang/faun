//! Finds the fields and methods that a pending method call can mean.
//!
//! The receiver's type usually decides it. If that type is still unknown, the
//! candidates are the bounds in scope and, when a numeral decides the type, the
//! methods of the numeral types.

use crate::Symbol;
use crate::ast::Arrow;
use crate::check::pending::apply_signature;
use crate::check::pending::methods::numeral_receivers::NumeralReceivers;
use crate::check::unify::Scheme;
use crate::check::{Checker, MethodImpl, MethodSource, PendingMethod, Reach, Ty, View};

impl Checker<'_> {
    /// Returns the methods that `pending` can call. If the type has exactly one
    /// method of the name and `may_misfit` is set, that one is returned even if
    /// it does not fit, so that the error is about the arguments.
    pub(super) fn method_candidates(
        &mut self,
        pending: &PendingMethod,
        may_misfit: bool,
        numerals: &mut NumeralReceivers,
    ) -> Vec<MethodImpl> {
        let mut owned = self.owned_methods(pending, numerals);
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

    fn owned_methods(
        &self,
        pending: &PendingMethod,
        numerals: &mut NumeralReceivers,
    ) -> Vec<MethodImpl> {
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
            View::Var(_) => numerals.types(self, receiver),
            _ => Vec::new(),
        };
        implementations
            .iter()
            .filter(|implementation| owners.contains(&implementation.owner))
            .cloned()
            .chain(bounded)
            .collect()
    }

    fn fits(&mut self, pending: &PendingMethod, implementation: &MethodImpl) -> bool {
        let names = &self.names;
        self.env
            .infer
            .probe(|trial| apply_signature(trial, pending, &implementation.scheme, names).is_ok())
    }
}
