//! Looks up the fields and methods that a type has.

use crate::Symbol;
use crate::check::unify::Scheme;
use crate::check::{Checker, MethodImpl, MethodSource, PendingMethod, Ty, View};

impl Checker<'_> {
    /// Returns the methods that a value of the type `owner` has.
    pub(super) fn methods_of(&self, owner: Symbol) -> Vec<Symbol> {
        let takes_value = |method: &MethodImpl| {
            let View::Function([receiver, ..], _) = method.scheme.ty.view() else {
                return false;
            };
            method.owner == owner
                && !matches!(receiver.view(), View::Named(taken, _) if taken != owner)
        };
        let methods = self.env.methods.iter();
        methods
            .filter(|(_, methods)| methods.iter().any(takes_value))
            .map(|(name, _)| *name)
            .collect()
    }

    pub(super) fn fields_of(&self, owner: Symbol) -> Vec<Symbol> {
        let fields = self.env.fields.iter();
        fields
            .filter(|(_, fields)| fields.iter().any(|field| field.owner == owner))
            .map(|(name, _)| *name)
            .collect()
    }

    pub(super) fn declared_field_of(&self, name: Symbol, receiver: Ty) -> Option<Scheme> {
        let View::Named(owner, _) = self.env.infer.resolve(receiver).view() else {
            return None;
        };
        let fields = self.env.fields.get(&name)?;
        let field = fields.iter().find(|field| field.owner == owner)?;
        Some(field.scheme.clone())
    }

    /// Whether the receiver's type has a method `name` without other parameters.
    pub(super) fn is_getter(&self, name: Symbol, receiver: Ty) -> bool {
        let View::Named(owner, _) = self.env.infer.resolve(receiver).view() else {
            return false;
        };
        self.env
            .methods
            .get(&name)
            .into_iter()
            .flatten()
            .any(|method| {
                method.owner == owner
                    && matches!(method.source, MethodSource::Definition)
                    && matches!(method.scheme.ty.view(), View::Function(parameters, _) if parameters.len() == 1)
            })
    }

    /// Whether `member` can be called with this many arguments after the receiver.
    /// Returns true for a field, whose type is not checked.
    pub(super) fn can_take(&self, member: Symbol, receiver: Ty, arguments: usize) -> bool {
        let View::Named(owner, _) = receiver.view() else {
            return true;
        };
        let methods = self.env.methods.get(&member).into_iter().flatten();
        let mut counts = methods
            .filter(|method| method.owner == owner)
            .filter_map(|method| match method.scheme.ty.view() {
                View::Function(parameters, _) => Some(parameters.len()),
                _ => None,
            })
            .peekable();
        counts.peek().is_none() || counts.any(|count| count == arguments + 1)
    }

    /// Returns the name of the receiver's type if the member is a value in its
    /// block, such as `empty` in `Map.empty`.
    pub(super) fn type_value(&self, pending: &PendingMethod, receiver: Ty) -> Option<&str> {
        let View::Named(owner, _) = self.env.infer.resolve(receiver).view() else {
            return None;
        };
        let is_value = self.env.methods.get(&pending.name)?.iter().any(|method| {
            method.owner == owner && matches!(method.scheme.ty.view(), View::Function([], _))
        });
        is_value.then(|| self.symbols.spelling(owner))
    }
}
