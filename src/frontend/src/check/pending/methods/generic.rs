//! Builds the errors for a receiver whose type is a type variable or was
//! never decided.

use crate::ast::Arrow;
use crate::check::render::show;
use crate::check::{Checker, NumeralOperation, PendingMethod, Reach, Ty, View};
use crate::diagnostic::PassError;
use faun_diagnostics::methods;
use faun_diagnostics::methods::{MissingBound, TypeMemberKind, Unknown};
use faun_diagnostics::numerals;

impl Checker<'_> {
    pub(in crate::check) fn undecided(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let mut origin = pending;
        while let Some(index) = origin.parent_requirement {
            origin = &self.work.pending_methods[index];
        }
        let error = if std::ptr::eq(origin, pending) {
            methods::undecided(member, Unknown::Receiver)
        } else {
            let part = Unknown::Part {
                receiver: &show(self.env.infer.resolve(origin.receiver), &self.names),
                member: self.symbols.text(origin.name),
            };
            methods::undecided(member, part)
        };
        error.at(pending.module, pending.span)
    }

    /// Returns the value of the numeral that `pending` converts, if it fits a
    /// `usize`.
    fn numeral_value(&self, pending: &PendingMethod) -> Option<usize> {
        let numeral = self
            .work
            .pending_numerals
            .iter()
            .find(|numeral| numeral.module == pending.module && numeral.span == pending.span)?;
        usize::try_from(&numeral.magnitude).ok()
    }

    pub(super) fn unbounded(&self, pending: &PendingMethod) -> PassError {
        let member = self.symbols.text(pending.name);
        let receiver = self.env.infer.resolve(pending.receiver);
        let variable = self.names.variable(receiver);
        let is_type_member = self.work.current.iter().any(|bound| {
            bound.reach == Reach::Type
                && bound.member == pending.name
                && self.env.infer.resolve(bound.owner) == receiver
                && matches!(bound.ty.view(), View::Function([], _))
        });
        if let Some(variable) = variable
            && is_type_member
        {
            return self.type_member_called(pending, variable, TypeMemberKind::Value);
        }
        let error = methods::variable_lacks(variable, pending.member_kind(), member)
            .at(pending.module, pending.span);
        if let Some(error) =
            variable.and_then(|variable| self.meant_as_type(error.clone(), variable))
        {
            return error;
        }
        // A numeral cannot have the type of a type variable, even if the
        // signature bounds the variable.
        if let (Some(operation), None) = (pending.numeral, pending.required_by) {
            let error = match operation {
                NumeralOperation::Natural => {
                    numerals::integer_on_variable(variable, self.numeral_value(pending))
                }
                NumeralOperation::Decimal => numerals::decimal_on_variable(variable),
                NumeralOperation::Negation => numerals::negative_on_variable(variable),
            };
            return error.at(pending.module, pending.span);
        }
        // A bound can only require a method. A field read therefore needs `()`,
        // or a record type in the signature.
        if pending.reach == Reach::Bare && pending.required_by.is_none() {
            let bounded = self.work.current.iter().any(|bound| {
                bound.reach != Reach::Type
                    && bound.member == pending.name
                    && self.env.infer.resolve(bound.owner) == receiver
                    && matches!(bound.ty.view(), View::Function([_], _))
            });
            return if bounded {
                methods::call_getter(error)
            } else {
                methods::write_record(error, variable, member)
            };
        }
        let error = self.explain_use(error, pending);
        let through = pending.required_by.and_then(|required| required.through);
        if let Some(variable) = variable {
            if let Some(alias) = through {
                let alias = self.symbols.spelling(alias);
                return methods::needs_bound(error, MissingBound::Alias { alias, variable });
            }
            // The program does not contain the call that a derived `hash_into`
            // makes, so the error names the alias to use instead.
            if self.prelude.write_u64 == Some(pending.name) && self.deriving(pending).is_some() {
                let alias = "Hasher";
                return methods::needs_bound(error, MissingBound::Alias { alias, variable });
            }
        }
        let written = variable.and_then(|variable| self.written_bound(pending, variable));
        let bound = written
            .as_deref()
            .map_or(MissingBound::Member(member), MissingBound::Written);
        methods::needs_bound(error, bound)
    }

    fn written_bound(&self, pending: &PendingMethod, variable: &str) -> Option<String> {
        if pending.reach != Reach::Called {
            return None;
        }
        let parameters: Vec<Ty> = std::iter::once(&pending.receiver)
            .chain(&pending.arguments)
            .map(|ty| self.env.infer.resolve(ty))
            .collect();
        let member = self.symbols.text(pending.name);
        let arrow = Arrow::of_name(member);
        let ty = Ty::function(parameters, arrow, self.env.infer.resolve(pending.result));
        let shown = show(ty, &self.names);
        (!shown.contains('_')).then(|| format!("{variable}.{member} : {shown}"))
    }
}
