//! Builds the errors for comparing a type that has no order.
//!
//! Records have no `compare`, because the order of their fields has no meaning.

use crate::Symbol;
use crate::check::pending::ConstructorRecord;
use crate::check::render::show;
use crate::check::{Checker, PendingMethod, Requirement, Ty, View};
use crate::declarations as n;
use crate::diagnostic::PassError;
use faun_diagnostics::methods;
use faun_diagnostics::methods::{ComparedRecord, RecordOrder, Uncompared};

impl Checker<'_> {
    /// Returns the receiver's type if `member` is `compare` and the type wraps a
    /// record. The compiler cannot derive an order for it.
    pub(super) fn record_to_order(&self, member: Symbol, receiver: &Ty) -> Option<&n::Data> {
        let View::Named(owner, _) = receiver.view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        let is_wrapper = || self.wrapped_record(data).is_some();
        (self.prelude.compare == Some(member) && is_wrapper()).then_some(data)
    }

    pub(super) fn unordered(&self, pending: &PendingMethod, receiver: &Ty) -> Option<PassError> {
        let View::Record(fields, _) = receiver.view() else {
            return None;
        };
        if self.prelude.compare != Some(pending.name) {
            return None;
        }
        let record = show(receiver, &self.names);
        if let Some(data) = self.deriving(pending) {
            let message = self.uncompared(data, |uncompared| {
                methods::compare_not_derivable(uncompared, &record)
            });
            return Some(message.at(pending.module, pending.span));
        }
        let error = methods::lacks(
            &record,
            pending.member_kind(),
            self.symbols.text(pending.name),
        );
        let error = self.explain_use(error.at(pending.module, pending.span), pending);
        let sorts = |Requirement { definition, .. }: Requirement| {
            self.symbols.spelling(definition) == "List.sort"
        };
        let key = self.key(fields);
        let order = match (&key, pending.required_by) {
            (Some(key), Some(requirement)) if sorts(requirement) => RecordOrder::SortByKey(key),
            (Some(key), None) => RecordOrder::CompareKeys(key),
            _ => RecordOrder::Wrapper,
        };
        Some(methods::record_has_no_order(error, order))
    }

    pub(super) fn named(&self, fields: &[(Symbol, Ty)]) -> Vec<Symbol> {
        let mut names: Vec<_> = fields.iter().map(|(name, _)| *name).collect();
        names.sort_by(|a, b| self.symbols.order(*a, *b));
        names
    }

    /// Writes a sort key from the first two fields by name, such as
    /// `(r.age, r.name)`.
    fn key(&self, fields: &[(Symbol, Ty)]) -> Option<String> {
        let names: Vec<_> = self
            .named(fields)
            .into_iter()
            .take(2)
            .map(|name| format!("r.{}", self.symbols.spelling(name)))
            .collect();
        match names.as_slice() {
            [] => None,
            [one] => Some(one.clone()),
            _ => Some(format!("({})", names.join(", "))),
        }
    }

    fn wrapped_record(&self, data: &n::Data) -> Option<ConstructorRecord> {
        let constructor = data.wrapper.as_ref()?.constructor;
        let scheme = self.env.constructors.get(&constructor)?;
        let View::Function(fields, _) = scheme.ty.view() else {
            return None;
        };
        fields.iter().find_map(|field| match field.view() {
            View::Record(fields, None) => Some(ConstructorRecord {
                constructor,
                fields: self.named(fields),
            }),
            _ => None,
        })
    }

    /// Calls `written` with the names that an error about `data` needs.
    pub(super) fn uncompared<T>(
        &self,
        data: &n::Data,
        written: impl FnOnce(Uncompared<'_>) -> T,
    ) -> T {
        let record = self
            .wrapped_record(data)
            .filter(|record| !record.fields.is_empty());
        let fields = record.as_ref().map_or(&[][..], |record| &record.fields);
        let fields: Vec<_> = fields
            .iter()
            .map(|field| self.symbols.spelling(*field))
            .collect();
        written(Uncompared {
            owner: self.symbols.spelling(data.name),
            record: record.map(|record| ComparedRecord {
                constructor: self.symbols.spelling(record.constructor),
                fields: &fields,
            }),
        })
    }
}
