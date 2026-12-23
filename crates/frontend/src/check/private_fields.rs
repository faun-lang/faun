//! A declared record's fields follow its constructor. Outside its module, a
//! type exported without its constructors has no fields to read or copy.

use super::{Checker, ModuleId, ModuleSite, PassError, Symbol, Ty, View, h, n};
use faun_diagnostics::records;

/// What the code does with a sealed type's fields.
#[derive(Clone, Copy)]
pub(super) enum FieldUse {
    Read(Symbol),
    Copy,
}

impl Checker<'_> {
    /// The declaration of `ty` if it wraps a record whose fields `reader`
    /// cannot see.
    pub(super) fn sealed_record(&self, ty: Ty, reader: ModuleId) -> Option<&n::Data> {
        let View::Named(owner, _) = self.env.infer.resolve(ty).view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        let wrapper = data.wrapper.as_ref()?;
        (wrapper.fields == h::Fields::Private && data.module != reader).then_some(data)
    }

    /// The error, before [`Checker::unseal`] adds why and what to write.
    pub(super) fn sealed_fields(
        &self,
        data: &n::Data,
        at: ModuleSite,
        used: FieldUse,
    ) -> PassError {
        let owner = self.symbols.spelling(data.name);
        let message = match used {
            FieldUse::Read(field) => records::private_field(self.symbols.text(field), owner),
            FieldUse::Copy => records::private_copy(owner),
        };
        message.at(at.module, at.span)
    }

    pub(super) fn unseal(&self, error: PassError, data: &n::Data) -> PassError {
        records::private_to_module(error, self.symbols.spelling(data.name))
    }
}
