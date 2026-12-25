//! Checks access to the fields of a declared record, which are visible where
//! its constructor is. If a type is exported without its constructors, code
//! outside its module can't read or copy its fields.

use super::{Checker, ModuleId, ModuleSite, PassError, Symbol, Ty, View, h, n};
use crate::unimported::Access;
use faun_diagnostics::constructors::Sealed;
use faun_diagnostics::records;

/// The use that code makes of the fields of a sealed type.
#[derive(Clone, Copy)]
pub(super) enum FieldUse {
    Read(Symbol),
    Copy,
}

impl Checker<'_> {
    /// Returns the declaration of `ty` if it wraps a record whose fields
    /// `reader` can't see.
    pub(super) fn sealed_record(&self, ty: Ty, reader: ModuleId) -> Option<&n::Data> {
        let View::Named(owner, _) = self.env.infer.resolve(ty).view() else {
            return None;
        };
        let data = self.declaration(owner)?;
        let wrapper = data.representation.wrapper()?;
        (wrapper.fields == h::Fields::Private && data.module != reader).then_some(data)
    }

    /// Returns the error without the explanation and the advice, which
    /// [`Checker::unseal`] adds.
    pub(super) fn sealed_fields(
        &self,
        data: &n::Data,
        at: ModuleSite,
        used: FieldUse,
    ) -> PassError {
        let sealed = self.sealed(data, at.module);
        let message = match used {
            FieldUse::Read(field) => records::private_field(self.symbols.text(field), sealed),
            FieldUse::Copy => records::private_copy(sealed),
        };
        message.at(at.module, at.span)
    }

    pub(super) fn unseal(&self, error: PassError, data: &n::Data) -> PassError {
        let sealed = self.sealed(data, error.at.module);
        records::private_to_module(error, sealed)
    }

    /// Returns the facts that an error needs to advise `reader`, which can't
    /// name the constructors of `data`.
    pub(super) fn sealed(&self, data: &n::Data, reader: ModuleId) -> Sealed<'_> {
        let module = self.program.unimported_constructors[&reader]
            .iter()
            .filter(|found| self.constructor_owner(found.constructor) == Some(data.name))
            .find_map(|found| match &found.access {
                Access::Sealed { module } => Some(module.as_str()),
                Access::Import(_) => None,
            });
        Sealed {
            owner: self.symbols.spelling(data.name),
            module,
            is_own: self.package.contains(&data.module),
            has_methods: self.has_methods(data.name),
        }
    }

    /// Returns whether the type `owner` has a method that takes a value of it
    /// as the first parameter. A derived method counts too.
    fn has_methods(&self, owner: Symbol) -> bool {
        self.env.methods.values().flatten().any(|method| {
            method.owner == owner
                && matches!(method.scheme.ty.view(), View::Function([first, ..], _)
                    if matches!(first.view(), View::Named(taken, _) if taken == owner))
        })
    }
}
