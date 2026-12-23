//! A declared record's fields follow its constructor. Outside its module, a
//! type exported without its constructors has no fields to read or copy.

use super::{Advised, Checker, ModuleId, ModuleSite, PassError, Symbol, Ty, View, h, n};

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
            FieldUse::Read(field) => {
                let field = self.symbols.text(field);
                format!("field `{field}` is private to `{owner}`'s module")
            }
            FieldUse::Copy => format!("this update cannot copy the fields of type `{owner}`"),
        };
        PassError::at(at.module, at.span, message)
    }

    pub(super) fn unseal(&self, error: PassError, data: &n::Data) -> PassError {
        let owner = self.symbols.spelling(data.name);
        error
            .note(format!(
                "the module of `{owner}` does not export its constructors, so its fields are private to that module"
            ))
            .help(format!(
                "use a method of `{owner}`, or export the constructors: `export {{{owner}.*}}`"
            ))
    }
}
