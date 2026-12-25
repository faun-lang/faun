//! Finds constructors that a module uses without importing them.
//!
//! Without the import, the word is an ordinary tag, so the error only appears
//! where the constructor's type is expected. The functions here find the import
//! that makes it a constructor, or that the constructor isn't exported.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::diagnostic::HasAdvice;
use crate::modules::{ImportSource, Interface, LoadedModule};
use crate::{Symbol, Symbols};
use faun_diagnostics::constructors::{self, MissingImport};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnimportedConstructor {
    pub constructor: Symbol,
    pub spelling: Symbol,
    pub(crate) access: Access,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Access {
    Import(MissingImport),
    /// The module exports the type without its constructors. `module` is the
    /// path that an import writes.
    Sealed {
        module: String,
    },
}

/// A constructor written after its type's name, such as `Nat.Zero`, when the
/// type is in scope without its constructors.
pub(crate) struct UnimportedMember {
    /// The import of its type, such as `import faun {Nat}`.
    missing: MissingImport,
}

/// `owner.member`, where `owner` names the type `ty`.
#[derive(Clone, Copy)]
pub(crate) struct QualifiedWord {
    pub(crate) ty: Symbol,
    pub(crate) owner: Symbol,
    pub(crate) member: Symbol,
}

impl UnimportedConstructor {
    /// Returns the constructors that `module`'s imports export but its `scope`
    /// lacks. This includes the ones that no module exports, for the types that
    /// the imports do export.
    pub(crate) fn all(
        module: &LoadedModule,
        scope: &Interface,
        modules: &[LoadedModule],
        symbols: &Symbols,
    ) -> Vec<Self> {
        let visible: HashSet<Symbol> = scope.constructors.values().flatten().copied().collect();
        let mut unimported = Vec::new();
        for source in &module.import_sources {
            unimported.extend(sealed(source, modules));
            for (&spelling, constructors) in &source.interface(modules).constructors {
                let word = symbols.text(spelling);
                let hidden = constructors.iter().filter(|found| !visible.contains(found));
                unimported.extend(hidden.map(|&constructor| Self {
                    constructor,
                    spelling,
                    access: Access::Import(MissingImport {
                        import: format!("import {} {{{word}}}", source.path),
                        literal: literal(source, word),
                    }),
                }));
            }
        }
        unimported
    }
}

/// A type that a module exports without its constructors.
pub(crate) struct SealedType<'a> {
    pub(crate) source: &'a ImportSource,
    pub(crate) constructors: &'a HashMap<Symbol, Symbol>,
}

/// Finds the type `ty` if `reader` imports it as `owner` from a module that
/// exports it without constructors.
pub(crate) fn sealed_type<'a>(
    owner: Symbol,
    ty: Symbol,
    reader: &'a LoadedModule,
    modules: &'a [LoadedModule],
) -> Option<SealedType<'a>> {
    let source = reader.import_sources.iter().find(|source| {
        let exported = source.interface(modules).types.get(&owner);
        exported
            .is_some_and(|exported| exported.canonical == ty && exported.constructors.is_empty())
    })?;
    let mut declared = modules
        .iter()
        .filter_map(|module| module.scope.types.get(&owner));
    let own = declared.find(|own| own.canonical == ty && !own.constructors.is_empty())?;
    Some(SealedType {
        source,
        constructors: &own.constructors,
    })
}

/// Returns the constructors that no module exports, for the types that `source`
/// exports.
fn sealed<'a>(
    source: &'a ImportSource,
    modules: &'a [LoadedModule],
) -> impl Iterator<Item = UnimportedConstructor> + 'a {
    let is_public = |spelling: Symbol, constructor: Symbol| {
        modules.iter().any(|module| {
            let exported = module.public.constructors.get(&spelling);
            exported.is_some_and(|exported| exported.contains(&constructor))
        })
    };
    let types = source.interface(modules).types.iter();
    let sealed = types.filter(|(_, ty)| !ty.is_alias() && ty.constructors.is_empty());
    let declared = sealed.filter_map(|(name, ty)| {
        let mut known = modules
            .iter()
            .filter_map(|module| module.scope.types.get(name));
        known.find(|own| own.canonical == ty.canonical && !own.constructors.is_empty())
    });
    declared
        .flat_map(|ty| &ty.constructors)
        .filter(move |(spelling, constructor)| !is_public(**spelling, **constructor))
        .map(|(&spelling, &constructor)| UnimportedConstructor {
            constructor,
            spelling,
            access: Access::Sealed {
                module: source.path.clone(),
            },
        })
}

impl UnimportedMember {
    pub(crate) fn find(
        QualifiedWord { ty, owner, member }: QualifiedWord,
        module: &LoadedModule,
        modules: &[LoadedModule],
        symbols: &Symbols,
    ) -> Option<Self> {
        let exports_member = |source: &&ImportSource| {
            let exported = source.interface(modules).types.get(&owner);
            exported.is_some_and(|exported| {
                exported.canonical == ty && exported.constructors.contains_key(&member)
            })
        };
        let source = module.import_sources.iter().find(exports_member)?;
        Some(Self {
            missing: MissingImport {
                import: format!("import {} {{{}}}", source.path, symbols.text(owner)),
                literal: literal(source, symbols.text(member)),
            },
        })
    }

    pub(crate) fn advise<E: HasAdvice>(&self, error: E) -> E {
        constructors::import_type(error, &self.missing)
    }
}

/// Returns the syntax that nearly always replaces the constructor.
fn literal(source: &ImportSource, constructor: &str) -> Option<&'static str> {
    match (source.path.as_str(), constructor) {
        ("faun", "Zero") => Some("0"),
        ("faun", "Nil") => Some("[]"),
        ("faun", "Cons") => Some("[first, *rest]"),
        _ => None,
    }
}
