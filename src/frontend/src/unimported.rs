//! Constructors that a module does not have in scope.
//!
//! The word for one is an ordinary tag until it is imported, so it fails only
//! where its type is expected. These say which import makes it a constructor,
//! or that none does.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use serde::{Deserialize, Serialize};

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
    /// Its module exports the type alone. An import names the module so.
    Sealed {
        module: String,
    },
}

/// A constructor written after the name of a type that has none in scope.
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
    /// Those that `module`'s import sources export and its `scope` lacks, and
    /// the `sealed` ones of each module's types.
    pub(crate) fn all(
        module: &LoadedModule,
        scope: &Interface,
        modules: &[LoadedModule],
        sealed: &[Vec<SealedConstructor>],
        symbols: &Symbols,
    ) -> Vec<Self> {
        let visible: HashSet<Symbol> = scope.constructors.values().flatten().copied().collect();
        let mut unimported = Vec::new();
        for source in &module.import_sources {
            let sealed = sealed[source.module.index()].iter();
            unimported.extend(sealed.map(|sealed| sealed.unimported(source)));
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

/// The type `ty`, which the reader's module names `owner` and has none of the
/// constructors of.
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

/// A constructor that no module exports, of a type that one does.
#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub(crate) struct SealedConstructor {
    constructor: Symbol,
    spelling: Symbol,
}

impl SealedConstructor {
    /// Those of the types that `module` exports. The modules from `first` on
    /// were loaded with it, and only they can export what they declare.
    pub(crate) fn all(
        module: &LoadedModule,
        modules: &[LoadedModule],
        first: usize,
        symbols: &Symbols,
    ) -> Vec<Self> {
        let types = module.public.types.iter();
        let sealed = types.filter(|(_, ty)| !ty.is_alias() && ty.constructors.is_empty());
        let constructors = sealed.flat_map(|(name, ty)| {
            let beside = &modules[first..];
            let is_own = beside.iter().any(|it| it.declares(ty.canonical, symbols));
            let candidates = if is_own { beside } else { modules };
            let mut known = (candidates.iter()).filter_map(|it| it.scope.types.get(name));
            let own =
                known.find(|own| own.canonical == ty.canonical && !own.constructors.is_empty());
            let constructors = own.into_iter().flat_map(|own| &own.constructors);
            constructors.filter(|&(spelling, constructor)| {
                !candidates.iter().any(|it| {
                    let exported = it.public.constructors.get(spelling);
                    exported.is_some_and(|exported| exported.contains(constructor))
                })
            })
        });
        constructors
            .map(|(&spelling, &constructor)| Self {
                constructor,
                spelling,
            })
            .collect()
    }

    fn unimported(self, source: &ImportSource) -> UnimportedConstructor {
        UnimportedConstructor {
            constructor: self.constructor,
            spelling: self.spelling,
            access: Access::Sealed {
                module: source.path.clone(),
            },
        }
    }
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

/// The syntax that nearly always replaces the constructor.
fn literal(source: &ImportSource, constructor: &str) -> Option<&'static str> {
    match (source.path.as_str(), constructor) {
        ("faun", "Zero") => Some("0"),
        ("faun", "Nil") => Some("[]"),
        ("faun", "Cons") => Some("[first, *rest]"),
        _ => None,
    }
}
