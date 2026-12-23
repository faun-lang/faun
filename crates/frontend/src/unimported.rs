//! Constructors that a module could import but has not.
//!
//! The word for one is an ordinary tag until it is imported, so it fails only
//! where its type is expected. These say which import makes it a constructor.

use rustc_hash::FxHashSet as HashSet;

use crate::diagnostic::Message;
use crate::modules::{ImportSource, Interface, LoadedModule};
use crate::{Symbol, Symbols};
use faun_diagnostics::constructors::{self, MissingImport};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnimportedConstructor {
    pub constructor: Symbol,
    pub spelling: Symbol,
    pub(crate) missing: MissingImport,
}

/// A constructor written after the name of a type that has none in scope.
pub(crate) struct UnimportedMember {
    /// The import of its type, such as `import std {Nat}`.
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
    /// Those that `module`'s import sources export and its `scope` lacks. No
    /// module exports a sealed constructor.
    pub(crate) fn all(
        module: &LoadedModule,
        scope: &Interface,
        modules: &[LoadedModule],
        symbols: &Symbols,
    ) -> Vec<Self> {
        let visible: HashSet<Symbol> = scope.constructors.values().flatten().copied().collect();
        let mut unimported = Vec::new();
        for source in &module.import_sources {
            for (&spelling, constructors) in &source.interface(modules).constructors {
                let word = symbols.text(spelling);
                let hidden = constructors.iter().filter(|found| !visible.contains(found));
                unimported.extend(hidden.map(|&constructor| Self {
                    constructor,
                    spelling,
                    missing: MissingImport {
                        import: format!("import {} {{{word}}}", source.path),
                        literal: literal(source, word),
                    },
                }));
            }
        }
        unimported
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

    pub(crate) fn advise(&self, error: Message) -> Message {
        constructors::import_type(error, &self.missing)
    }
}

/// The syntax that nearly always replaces the constructor.
fn literal(source: &ImportSource, constructor: &str) -> Option<&'static str> {
    match (source.path.as_str(), constructor) {
        ("std", "Zero") => Some("0"),
        ("std", "Nil") => Some("[]"),
        ("std", "Cons") => Some("[first, *rest]"),
        _ => None,
    }
}
