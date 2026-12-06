//! Constructors that a module could import but has not.
//!
//! The word for one is an ordinary tag until it is imported, so it fails only
//! where its type is expected. These say which import makes it a constructor.

use rustc_hash::FxHashSet as HashSet;

use crate::diagnostic::Advised;
use crate::modules::{ImportSource, Interface, LoadedModule};
use crate::{Symbol, Symbols};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnimportedConstructor {
    pub constructor: Symbol,
    pub spelling: Symbol,
    /// `import std {Succ}`
    import: String,
    literal: Option<&'static str>,
}

/// A constructor written after the name of a type that has none in scope.
pub(crate) struct UnimportedMember {
    /// `import std {Nat}`
    import: String,
    literal: Option<&'static str>,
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
                    import: format!("import {} {{{word}}}", source.path),
                    literal: literal(source, word),
                }));
            }
        }
        unimported
    }

    pub(crate) fn advise<E: Advised>(&self, error: E) -> E {
        error.help(help("it", &self.import, self.literal))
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
            import: format!("import {} {{{}}}", source.path, symbols.text(owner)),
            literal: literal(source, symbols.text(member)),
        })
    }

    pub(crate) fn advise<E: Advised>(&self, error: E) -> E {
        error.help(help("the type", &self.import, self.literal))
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

fn help(imported: &str, import: &str, literal: Option<&str>) -> String {
    let import = format!("import {imported}: `{import}`");
    match literal {
        Some(literal) => format!("write `{literal}`, or {import}"),
        None => import,
    }
}
