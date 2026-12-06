//! What can be wrong with a module's header, imports and exports, and how
//! each problem is worded.

use std::path::PathBuf;

use super::{Namespace, Source, Span};
use crate::diagnostic::{Advised, Diagnostic, Unplaced};

pub(super) enum LoadError {
    Unreadable {
        path: PathBuf,
        reason: String,
    },
    HostImportsItself,
    ImportCycle {
        /// The modules in import order, the first of them again at the end.
        modules: Vec<String>,
    },

    HeaderInsidePackage,
    UnknownHeaderField {
        field: String,
    },
    RepeatedHeaderField {
        field: String,
    },
    VersionAsPackages,
    NotVersion {
        written: String,
    },
    NewerVersion {
        written: String,
        installed: String,
    },
    PackagesAsText {
        field: String,
    },
    RepeatedDependency {
        name: String,
    },
    DependencyUrl {
        name: String,
        problem: String,
    },
    UnfetchedDependency {
        name: String,
    },
    DependencyModule {
        name: String,
        error: ModuleFileError,
    },

    ImportedModule {
        path: String,
        error: ModuleFileError,
    },
    PrivateModule {
        package: String,
        module: String,
    },
    MissingModule {
        package: String,
        module: String,
    },
    NotExported {
        module: String,
        name: String,
    },
    RenamedToOtherCase {
        exported: String,
        local: String,
        /// What the braces contain where the name keeps its case.
        fixed: String,
        is_rename_needless: bool,
    },

    RepeatedType {
        name: String,
    },
    RepeatedConstructor {
        owner: String,
        constructor: String,
    },
    ExportedAliasConstructors {
        name: String,
    },
    UnknownExport {
        name: String,
    },

    ImportedTwice {
        namespace: Namespace,
        name: String,
    },
    NameOfModule {
        name: String,
        other: OtherName,
    },
    DeclaredInPrelude {
        namespace: Namespace,
        name: String,
    },
    ImportedInPrelude {
        namespace: Namespace,
        name: String,
    },
    ModuleInPrelude {
        name: String,
    },
    ImportedAndDeclared {
        namespace: Namespace,
        name: String,
        /// What the braces contain where the name is imported under another.
        renamed: String,
    },
}

/// What shares its name with an imported module.
#[derive(Clone, Copy)]
pub(super) enum OtherName {
    Declaration,
    ImportedName,
    Module,
    Elsewhere,
}

/// The module's files are named from the directory its path is relative to.
pub(crate) enum ModuleFileError {
    Missing { flat: String, nested: String },
    Ambiguous { flat: String, nested: String },
}

impl ModuleFileError {
    fn describe(&self, subject: &str) -> String {
        match self {
            Self::Missing { flat, nested } => {
                format!("{subject} finds neither `{flat}` nor `{nested}`")
            }
            Self::Ambiguous { flat, nested } => {
                format!("{subject} is ambiguous between `{flat}` and `{nested}`")
            }
        }
    }
}

impl LoadError {
    pub(super) fn at(self, file: &Source, span: Span) -> Diagnostic {
        Unplaced::from(self).at_source(file, span)
    }

    /// The module that imports this one gives the error its place.
    pub(super) fn unplaced(self) -> Diagnostic {
        Unplaced::from(self).without_place()
    }
}

const PRELUDE_SCOPE: &str = "every module sees the prelude's types and values";

impl From<LoadError> for Unplaced {
    fn from(error: LoadError) -> Self {
        use LoadError as E;
        match error {
            E::Unreadable { path, reason } => {
                Self::from(format!("cannot read `{}`: {reason}", path.display()))
            }
            E::HostImportsItself => {
                Self::from("the host module cannot import `std.host`, which is itself")
            }
            E::ImportCycle { modules } => Self::from("this import creates a cycle")
                .note(import_chain(&modules))
                .help("move what the modules share into another module"),

            E::HeaderInsidePackage => {
                Self::from("only a package's root module has a `package` header")
                    .label("this module is inside its package")
            }
            E::UnknownHeaderField { field } => {
                Self::from(format!("a header has no field `{field}`"))
                    .note("a header's fields are `faun`, `uses` and `test_uses`")
            }
            E::RepeatedHeaderField { field } => {
                Self::from(format!("the header names `{field}` more than once"))
            }
            E::VersionAsPackages => Self::from("`faun` is a language version, not packages")
                .help("write it as a string, as `faun: \"0.1\"`"),
            E::NotVersion { written } => {
                Self::from(format!("`{written}` is not a language version"))
                    .help("write a version as `MAJOR.MINOR`, as `faun: \"0.1\"`")
            }
            E::NewerVersion { written, installed } => Self::from(format!(
                "the package is written for Faun {written}, newer than this compiler's {installed}"
            ))
            .help(format!(
                "build it with a compiler for Faun {written} or later"
            )),
            E::PackagesAsText { field } => Self::from(format!(
                "`{field}` requires a set of package dependencies"
            ))
            .help(format!(
                "name each package and its path, as `{field}: {{md5: \"../md5/src/md5\"}}`"
            )),
            E::RepeatedDependency { name } => {
                Self::from(format!("the package depends on `{name}` more than once"))
            }
            E::DependencyUrl { name, problem } => {
                Self::from(format!("dependency `{name}` {problem}"))
            }
            E::UnfetchedDependency { name } => Self::from(format!(
                "dependency `{name}` is not fetched"
            ))
            .help("fetch it with `faun fetch`, or build with the `faun` command, which fetches"),
            E::DependencyModule { name, error } => {
                Self::from(error.describe(&format!("dependency `{name}`")))
            }

            E::ImportedModule { path, error } => {
                Self::from(error.describe(&format!("import `{path}`")))
            }
            E::PrivateModule { package, module } => {
                Self::from(format!("the module `{module}` is private to `{package}`"))
                    .label(format!("this module is not exported by `{package}`"))
            }
            E::MissingModule { package, module } => {
                Self::from(format!("`{package}` has no module `{module}`"))
                    .label(format!("this is not a module `{package}` exports"))
            }
            E::NotExported { module, name } => {
                Self::from(format!("`{name}` is not exported by `{module}`"))
                    .label(format!("`{module}` does not export this"))
            }
            E::RenamedToOtherCase {
                exported,
                local,
                fixed,
                is_rename_needless,
            } => {
                let (case, label) = if exported.starts_with(|c: char| c.is_ascii_uppercase()) {
                    ("capitalised", "a type or constructor is named in capitals")
                } else {
                    ("lowercase", "a value or function is named in lowercase")
                };
                Self::from(format!(
                    "`{exported}` is imported as `{local}`, which is not {case}"
                ))
                .label(label)
                .note("a capitalised word names a type or constructor, and a lowercase one a value or function")
                .help(if is_rename_needless {
                    format!("import it under its own name, as `{{{fixed}}}`")
                } else {
                    format!("rename it as `{{{fixed}}}`")
                })
            }

            E::RepeatedType { name } => {
                Self::from(format!("type `{name}` is declared more than once"))
                    .label("declared again here")
            }
            E::RepeatedConstructor { owner, constructor } => Self::from(format!(
                "type `{owner}` declares constructor `{constructor}` more than once"
            ))
            .label("declared again here"),
            E::ExportedAliasConstructors { name } => {
                Self::from(format!("`{name}` is an alias, which owns no constructors"))
                    .label("`.*` exports a type's constructors")
                    .help(format!("export `{name}` without `.*`"))
            }
            E::UnknownExport { name } => {
                Self::from(format!("`{name}` is not visible and cannot be exported"))
            }

            E::ImportedTwice {
                namespace: Namespace::Type,
                name,
            } => Self::from(format!(
                "imported type `{name}` conflicts with an existing type"
            )),
            E::ImportedTwice { name, .. } => Self::from(format!(
                "imported value `{name}` conflicts with another declaration"
            )),
            E::NameOfModule { name, other } => {
                let error = Self::from(format!(
                    "`{name}` is already the name of an imported module"
                ));
                match other {
                    OtherName::Declaration => error.label("this declaration needs another name"),
                    OtherName::ImportedName => error.label("this import needs another name"),
                    OtherName::Module => error
                        .label("this import binds the same name")
                        .help("import names from one of them, in braces"),
                    OtherName::Elsewhere => error,
                }
            }
            E::DeclaredInPrelude { namespace, name } => Self::from(in_prelude(namespace, &name))
                .label("declared here")
                .note(PRELUDE_SCOPE)
                .help("name it something else"),
            E::ImportedInPrelude { namespace, name } => Self::from(in_prelude(namespace, &name))
                .label("imported here")
                .note(PRELUDE_SCOPE)
                .help("import it under another name"),
            E::ModuleInPrelude { name } => Self::from(in_prelude(Namespace::Value, &name))
                .label("this import binds the same name"),
            E::ImportedAndDeclared {
                namespace,
                name,
                renamed,
            } => Self::from(format!(
                "{} `{name}` is both imported and declared",
                namespace.noun()
            ))
            .label("declared here")
            .help(format!("import it under another name, as `{{{renamed}}}`")),
        }
    }
}

fn in_prelude(namespace: Namespace, name: &str) -> String {
    format!("the prelude already has a {} `{name}`", namespace.noun())
}

fn import_chain(modules: &[String]) -> String {
    let names: Vec<_> = modules.iter().map(|name| format!("`{name}`")).collect();
    let (first, following) = names.split_first().expect("a cycle has a module");
    format!("{first} imports {}", following.join(", which imports "))
}
