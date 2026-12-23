//! What can be wrong with a module's header, imports and exports, and how
//! each problem is worded.

use std::path::PathBuf;

use super::{Namespace, Source, Span};
use crate::diagnostic::{Advised, Diagnostic, Unplaced};
use crate::packages::PackageError;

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
        similar: Option<&'static str>,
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
    Dependency(PackageError),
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
        similar: Option<String>,
    },
    PrivateModule {
        package: String,
        module: String,
    },
    MissingModule {
        package: String,
        module: String,
        similar: Option<String>,
    },
    NotExported {
        module: String,
        name: String,
        cause: NotExportedCause,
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
    RepeatedSignature {
        name: String,
    },
    RepeatedValue {
        name: String,
    },
    RepeatedConstructor {
        owner: String,
        constructor: String,
    },
    ExportedAliasConstructors {
        name: String,
    },
    /// `T.*`, where `T`'s module exports only `T`.
    SealedConstructors {
        name: String,
        /// The module an import names, which is `None` for an export.
        module: Option<String>,
    },
    UnknownExport {
        name: String,
        /// The type that declares a constructor of this name.
        owner: Option<String>,
        similar: Option<String>,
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

pub(super) enum NotExportedCause {
    /// The importing package has the name, and can export it.
    Private,
    /// The name is a module's, which is imported by its path.
    Module,
    Unknown {
        similar: Option<String>,
    },
}

/// What shares its name with an imported module.
#[derive(Clone, Copy)]
pub(super) enum OtherName {
    Declaration,
    ImportedName,
    Module,
}

/// The module's files are named from the directory its path is relative to.
pub(crate) enum ModuleFileError {
    Missing { flat: String, nested: String },
    Ambiguous { flat: String, nested: String },
}

impl ModuleFileError {
    fn describe(self, subject: &str, files: &str) -> Unplaced {
        match self {
            Self::Missing { flat, nested } => Unplaced::from(format!("{subject} has no {files}"))
                .note(format!("neither `{flat}` nor `{nested}` exists")),
            Self::Ambiguous { flat, nested } => {
                Unplaced::from(format!("{subject} has two {files}s"))
                    .note(format!("both `{flat}` and `{nested}` exist"))
                    .help("rename or remove one of them")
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
                Self::from("this module cannot import `std.host`").note("`std.host` is this module")
            }
            E::ImportCycle { modules } if modules.len() == 2 => {
                Self::from("this module cannot import itself").help("remove this import")
            }
            E::ImportCycle { modules } => Self::from("this import creates a cycle")
                .note(import_chain(&modules))
                .help("move what the modules share into another module"),

            E::HeaderInsidePackage => Self::from("this module cannot have a `package` header")
                .note("only a package's root module has one")
                .help("move the header to the root module"),
            E::UnknownHeaderField { field, similar } => {
                let error = Self::from(format!("unknown header field `{field}`"));
                match similar {
                    Some(_) => error.did_you_mean(similar),
                    None => error.note("the fields are `faun` and `uses`"),
                }
            }
            E::RepeatedHeaderField { field } => {
                Self::from(format!("this header names `{field}` twice")).label("named again here")
            }
            E::VersionAsPackages => Self::from("`faun` needs a version, not packages")
                .help("write the version in a string: `faun: \"0.1\"`"),
            E::NotVersion { written } => {
                Self::from(format!("`{written}` is not a language version"))
                    .help("write the major and minor version: `faun: \"0.1\"`")
            }
            E::NewerVersion { written, installed } => Self::from(format!(
                "this package needs Faun {written}, but the compiler is for Faun {installed}"
            ))
            .help(format!("build it with Faun {written} or later")),
            E::PackagesAsText { field } => {
                Self::from(format!("`{field}` needs packages, not a string")).help(format!(
                    "write each package's name and path: `{field}: {{md5: \"../md5/src/md5\"}}`"
                ))
            }
            E::RepeatedDependency { name } => {
                Self::from(format!("this header names dependency `{name}` twice"))
                    .label("named again here")
            }
            E::Dependency(error) => Self::from(error),
            E::UnfetchedDependency { name } => {
                Self::from(format!("dependency `{name}` is not downloaded"))
                    .help("run `faun fetch` to download it")
            }
            E::DependencyModule { name, error } => {
                error.describe(&format!("dependency `{name}`"), "root module")
            }

            E::ImportedModule {
                path,
                error: ModuleFileError::Missing { flat, nested },
                similar,
            } => {
                let error = Self::from(format!("unknown module `{path}`"));
                match similar {
                    Some(_) => error.did_you_mean(similar.as_deref()),
                    None => error.note(format!("neither `{flat}` nor `{nested}` exists")),
                }
            }
            E::ImportedModule { path, error, .. } => {
                error.describe(&format!("module `{path}`"), "file")
            }
            E::PrivateModule { package, module } => {
                Self::from(format!("`{package}` does not export module `{module}`"))
            }
            E::MissingModule {
                package,
                module,
                similar,
            } => Self::from(format!("`{package}` has no module `{module}`"))
                .did_you_mean(similar.as_deref()),
            E::NotExported {
                module,
                name,
                cause,
            } => {
                let error = Self::from(format!("`{module}` does not export `{name}`"));
                match cause {
                    NotExportedCause::Private => {
                        error.help(format!("export it from `{module}`: `export {{{name}}}`"))
                    }
                    NotExportedCause::Module => {
                        error.help(format!("import the module: `import {module}.{name}`"))
                    }
                    NotExportedCause::Unknown { similar } => error.did_you_mean(similar.as_deref()),
                }
            }
            E::RenamedToOtherCase {
                exported,
                local,
                fixed,
                is_rename_needless,
            } => {
                let letter = if exported.starts_with(|c: char| c.is_ascii_uppercase()) {
                    "an uppercase"
                } else {
                    "a lowercase"
                };
                Self::from(format!("`{exported}` cannot be renamed to `{local}`"))
                    .label(format!("this needs {letter} first letter"))
                    .note("types and constructors start with an uppercase letter, values and functions with a lowercase one")
                    .help(if is_rename_needless {
                        format!("import it under its own name: `{{{fixed}}}`")
                    } else {
                        format!("keep its first letter's case: `{{{fixed}}}`")
                    })
            }

            E::RepeatedType { name } => {
                Self::from(format!("this module declares type `{name}` twice"))
                    .label("declared again here")
            }
            E::RepeatedSignature { name } => {
                Self::from(format!("`{name}` has two signatures")).label("written again here")
            }
            E::RepeatedValue { name } => {
                Self::from(format!("value `{name}` is defined twice")).label("defined again here")
            }
            E::RepeatedConstructor { owner, constructor } => {
                Self::from(format!("type `{owner}` declares `{constructor}` twice"))
                    .label("declared again here")
            }
            E::ExportedAliasConstructors { name } => {
                Self::from(format!("alias `{name}` has no constructors to export"))
                    .help(format!("remove the `.*`: `export {{{name}}}`"))
            }
            E::SealedConstructors { name, module: None } => Self::from(format!(
                "type `{name}` has no visible constructors to export"
            ))
            .help(format!("remove the `.*`: `export {{{name}}}`")),
            E::SealedConstructors {
                name,
                module: Some(module),
            } => Self::from(format!(
                "type `{name}` has no visible constructors to import"
            ))
            .note(format!(
                "`{module}` exports `{name}` without its constructors"
            ))
            .help(format!("remove the `.*`: `import {module} {{{name}}}`")),
            E::UnknownExport {
                owner: Some(owner),
                name,
                ..
            } => Self::from(format!("`{name}` is a constructor, not a definition"))
                .help(format!("export it with its type: `export {{{owner}.*}}`")),
            E::UnknownExport { name, similar, .. } => {
                Self::from(format!("unknown name `{name}`")).did_you_mean(similar.as_deref())
            }

            E::ImportedTwice { namespace, name } => Self::from(format!(
                "this module imports two {}s named `{name}`",
                namespace.noun()
            ))
            .label("imported again here")
            .help("import one of them under another name"),
            E::NameOfModule { name, other } => {
                let error = Self::from(format!(
                    "`{name}` is already the name of an imported module"
                ));
                match other {
                    OtherName::Declaration => error.label("this declaration needs another name"),
                    OtherName::ImportedName => error.label("this import needs another name"),
                    OtherName::Module => error
                        .label("this import binds the same name")
                        .help("import the names of one of them in braces"),
                }
            }
            E::DeclaredInPrelude { namespace, name } => Self::from(in_prelude(namespace, &name))
                .label("declared here")
                .note(PRELUDE_SCOPE)
                .help("choose another name"),
            E::ImportedInPrelude { namespace, name } => Self::from(in_prelude(namespace, &name))
                .label("imported here")
                .note(PRELUDE_SCOPE)
                .help("import it under another name"),
            E::ModuleInPrelude { name } => Self::from(in_prelude(Namespace::Value, &name))
                .label("this import binds the same name")
                .note(PRELUDE_SCOPE)
                .help("import the module's names in braces"),
            E::ImportedAndDeclared {
                namespace,
                name,
                renamed,
            } => Self::from(format!(
                "{} `{name}` is both imported and declared",
                namespace.noun()
            ))
            .label("declared here")
            .help(format!("import it under another name: `{{{renamed}}}`")),
        }
    }
}

fn in_prelude(namespace: Namespace, name: &str) -> String {
    format!("`{name}` is already a {} in the prelude", namespace.noun())
}

fn import_chain(modules: &[String]) -> String {
    let names: Vec<_> = modules.iter().map(|name| format!("`{name}`")).collect();
    let (first, following) = names.split_first().expect("a cycle has a module");
    format!("{first} imports {}", following.join(", which imports "))
}
