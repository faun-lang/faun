//! What can be wrong with a module's header, imports and exports.

use std::fmt::Display;
use std::path::Path;

use crate::diagnostic::{Advised, Diagnostic, Message};
use crate::packages::PackageError;
use crate::{Source, Span};

#[derive(Clone, Debug)]
pub enum LoadError {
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
        first: Span,
    },
    VersionAsPackages,
    NotVersion {
        written: String,
    },
    NewerVersion {
        written: String,
        installed: String,
    },
    /// The string is a path or a URL.
    PackagesAsText {
        field: String,
        written: String,
    },
    RepeatedDependency {
        name: String,
        first: Span,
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
        first: Span,
    },
    RepeatedSignature {
        name: String,
        first: Span,
    },
    RepeatedValue {
        name: String,
        first: Span,
    },
    RepeatedConstructor {
        owner: String,
        constructor: String,
        first: Span,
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
        first: Span,
    },
    NameOfModule {
        name: String,
        other: OtherName,
        /// The import that binds the module.
        import: Span,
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
        /// The module as the import writes it.
        path: String,
    },
    ImportedAndDeclared {
        namespace: Namespace,
        name: String,
        import: Span,
        /// What the braces contain where the name is imported under another.
        renamed: String,
    },
}

#[derive(Clone, Debug)]
pub enum NotExportedCause {
    /// The importing package has the name, and can export it.
    Private,
    /// The name is a module's, which is imported by its path.
    Module,
    Unknown {
        similar: Option<String>,
    },
}

/// What a name in a module can name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Namespace {
    Type,
    Value,
    Module,
}

impl Namespace {
    const fn noun(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Value => "value",
            Self::Module => "module",
        }
    }
}

/// What shares its name with an imported module.
#[derive(Clone, Copy, Debug)]
pub enum OtherName {
    Declaration,
    ImportedName,
    Module,
}

/// The module's files are named from the directory its path is relative to.
#[derive(Clone, Debug)]
pub enum ModuleFileError {
    Missing { flat: String, nested: String },
    Ambiguous { flat: String, nested: String },
}

impl LoadError {
    #[must_use]
    pub fn at(self, file: &Source, span: Span) -> Diagnostic {
        let second = self.second_place();
        let error = Message::from(self).at_source(file, span);
        match second {
            Some((span, label)) => error.secondary(file, span, label),
            None => error,
        }
    }

    fn second_place(&self) -> Option<(Span, String)> {
        let (span, label) = match self {
            Self::RepeatedSignature { first, .. } | Self::RepeatedValue { first, .. } => {
                (*first, "first written here".to_owned())
            }
            Self::RepeatedType { first, .. } | Self::RepeatedConstructor { first, .. } => {
                (*first, "first declared here".to_owned())
            }
            Self::RepeatedHeaderField { first, .. } | Self::RepeatedDependency { first, .. } => {
                (*first, "first named here".to_owned())
            }
            Self::ImportedTwice { first, .. } => (*first, "first imported here".to_owned()),
            Self::NameOfModule { name, import, .. } => {
                (*import, format!("this import binds `{name}`"))
            }
            Self::ImportedAndDeclared { import, .. } => (*import, "imported here".to_owned()),
            _ => return None,
        };
        Some((span, label))
    }

    /// The module that imports this one gives the error its place.
    #[must_use]
    pub fn unplaced(self) -> Diagnostic {
        Message::from(self).without_place()
    }
}

pub fn cannot_read(path: &Path, reason: impl Display) -> Diagnostic {
    Diagnostic::new(format!("cannot read `{}`: {reason}", path.display()))
}

#[must_use]
pub fn not_a_file(path: &Path) -> Diagnostic {
    cannot_read(path, "not a file")
}

const PRELUDE_SCOPE: &str = "every module sees the prelude's types and values";

const REMOVE_ONE: &str = "remove one of them";
const RENAME_ONE: &str = "rename or remove one of them";

impl From<LoadError> for Message {
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each mistake, so that similar ones are read together"
    )]
    fn from(error: LoadError) -> Self {
        use LoadError as E;
        match error {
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
            E::RepeatedHeaderField { field, .. } => {
                Self::from(format!("this header names `{field}` twice"))
                    .label("named again here")
                    .help(REMOVE_ONE)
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
            E::PackagesAsText { field, written } => {
                let name = package_name(&written).unwrap_or("…");
                Self::from(format!("`{field}` needs packages, not a string")).help(format!(
                    "write each package's name and path: `{field}: {{{name}: \"{written}\"}}`"
                ))
            }
            E::RepeatedDependency { name, .. } => {
                Self::from(format!("this header names dependency `{name}` twice"))
                    .label("named again here")
                    .help(REMOVE_ONE)
            }
            E::Dependency(error) => Self::from(error),
            E::UnfetchedDependency { name } => {
                Self::from(format!("dependency `{name}` is not downloaded"))
                    .help("run `faun fetch` to download it")
            }
            E::DependencyModule {
                name,
                error: ModuleFileError::Missing { flat, nested },
            } => Self::from(format!("dependency `{name}` has no root module"))
                .note(neither_exists(&flat, &nested)),
            E::DependencyModule {
                name,
                error: ModuleFileError::Ambiguous { flat, nested },
            } => Self::from(format!("dependency `{name}` has two root modules"))
                .note(both_exist(&flat, &nested))
                .help(RENAME_ONE),

            E::ImportedModule {
                path,
                error: ModuleFileError::Missing { flat, nested },
                similar,
            } => {
                let error = Self::from(format!("unknown module `{path}`"));
                match similar {
                    Some(_) => error.did_you_mean(similar.as_deref()),
                    None => error.note(neither_exists(&flat, &nested)),
                }
            }
            E::ImportedModule {
                path,
                error: ModuleFileError::Ambiguous { flat, nested },
                ..
            } => Self::from(format!("module `{path}` has two files"))
                .note(both_exist(&flat, &nested))
                .help(RENAME_ONE),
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

            E::RepeatedType { name, .. } => {
                Self::from(format!("this module declares type `{name}` twice"))
                    .label("declared again here")
                    .help(RENAME_ONE)
            }
            E::RepeatedSignature { name, .. } => Self::from(format!("`{name}` has two signatures"))
                .label("written again here")
                .help(REMOVE_ONE),
            E::RepeatedValue { name, .. } => Self::from(format!("value `{name}` is defined twice"))
                .label("defined again here")
                .help(RENAME_ONE),
            E::RepeatedConstructor {
                owner, constructor, ..
            } => Self::from(format!("type `{owner}` declares `{constructor}` twice"))
                .label("declared again here")
                .help(RENAME_ONE),
            E::ExportedAliasConstructors { name } => {
                Self::from(format!("alias `{name}` has no constructors to export"))
                    .help(format!("remove the `.*`: `export {{{name}}}`"))
            }
            E::SealedConstructors { name, module: None } => Self::from(format!(
                "this module has no constructors of `{name}` to export"
            ))
            .help(format!("remove the `.*`: `export {{{name}}}`")),
            E::SealedConstructors {
                name,
                module: Some(module),
            } => Self::from(format!(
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

            E::ImportedTwice {
                namespace, name, ..
            } => Self::from(format!(
                "this module imports two {}s named `{name}`",
                namespace.noun()
            ))
            .label("imported again here")
            .help("import one of them under another name"),
            E::NameOfModule { name, other, .. } => {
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
                .label("this name is taken")
                .note(PRELUDE_SCOPE)
                .help("choose another name"),
            E::ImportedInPrelude { namespace, name } => Self::from(in_prelude(namespace, &name))
                .label("this name is taken")
                .note(PRELUDE_SCOPE)
                .help("import it under another name"),
            E::ModuleInPrelude { name, path } => Self::from(in_prelude(Namespace::Value, &name))
                .label("this import binds the same name")
                .note(PRELUDE_SCOPE)
                .help(format!(
                    "name what to import from it: `import {path} {{…}}`"
                )),
            E::ImportedAndDeclared {
                namespace,
                name,
                renamed,
                ..
            } => Self::from(format!(
                "{} `{name}` is both imported and declared",
                namespace.noun()
            ))
            .label("declared here")
            .help(format!("import it under another name: `{{{renamed}}}`")),
        }
    }
}

/// The last part of a path, where that can name a package.
fn package_name(path: &str) -> Option<&str> {
    let last = path.rsplit('/').next()?;
    let is_name = last.starts_with(|first: char| first.is_ascii_lowercase())
        && last
            .chars()
            .all(|each| each.is_ascii_lowercase() || each.is_ascii_digit() || each == '_');
    is_name.then_some(last)
}

fn neither_exists(flat: &str, nested: &str) -> String {
    format!("neither `{flat}` nor `{nested}` exists")
}

fn both_exist(flat: &str, nested: &str) -> String {
    format!("both `{flat}` and `{nested}` exist")
}

fn in_prelude(namespace: Namespace, name: &str) -> String {
    format!("`{name}` is already a {} in the prelude", namespace.noun())
}

fn import_chain(modules: &[String]) -> String {
    let names: Vec<_> = modules.iter().map(|name| format!("`{name}`")).collect();
    let (first, following) = names.split_first().expect("a cycle has a module");
    format!("{first} imports {}", following.join(", which imports "))
}
