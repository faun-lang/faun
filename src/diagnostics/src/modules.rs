//! Mistakes in a module's header, imports and exports, and in the order of its
//! definitions.

use std::fmt::Display;
use std::path::Path;

use crate::diagnostic::{Advised, Diagnostic, HasAdvice, Message};
use crate::effects::{effect_by_name, pure_by_name};
use crate::packages::PackageError;
use crate::{Source, Span};

#[derive(Clone, Debug)]
pub enum LoadError {
    HostImportsItself,
    ImportCycle {
        /// The modules in import order. The first is repeated at the end.
        modules: Vec<String>,
    },

    HeaderInsidePackage,
    HeaderNotFirst,
    RepeatedHeader {
        first: Span,
    },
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
    DependencyNamedAsLibrary,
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
        /// The module `main` in the folder that the header names, if there is
        /// one.
        main: Option<String>,
    },

    ImportedModule {
        path: String,
        error: ModuleFileError,
        similar: Option<String>,
    },
    /// An import path that could be a module of this package or a module of a
    /// dependency.
    ModuleOrDependency {
        /// The module's file.
        module: String,
        dependency: String,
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
    /// A rename that changes the kind of thing the name stands for. A type or a
    /// constructor starts with a capital letter, and an effect ends with `!`.
    RenamedToOtherKind {
        exported: String,
        local: String,
        /// The corrected rename, to go between the braces.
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
    /// A signature below its definition. It belongs directly above the clauses.
    SignatureBelow {
        name: String,
        definition: Span,
    },
    SignatureApart {
        name: String,
        definition: Span,
    },
    ClausesApart {
        name: String,
        /// The clause above.
        before: Span,
    },
    ExpectInDefinition {
        name: String,
    },
    RepeatedConstructor {
        owner: String,
        constructor: String,
        first: Span,
    },
    /// `x.*`, where `x` has no constructors of its own, such as an alias.
    NoConstructors {
        named: Unconstructed,
        name: String,
        /// The module that an import names, or `None` for an export.
        module: Option<String>,
    },
    /// `C.*`, where `C` is a constructor that the imported module exports.
    ConstructorAsType {
        name: String,
        module: String,
    },
    RepeatedInList {
        list: NameList,
        name: String,
        first: Span,
    },
    /// `T.*`, where the module has the type `T` but not its constructors.
    SealedConstructors {
        name: String,
        /// The module that an import names, or `None` for an export.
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
        /// The import under another name, to go between the braces.
        renamed: String,
    },
}

#[derive(Clone, Debug)]
pub enum NotExportedCause {
    /// The module is in the importing package, which can export the name.
    Private,
    /// The name is a module, which is imported by its path.
    Module,
    Unknown {
        similar: Option<String>,
    },
}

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

/// A name in an import or an export that has no constructors.
#[derive(Clone, Copy, Debug)]
pub enum Unconstructed {
    Alias,
    Value,
    Module,
}

impl Unconstructed {
    const fn noun(self) -> &'static str {
        match self {
            Self::Alias => "alias",
            Self::Value => "value",
            Self::Module => "module",
        }
    }
}

/// The names between the braces of an `import` or an `export`.
#[derive(Clone, Copy, Debug)]
pub enum NameList {
    Import,
    Export,
}

/// A name that is the same as an imported module's.
#[derive(Clone, Copy, Debug)]
pub enum OtherName {
    Declaration,
    ImportedName,
    Module,
}

/// An error in finding a module's file. The paths are relative to the directory
/// that the module's own path is relative to.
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
            Self::SignatureBelow { definition, .. } | Self::SignatureApart { definition, .. } => {
                (*definition, "defined here".to_owned())
            }
            Self::ClausesApart { before, .. } => (*before, "the clause above it".to_owned()),
            Self::RepeatedHeader { first } => (*first, "the first is here".to_owned()),
            Self::RepeatedHeaderField { first, .. }
            | Self::RepeatedDependency { first, .. }
            | Self::RepeatedInList { first, .. } => (*first, "first named here".to_owned()),
            Self::ImportedTwice { first, .. } => (*first, "first imported here".to_owned()),
            Self::NameOfModule { name, import, .. } => {
                (*import, format!("this import binds `{name}`"))
            }
            Self::ImportedAndDeclared { import, .. } => (*import, "imported here".to_owned()),
            _ => return None,
        };
        Some((span, label))
    }

    /// Returns the error without a location. The code that handles the import
    /// adds one.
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

pub(crate) const DEPENDS_ON_TARGET: &str = "what the host has depends on the program's target";
const PRELUDE_SCOPE: &str = "every module sees the prelude's types and values";

const REMOVE_ONE: &str = "remove one of them";
const SIGNATURE_PLACE: &str = "move it directly above the definition";
const RENAME_ONE: &str = "rename or remove one of them";

impl From<LoadError> for Message {
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each mistake, so that similar ones are read together"
    )]
    fn from(error: LoadError) -> Self {
        use LoadError as E;
        match error {
            E::HostImportsItself => Self::new("this module cannot import `faun.host`")
                .note("`faun.host` is this module"),
            E::ImportCycle { modules } if modules.len() == 2 => {
                Self::new("this module cannot import itself").help("remove this import")
            }
            E::ImportCycle { modules } => Self::new("this import creates a cycle")
                .note(import_chain(&modules))
                .help("move what the modules share into another module"),

            E::HeaderInsidePackage => Self::new("this module cannot have a `package` header")
                .note("only a package's root module has one")
                .help("move the header to the root module"),
            E::HeaderNotFirst => Self::new("this `package` header needs to come first")
                .help("move it above the module's imports and definitions"),
            E::RepeatedHeader { .. } => Self::new("this module has two `package` headers")
                .help("move its fields into the first header"),
            E::UnknownHeaderField { field, similar } => {
                let error = Self::new(format!("unknown header field `{field}`"));
                match similar {
                    Some(_) => error.did_you_mean(similar),
                    None => error.note("the fields are `faun` and `uses`"),
                }
            }
            E::RepeatedHeaderField { field, .. } => {
                Self::new(format!("this header names `{field}` twice"))
                    .label("named again here")
                    .help(REMOVE_ONE)
            }
            E::VersionAsPackages => Self::new("`faun` needs a version, not packages")
                .help("write the version in a string: `faun: \"0.1\"`"),
            E::NotVersion { written } => {
                Self::new(format!("`{written}` is not a language version"))
                    .help("write the major and minor version: `faun: \"0.1\"`")
            }
            E::NewerVersion { written, installed } => Self::new(format!(
                "this package needs Faun {written}, but the compiler is for Faun {installed}"
            ))
            .help(format!("build it with Faun {written} or later")),
            E::PackagesAsText { field, written } => {
                let name = package_name(&written).unwrap_or("…");
                Self::new(format!("`{field}` needs packages, not a string")).help(format!(
                    "write each package's name and path: `{field}: {{{name}: \"{written}\"}}`"
                ))
            }
            E::RepeatedDependency { name, .. } => {
                Self::new(format!("this header names dependency `{name}` twice"))
                    .label("named again here")
                    .help(REMOVE_ONE)
            }
            E::DependencyNamedAsLibrary => Self::new("a dependency cannot be named `faun`")
                .note("`faun` is the standard library")
                .help("give this dependency another name"),
            E::Dependency(error) => Self::from(error),
            E::UnfetchedDependency { name } => {
                Self::new(format!("dependency `{name}` is not downloaded"))
                    .help("run `faun check` to download it")
            }
            E::DependencyModule {
                name,
                error: ModuleFileError::Missing { flat, nested },
                main,
            } => {
                let error = Self::new(format!("dependency `{name}` has no root module"))
                    .note(neither_exists(&flat, &nested));
                match (flat.strip_suffix(".fn.fn"), main) {
                    (Some(module), _) => error.help(format!("leave out the `.fn`: `{module}`")),
                    (None, Some(main)) => error.help(format!("name its root module: `{main}`")),
                    (None, None) => error,
                }
            }
            E::DependencyModule {
                name,
                error: ModuleFileError::Ambiguous { flat, nested },
                ..
            } => Self::new(format!("dependency `{name}` has two root modules"))
                .note(both_exist(&flat, &nested))
                .help(RENAME_ONE),

            E::ImportedModule {
                path,
                error: ModuleFileError::Missing { flat, nested },
                similar,
            } => {
                let error = Self::new(format!("unknown module `{path}`"));
                match similar {
                    Some(_) => error.did_you_mean(similar.as_deref()),
                    None => error.note(neither_exists(&flat, &nested)),
                }
            }
            E::ImportedModule {
                path,
                error: ModuleFileError::Ambiguous { flat, nested },
                ..
            } => Self::new(format!("module `{path}` has two files"))
                .note(both_exist(&flat, &nested))
                .help(RENAME_ONE),
            E::ModuleOrDependency { module, dependency } => {
                Self::new("this import names both a module and a dependency")
                    .note(format!(
                        "`{module}` exists, and the header names a dependency `{dependency}`"
                    ))
                    .help("rename one of them")
            }
            E::PrivateModule { package, module } => Self::new(format!(
                "{} does not export module `{module}`",
                named(&package)
            )),
            E::MissingModule {
                package,
                module,
                similar,
            } => Self::new(format!("{} has no module `{module}`", named(&package)))
                .did_you_mean(similar.as_deref()),
            E::NotExported {
                module,
                name,
                cause,
            } => {
                let error = Self::new(format!("{} does not export `{name}`", named(&module)));
                match cause {
                    NotExportedCause::Private => {
                        error.help(format!("export it from `{module}`: `export {{{name}}}`"))
                    }
                    NotExportedCause::Module => {
                        error.help(format!("import the module: `import {module}.{name}`"))
                    }
                    NotExportedCause::Unknown { similar: None } if module == "faun.host" => {
                        error.note(DEPENDS_ON_TARGET)
                    }
                    NotExportedCause::Unknown { similar: None }
                        if name.starts_with(|first: char| first.is_ascii_uppercase()) =>
                    {
                        error.note(
                            "a tag needs no import, and a constructor is exported with its type",
                        )
                    }
                    NotExportedCause::Unknown { similar } => error.did_you_mean(similar.as_deref()),
                }
            }
            E::RenamedToOtherKind {
                exported,
                local,
                fixed,
                is_rename_needless,
            } => {
                let is_capitalised =
                    |name: &str| name.starts_with(|first: char| first.is_ascii_uppercase());
                let (label, note, kept) = if is_capitalised(&exported) != is_capitalised(&local) {
                    let label = if is_capitalised(&exported) {
                        "this needs an uppercase first letter"
                    } else {
                        "this needs a lowercase first letter"
                    };
                    let note = "types and constructors start with an uppercase letter, values and functions with a lowercase one";
                    (label, note.to_owned(), "keep its first letter's case")
                } else if exported.ends_with('!') {
                    let note = effect_by_name(&exported);
                    ("this needs a `!`", note, "keep its `!`")
                } else {
                    let note = pure_by_name(&exported);
                    ("this cannot have a `!`", note, "leave out the `!`")
                };
                let help = if is_rename_needless {
                    "import it under its own name"
                } else {
                    kept
                };
                Self::new(format!("`{exported}` cannot be renamed to `{local}`"))
                    .label(label)
                    .note(note)
                    .help(format!("{help}: `{{{fixed}}}`"))
            }

            E::RepeatedType { name, .. } => {
                Self::new(format!("this module declares type `{name}` twice"))
                    .label("declared again here")
                    .help(RENAME_ONE)
            }
            E::RepeatedSignature { name, .. } => Self::new(format!("`{name}` has two signatures"))
                .label("written again here")
                .help(REMOVE_ONE),
            E::RepeatedValue { name, .. } => Self::new(format!("value `{name}` is defined twice"))
                .label("defined again here")
                .help(RENAME_ONE),
            E::SignatureBelow { name, .. } => {
                Self::new(format!("the signature of `{name}` is below its definition"))
                    .help(SIGNATURE_PLACE)
            }
            E::SignatureApart { name, .. } => Self::new(format!(
                "the signature of `{name}` is apart from its definition"
            ))
            .help(SIGNATURE_PLACE),
            E::ClausesApart { name, .. } => {
                Self::new(format!("`{name}` has clauses in two places"))
                    .label("this clause is apart from the others")
                    .help("move them together, or rename one of the functions")
            }
            E::ExpectInDefinition { name } => Self::new(format!(
                "this `expect` is inside the definition of `{name}`"
            ))
            .help(format!("move it below the last clause of `{name}`")),
            E::RepeatedConstructor {
                owner, constructor, ..
            } => Self::new(format!("type `{owner}` declares `{constructor}` twice"))
                .label("declared again here")
                .help(RENAME_ONE),
            E::NoConstructors {
                named,
                name,
                module,
            } => {
                let noun = named.noun();
                let verb = if module.is_some() { "import" } else { "export" };
                Self::new(format!("{noun} `{name}` has no constructors to {verb}"))
                    .help(without_constructors(module.as_deref(), &name))
            }
            E::ConstructorAsType { name, module } => {
                Self::new(format!("`{name}` is a constructor, not a type"))
                    .help(without_constructors(Some(&module), &name))
            }
            E::RepeatedInList { list, name, .. } => {
                let list = match list {
                    NameList::Import => "import",
                    NameList::Export => "export",
                };
                Self::new(format!("this {list} names `{name}` twice"))
                    .label("named again here")
                    .help(REMOVE_ONE)
            }
            E::SealedConstructors { name, module: None } => Self::new(format!(
                "this module has no constructors of `{name}` to export"
            ))
            .help(without_constructors(None, &name)),
            E::SealedConstructors {
                name,
                module: Some(module),
            } => Self::new(format!(
                "{} exports `{name}` without its constructors",
                named(&module)
            ))
            .help(without_constructors(Some(&module), &name)),
            E::UnknownExport {
                owner: Some(owner),
                name,
                ..
            } => Self::new(format!("`{name}` is a constructor, not a definition"))
                .help(format!("export it with its type: `export {{{owner}.*}}`")),
            E::UnknownExport { name, similar, .. } => {
                Self::new(format!("unknown name `{name}`")).did_you_mean(similar.as_deref())
            }

            E::ImportedTwice {
                namespace, name, ..
            } => Self::new(format!(
                "this module imports two {}s named `{name}`",
                namespace.noun()
            ))
            .label("imported again here")
            .help("import one of them under another name"),
            E::NameOfModule { name, other, .. } => {
                let error = Self::new(format!(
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
            E::DeclaredInPrelude { namespace, name } => Self::new(in_prelude(namespace, &name))
                .label("this name is taken")
                .note(PRELUDE_SCOPE)
                .help("choose another name"),
            E::ImportedInPrelude { namespace, name } => Self::new(in_prelude(namespace, &name))
                .label("this name is taken")
                .note(PRELUDE_SCOPE)
                .help("import it under another name"),
            E::ModuleInPrelude { name, path } => Self::new(in_prelude(Namespace::Value, &name))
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
            } => Self::new(format!(
                "{} `{name}` is both imported and declared",
                namespace.noun()
            ))
            .label("declared here")
            .help(format!("import it under another name: `{{{renamed}}}`")),
        }
    }
}

fn without_constructors(module: Option<&str>, name: &str) -> String {
    let line = module.map_or_else(|| "export".to_owned(), |module| format!("import {module}"));
    format!("remove the `.*`: `{line} {{{name}}}`")
}

/// Returns the last part of a path if it can be the name of a package.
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

/// Returns the module's name for use in a sentence. The module `faun` is called
/// the standard library, because `faun` alone could mean the command.
pub(crate) fn named(module: &str) -> String {
    if module == "faun" {
        "the standard library".to_owned()
    } else {
        format!("`{module}`")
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
