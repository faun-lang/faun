//! Constructors that a type or a module lacks.

use crate::diagnostic::{Advised, Message, PassError};

/// What a module writes to use a constructor it has not imported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MissingImport {
    /// `import std {Succ}`
    pub import: String,
    /// The syntax that nearly always replaces the constructor.
    pub literal: Option<&'static str>,
}

#[must_use]
pub fn unknown(owner: &str, tag: &str) -> Message {
    Message::from(format!("type `{owner}` has no constructor `{tag}`"))
}

#[must_use]
pub fn not_imported(constructor: &str, missing: &MissingImport) -> Message {
    import_constructor(Message::from(not_imported_text(constructor)), missing)
}

/// The constructor explains `error`, which is about something else.
#[must_use]
pub fn because_not_imported(
    error: PassError,
    constructor: &str,
    missing: &MissingImport,
) -> PassError {
    import_constructor(error.note(not_imported_text(constructor)), missing)
}

fn not_imported_text(constructor: &str) -> String {
    format!("constructor `{constructor}` is not imported")
}

fn import_constructor<E: Advised>(
    error: E,
    MissingImport { import, literal }: &MissingImport,
) -> E {
    error.help(literal.map_or_else(
        || format!("import it: `{import}`"),
        |literal| format!("write `{literal}`, or import it: `{import}`"),
    ))
}

/// The constructor is written after the name of its type, which is imported
/// from elsewhere.
#[must_use]
pub fn import_type(error: Message, MissingImport { import, literal }: &MissingImport) -> Message {
    error.help(literal.map_or_else(
        || format!("import the type: `{import}`"),
        |literal| format!("write `{literal}`, or import the type: `{import}`"),
    ))
}

/// How a module comes to own the words of a type's constructors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ownership {
    /// Every module imports them.
    Prelude,
    Declared,
    Imported,
}

/// `word` is written as a tag in a module that owns it through `owner`.
#[must_use]
pub fn owned_word(error: PassError, word: &str, owner: &str, ownership: Ownership) -> PassError {
    error
        .note(format!(
            "`{word}` is `{owner}.{word}` throughout this module, never a tag"
        ))
        .note("a module's own constructors, and those it imports with `.*`, own their words throughout it")
        .help(match ownership {
            Ownership::Prelude => {
                format!("rename the tag: every module imports `{owner}.*`")
            }
            Ownership::Declared => format!(
                "rename the constructor, or, if `{owner}` has no methods, make it an alias of a row: `{owner} = [...]`"
            ),
            Ownership::Imported => format!(
                "rename the tag, or import `{owner}` without `.*` and write `{owner}.{word}` for the constructor"
            ),
        })
}
