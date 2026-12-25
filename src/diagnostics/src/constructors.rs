//! Constructors that a type or a module lacks.

use crate::diagnostic::{Advised, HasAdvice, Message, PassError, listed, with_article};

/// The code that a module needs for a constructor that it has not imported.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MissingImport {
    /// `import faun {Succ}`
    pub import: String,
    /// A literal that is usually better than the constructor. For `Zero`, it is
    /// `0`.
    pub literal: Option<&'static str>,
}

#[must_use]
pub fn unknown(owner: &str, tag: &str) -> Message {
    Message::new(format!("type `{owner}` has no constructor `{tag}`")).with_one_fix()
}

/// `tag` is written where a `Result` is needed.
#[must_use]
pub fn wrap_in_error(error: Message, tag: &str) -> Message {
    error.help(format!("return it in an `Error`: `Error({tag})`"))
}

/// The most constructors that a note names.
const FEW: usize = 6;

/// Adds a note that lists the type's constructors, unless there are many.
#[must_use]
pub fn name_constructors(error: Message, constructors: &[&str]) -> Message {
    match constructors {
        [] => error,
        [only] => error.note(format!("its one constructor is `{only}`")),
        few if few.len() <= FEW => {
            error.note(format!("its constructors are {}", listed(few, "and")))
        }
        _ => error,
    }
}

/// A type whose module exports it without its constructors.
#[derive(Clone, Copy, Debug)]
pub struct Sealed<'a> {
    pub owner: &'a str,
    /// The module as an import names it, if this one can import from it.
    pub module: Option<&'a str>,
    /// Whether the package can change what the module exports.
    pub is_own: bool,
    /// Whether the type has a method that takes a value of it.
    pub has_methods: bool,
}

impl Sealed<'_> {
    pub(crate) fn home(self) -> String {
        self.module.map_or_else(
            || format!("the module of `{}`", self.owner),
            crate::modules::named,
        )
    }

    pub(crate) fn explain<E: Advised>(self, error: E) -> E {
        let owner = self.owner;
        error.note(format!(
            "{} exports `{owner}` without its constructors",
            self.home()
        ))
    }

    /// Adds a help that suggests a method of the type, or exporting the
    /// constructors if the package can.
    pub(crate) fn advise<E: Advised>(self, error: E) -> E {
        let owner = self.owner;
        let error = self.explain(error);
        match (self.has_methods, self.is_own) {
            (true, true) => error.help(format!(
                "use a method of `{owner}`, or export its constructors: `export {{{owner}.*}}`"
            )),
            (true, false) => error.help(format!("use a method of `{owner}`")),
            (false, true) => error.help(format!(
                "export its constructors from {}: `export {{{owner}.*}}`",
                self.home()
            )),
            (false, false) => error,
        }
    }
}

#[must_use]
pub fn private(constructor: &str, sealed: Sealed<'_>) -> Message {
    sealed.advise(Message::new(format!(
        "constructor `{constructor}` is private to {}",
        sealed.home()
    )))
}

/// The type has no such constructor, and its module does not export the ones
/// that it has.
#[must_use]
pub fn name_no_constructor(error: Message, sealed: Sealed<'_>) -> Message {
    sealed.explain(error)
}

#[must_use]
pub fn not_imported(constructor: &str, missing: &MissingImport) -> Message {
    import_constructor(Message::new(not_imported_text(constructor)), missing)
}

/// Adds to `error` that the constructor is not imported, which is probably the
/// cause.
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

/// The code writes `T.C`, where the type `T` that has the constructor `C` is
/// not imported.
#[must_use]
pub fn import_type<E: HasAdvice>(error: E, MissingImport { import, literal }: &MissingImport) -> E {
    error.help(literal.map_or_else(
        || format!("import the type: `{import}`"),
        |literal| format!("write `{literal}`, or import the type: `{import}`"),
    ))
}

/// The way that a type's constructors came into scope in a module.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ownership {
    /// Every module imports them.
    Prelude,
    Declared,
    Imported,
}

/// `word` is written as a tag, in a module where it is a constructor of
/// `owner`.
#[derive(Clone, Copy, Debug)]
pub struct OwnedWord<'a> {
    pub word: &'a str,
    pub owner: &'a str,
    pub ownership: Ownership,
    /// The type that lists the word as a tag.
    pub row: &'a str,
    /// The type of the marked code.
    pub found: &'a str,
}

#[must_use]
pub fn owned_word(
    OwnedWord {
        word,
        owner,
        ownership,
        row,
        found,
    }: OwnedWord<'_>,
) -> Message {
    Message::new(format!(
        "`{word}` is a constructor of `{owner}`, not a tag of `{row}`"
    ))
    .label(format!("this is {}", with_article(found)))
    .help(match ownership {
        Ownership::Prelude => {
            format!("rename the tag, since every module imports `{owner}.*`")
        }
        Ownership::Declared => format!("rename the tag, or the constructor of `{owner}`"),
        Ownership::Imported => format!(
            "rename the tag, or import `{owner}` without `.*` and write `{owner}.{word}` for the constructor"
        ),
    })
}
