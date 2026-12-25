//! Records, and the types that wrap them.

use crate::Span;
use crate::constructors::Sealed;
use crate::diagnostic::{Advised, Message, ModuleSite, PassError, Piece, with_article};

#[must_use]
pub fn private_field(field: &str, sealed: Sealed<'_>) -> Message {
    Message::new(format!("field `{field}` is private to {}", sealed.home()))
}

/// An update copies a value of the type, whose fields are private.
#[must_use]
pub fn private_copy(sealed: Sealed<'_>) -> Message {
    Message::new(format!(
        "the fields of `{}` are private to {}",
        sealed.owner,
        sealed.home()
    ))
}

#[must_use]
pub fn private_to_module(error: PassError, sealed: Sealed<'_>) -> PassError {
    sealed.advise(error)
}

#[must_use]
pub fn read_here(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    field: &str,
) -> PassError {
    error.also(module, span, format!("this reads `{field}`"))
}

/// An update such as `{x: 1, *point}` copies a value of the type `owner`, a
/// record that is wrapped in `constructor`. The update is not inside a call of
/// `constructor`.
#[derive(Clone, Copy, Debug)]
pub struct WrapperCopy<'a> {
    pub owner: &'a str,
    pub constructor: &'a str,
    pub copied: ModuleSite,
}

/// The update is not inside a call of any constructor. `update` is its code.
#[must_use]
pub fn unnamed_wrapper(copy: WrapperCopy<'_>, update: Span) -> PassError {
    let WrapperCopy {
        owner,
        constructor,
        copied,
    } = copy;
    let owner = with_article(owner);
    Message::new(format!(
        "this update copies {owner} without naming the type it builds"
    ))
    .label(format!("this is {owner}"))
    .note("braces alone build a record, and a wrapper is copied only inside its own constructor")
    .at(copied.module, copied.span)
    .rewrite(
        "name the type it builds",
        vec![
            Piece::Text(format!("{constructor}(")),
            Piece::Source(update),
            Piece::text(")"),
        ],
    )
}

/// The update is inside a call of a constructor of another type, `built`.
#[must_use]
pub fn other_wrapper(copy: WrapperCopy<'_>, built: &str) -> PassError {
    let WrapperCopy {
        owner,
        constructor,
        copied,
    } = copy;
    let owner = with_article(owner);
    Message::new(format!(
        "this update builds {}, but copies {owner}",
        with_article(built)
    ))
    .label(format!("this is {owner}"))
    .at(copied.module, copied.span)
    .rewrite(
        "take the record out first, and copy `fields`",
        vec![
            Piece::Text(format!("{constructor}(fields) = ")),
            Piece::Source(copied.span),
        ],
    )
}

/// An update writes a path such as `a.b` through a field that is not a record.
#[must_use]
pub fn path_through(field: &str, ty: &str) -> Message {
    Message::new(format!(
        "field `{field}` is {}, not a record",
        with_article(ty)
    ))
}

/// An update writes a path through a field of the type `ty`, which
/// `constructor` builds from a record.
#[must_use]
pub fn path_through_wrapper(field: &str, ty: &str, constructor: &str) -> Message {
    Message::new(format!(
        "a path cannot go through field `{field}`, which is {}",
        with_article(ty)
    ))
    .note(format!(
        "an update of {} names its type: `{constructor}({{…}})`",
        with_article(ty)
    ))
}

/// A field is read from a type whose only constructor contains `count` values.
/// The value at position `at`, from zero, is the record with the field.
#[must_use]
pub fn take_record_out(error: PassError, constructor: &str, at: usize, count: usize) -> PassError {
    let mut held = vec!["_"; count];
    held[at] = "fields";
    error.help(format!(
        "take the record out of `{constructor}` first: `{constructor}({}) = …`",
        held.join(", ")
    ))
}

#[must_use]
pub fn misnamed_wrapper(error: PassError, owner: &str, constructor: &str) -> PassError {
    error
        .note("a record's fields are read through a constructor named like its type")
        .help(format!(
            "name the constructor `{owner}`, or take the record out first: `{constructor}(fields) = …`"
        ))
}
