//! Records, and the types that wrap them.

use crate::diagnostic::{Advised, Message, ModuleSite, PassError, with_article};

#[must_use]
pub fn private_field(field: &str, owner: &str) -> Message {
    Message::from(format!("field `{field}` is private to `{owner}`'s module"))
}

/// An update copies a value of the type `owner`, whose fields are private.
#[must_use]
pub fn private_copy(owner: &str) -> Message {
    Message::from(format!(
        "this update cannot copy the fields of type `{owner}`"
    ))
}

#[must_use]
pub fn private_to_module(error: PassError, owner: &str) -> PassError {
    error
        .note(format!(
            "the module of `{owner}` does not export its constructors, so its fields are private to that module"
        ))
        .help(format!(
            "use a method of `{owner}`, or export the constructors: `export {{{owner}.*}}`"
        ))
}

#[must_use]
pub fn read_here(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    field: &str,
) -> PassError {
    error.also(module, span, format!("this reads `{field}`"))
}

/// An update copies a value of the type `owner` outside of `constructor`.
#[derive(Clone, Copy, Debug)]
pub struct WrapperCopy<'a> {
    pub owner: &'a str,
    pub constructor: &'a str,
    /// A field that the update writes.
    pub field: &'a str,
}

#[must_use]
pub fn unnamed_wrapper(
    WrapperCopy {
        owner,
        constructor,
        field,
    }: WrapperCopy<'_>,
) -> Message {
    let owner = with_article(owner);
    Message::from(format!(
        "this update copies {owner} without naming the type it builds"
    ))
    .label(format!("this is {owner}"))
    .note("braces alone build a record, and a wrapper is copied only inside its own constructor")
    .help(format!(
        "wrap the update in `{constructor}(…)`: `{constructor}({{{field}: …, *…}})`"
    ))
}

/// A field is read from the type `owner`, whose one constructor has another
/// name.
#[must_use]
pub fn misnamed_wrapper(error: PassError, owner: &str, constructor: &str) -> PassError {
    error
        .note("a record's fields are read through a constructor named like its type")
        .help(format!(
            "name the constructor `{owner}`, or take the record out first: `{constructor}(fields) = …`"
        ))
}
