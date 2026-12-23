//! Functions used as values, which only a call or an argument can be.

use crate::diagnostic::{Advised, Message, with_article};

pub(crate) const FUNCTION_USE_NOTE: &str = "a function can only be called or passed as an argument";

/// What to store in place of a function.
const DATA_HELP: &str = "store data that says what to do, and give its type a method that does it";

#[must_use]
pub fn stored(ty: &str) -> Message {
    Message::from("this value cannot contain a function")
        .label(format!("this is {}", with_article(ty)))
        .note(FUNCTION_USE_NOTE)
        .help(DATA_HELP)
}

#[must_use]
pub fn named() -> Message {
    Message::from("this binding cannot name a function")
        .label("this is a function")
        .note(FUNCTION_USE_NOTE)
        .help("write the function itself where the name is used")
}

#[must_use]
pub fn in_constructor(constructor: &str) -> Message {
    Message::from(format!(
        "constructor `{constructor}` cannot contain a function"
    ))
    .note(FUNCTION_USE_NOTE)
    .help(DATA_HELP)
}

/// Where the definition `name` gives a function.
#[must_use]
pub fn returned(name: &str) -> Message {
    Message::from(format!("`{name}` cannot return a function"))
        .note(FUNCTION_USE_NOTE)
        .help(format!(
            "add its parameters to those of `{name}`, and return its result"
        ))
}

#[must_use]
pub fn returned_by_callback() -> Message {
    Message::from("this callback cannot return a function").note(FUNCTION_USE_NOTE)
}

/// The definition `name` takes a value that is no function but contains one.
#[must_use]
pub fn in_parameter(name: &str) -> Message {
    Message::from(format!(
        "`{name}` cannot take a value that contains a function"
    ))
    .note(FUNCTION_USE_NOTE)
}

/// The definition `name` returns a value that is no function but contains one.
#[must_use]
pub fn in_result(name: &str) -> Message {
    Message::from(format!(
        "`{name}` cannot return a value that contains a function"
    ))
    .note(FUNCTION_USE_NOTE)
}
