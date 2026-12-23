//! What can be wrong with passing a function, and with using one as a value.

use std::fmt;

use crate::diagnostic::{Advised, Message, ModuleSite, PassError};

/// What a function is passed to.
#[derive(Clone, Copy, Debug)]
pub enum Callee<'a> {
    Definition(&'a str),
    Callback,
}

impl fmt::Display for Callee<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Definition(name) => write!(f, "`{name}`"),
            Self::Callback => f.write_str("this callback"),
        }
    }
}

const CALLBACK_NOTE: &str = "only a parameter whose type has `=>` takes an effect";
const CALLBACK_HELP: &str = "pass it to a definition with such a parameter, such as `List.each!`";
const FUNCTION_USE_NOTE: &str = "a function can only be called or passed as an argument";

#[must_use]
pub fn lambda_with_effect(callee: Callee<'_>, effect: &str) -> Message {
    Message::from(format!(
        "{callee} cannot take a lambda that uses the effect `{effect}`"
    ))
    .note(CALLBACK_NOTE)
    .help(CALLBACK_HELP)
}

#[must_use]
pub fn effect_as_argument(callee: Callee<'_>, effect: &str) -> Message {
    Message::from(format!("{callee} cannot take the effect `{effect}`"))
        .note(CALLBACK_NOTE)
        .help(CALLBACK_HELP)
}

/// `callee` passes an effect to the function it is given, which takes none.
#[must_use]
pub fn effect_from_callee(callee: Callee<'_>) -> Message {
    Message::from("this function cannot take the effect it is passed")
        .label(format!("{callee} passes it an effect"))
        .note(CALLBACK_NOTE)
}

#[must_use]
pub fn unmarked_callback() -> Message {
    Message::from("this lambda's callback needs a `!` in its name")
        .note("the callback's type has `=>`")
}

#[must_use]
pub fn marked_callback() -> Message {
    Message::from("this lambda's callback cannot have a `!` in its name")
        .note("the callback's type has no `=>`")
}

#[must_use]
pub fn stored_function() -> Message {
    Message::from("this function cannot be stored in a value")
        .label("this reads a function from a value")
        .note(FUNCTION_USE_NOTE)
}

#[must_use]
pub fn function_as_value() -> Message {
    Message::from("this function cannot be used as a value").note(FUNCTION_USE_NOTE)
}

#[must_use]
pub fn value_as_function() -> Message {
    Message::from("this definition is a value, not a function")
}

/// Blames `call` for `error`, which is in the definition it passes a function.
#[must_use]
pub fn passed_function(call: ModuleSite, error: PassError) -> PassError {
    let mut blamed = Message::from("this call cannot pass a function")
        .at(call.module, call.span)
        .also(
            error.at.module,
            error.at.span,
            "the function is used as a value here",
        );
    blamed.advice.notes = error.advice.notes;
    blamed
}

#[must_use]
pub fn endless_lambdas() -> Message {
    Message::from("this lambda wraps another one in each recursive call")
        .note("the compiler builds a definition for each lambda, without end")
        .help("pass data in place of the lambda, and choose the call from it")
}
