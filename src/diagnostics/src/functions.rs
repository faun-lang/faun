//! Mistakes in passing a function, and in using one as a value.

use std::fmt;

use crate::diagnostic::{Advised, Message, ModuleSite, PassError};
use crate::effects::{CALLBACK_HELP, CALLBACK_NOTE};
use crate::function_values::FUNCTION_USE_NOTE;

/// The code that a function is passed to.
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

pub fn lambda_with_effect(callee: Callee<'_>, effect: &str) -> Message {
    Message::new(format!(
        "{callee} cannot take a lambda that uses the effect `{effect}`"
    ))
    .note(CALLBACK_NOTE)
    .help(CALLBACK_HELP)
}

/// The marked lambda uses `effect`, where a pure function is needed.
pub fn lambda_must_be_pure(effect: &str) -> Message {
    Message::new(format!("this lambda cannot use the effect `{effect}`"))
        .note(CALLBACK_NOTE)
        .help(CALLBACK_HELP)
}

pub fn worker_with_resource() -> Message {
    Message::new("this function captures a resource and runs on another thread")
        .note("whoever lent the resource to it may close it before it runs")
        .help("pass the resource to the worker as what it starts with")
}

pub fn state_that_leaves() -> Message {
    Message::new("a `Shared` state is only for the function it is passed to")
        .label("this takes it somewhere else")
        .note("it cannot be returned, kept in another state or used on another thread")
        .help("take what is needed from it with `read!`")
}

pub fn effect_as_argument(callee: Callee<'_>, effect: &str) -> Message {
    Message::new(format!("{callee} cannot take the effect `{effect}`"))
        .note(CALLBACK_NOTE)
        .help(CALLBACK_HELP)
}

/// `callee` passes an effect to its callback, and this callback does not take
/// one.
pub fn effect_from_callee(callee: Callee<'_>) -> Message {
    Message::new("this function cannot take the effect it is passed")
        .label(format!("{callee} passes it an effect"))
        .note(CALLBACK_NOTE)
}

pub fn unmarked_callback() -> Message {
    Message::new("this lambda's callback needs a `!` in its name")
        .note("the callback's type has `=>`")
}

pub fn marked_callback() -> Message {
    Message::new("this lambda's callback cannot have a `!` in its name")
        .note("the callback's type has no `=>`")
}

pub fn stored_function() -> Message {
    Message::new("this function cannot be stored in a value")
        .label("this reads a function from a value")
        .note(FUNCTION_USE_NOTE)
}

pub fn function_as_value() -> Message {
    Message::new("this function cannot be used as a value").note(FUNCTION_USE_NOTE)
}

pub fn value_as_function() -> Message {
    Message::new("this definition is a value, not a function")
}

/// Moves `error` to `call`. The error is in a definition to which `call` passes
/// a function, and the definition may be correct for other calls.
pub fn passed_function(call: ModuleSite, error: PassError) -> PassError {
    let mut blamed = Message::new("this call cannot pass a function")
        .at(call.module, call.span)
        .also(
            error.at.module,
            error.at.span,
            "the function is used as a value here",
        );
    blamed.advice.notes = error.advice.notes;
    blamed
}

pub fn endless_lambdas() -> Message {
    Message::new("this lambda wraps another one in each recursive call")
        .note("the compiler builds a definition for each lambda, without end")
        .help("pass data in place of the lambda, and choose the call from it")
}
