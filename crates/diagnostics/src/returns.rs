//! Early returns, and bodies that never return.

use crate::diagnostic::{Advised, Message, ModuleSite, PassError};

#[must_use]
pub fn guard_returns() -> Message {
    Message::from("this guard cannot return early").help("return in the clause's body")
}

#[must_use]
pub fn guard_tries() -> Message {
    Message::from("this guard cannot return early with `?`")
        .help("match the `Result` in the clause's body")
}

/// A body with a `?` returns `returned`, which is no `Result`.
#[must_use]
pub fn body_without_result(returned: &str) -> Message {
    Message::from(format!(
        "`?` can return an `Error` early, but this body returns `{returned}`"
    ))
    .help("return a `Result` from this body or match the value with `is`")
}

#[must_use]
pub fn returns_error_early(error: PassError) -> PassError {
    error.note("`?` returns an `Error` early from this body")
}

#[must_use]
pub fn because_of_question_mark(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
) -> PassError {
    error.also(module, span, "this `?` can return an `Error`")
}

#[must_use]
pub fn return_result_itself(error: PassError) -> PassError {
    error
        .unrewritten()
        .help("remove the `?` to return the `Result` itself")
}

/// A line that is only `value?` drops the value.
#[must_use]
pub fn bind_value(error: PassError) -> PassError {
    error.help("bind the value, to `_` where nothing reads it: `_ = …`")
}

/// A value is given where the type is `[]`.
#[must_use]
pub fn end_without_returning(error: PassError) -> PassError {
    error.help("end the body with a call that never returns, such as `host.exit!(0)`")
}
