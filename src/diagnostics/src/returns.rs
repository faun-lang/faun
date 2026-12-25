//! Early returns, and bodies that never return.

use crate::Span;
use crate::diagnostic::{Advised, Message, ModuleSite, PassError, Piece, Rewrite, with_article};

#[must_use]
pub fn expectation_tries() -> Message {
    Message::new("`?` cannot return early from an `expect`")
        .help("compare the whole `Result`: `result.map(f) == Ok(value)`")
}

/// A body with a `?` returns `returned`, which is not a `Result`.
#[must_use]
pub fn body_without_result(returned: &str) -> Message {
    if returned == "[]" {
        return Message::new("`?` can return an `Error` early, but this body never returns")
            .help("leave with an exit instead: `result is Ok(value) else return host.exit!(1)`");
    }
    Message::new(format!(
        "`?` can return an `Error` early, but this body returns `{returned}`"
    ))
    .help("return a `Result` from this body or match the value with `is`")
}

/// A `?` follows a value of the type `ty`.
#[must_use]
pub fn not_a_result(ty: &str) -> Message {
    Message::new(format!(
        "this value is {}, not a `Result`",
        with_article(ty)
    ))
    .help("remove the `?`")
}

/// A `?` returns an `Error` of another type than the body does.
#[must_use]
pub fn returns_other_error(found: &str, expected: &str) -> Message {
    Message::new(format!(
        "this `?` returns {} error, not {} error",
        with_article(found),
        with_article(expected)
    ))
}

#[must_use]
pub fn convert_error(result: Span) -> Rewrite {
    Rewrite {
        help: "convert the error first".to_owned(),
        code: vec![Piece::Receiver(result), Piece::text(".map_error(…)?")],
    }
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
        .retitled("`?` can return an `Error` early, so this body returns a `Result`")
        .help("remove the `?` to return the `Result` itself")
}

/// The error of `result` has a tag that the signature does not name.
#[must_use]
pub fn name_or_convert_error(error: PassError, result: Span) -> PassError {
    error.rewritten(Rewrite {
        help: "name the tag in the signature, or replace the error".to_owned(),
        code: vec![Piece::Receiver(result), Piece::text(".set_error(…)?")],
    })
}

/// A line that is only `value?` drops the value.
#[must_use]
pub fn bind_value(error: PassError) -> PassError {
    error.help("bind the value, to `_` where nothing reads it: `_ = …`")
}

/// A body returns a value, but its type is `[]`, so it should never return.
#[must_use]
pub fn end_without_returning(error: PassError) -> PassError {
    error.help("end the body with a call that never returns, such as `host.exit!(0)`")
}
