//! What is written as another language would write it.

use super::fixes::Fix;
use crate::diagnostic::{Advised, Message};

/// `//`, `/*` or `--`, where a comment begins.
#[must_use]
pub fn comment_mark(mark: &str) -> Message {
    Message::from(format!("`{mark}` cannot start a comment")).help(if mark == "/*" {
        "start each line of the comment with `#`"
    } else {
        "start the comment with `#`"
    })
}

#[must_use]
pub fn unknown_keyword(word: &str, fix: Fix) -> Message {
    fix.of(Message::from(format!("unknown keyword `{word}`")))
}

/// `for` or `while`.
#[must_use]
pub fn unknown_loop(word: &str, fix: Fix) -> Message {
    let error = Message::from(format!("unknown keyword `{word}`"));
    fix.of(error.note("there are no loops in Faun"))
}

#[must_use]
pub fn unknown_operator(operator: &str, fix: Option<Fix>) -> Message {
    let error = Message::from(format!("unknown operator `{operator}`"));
    match fix {
        Some(fix) => fix.of(error),
        None => error,
    }
}

/// `a if condition else b`.
#[must_use]
pub fn condition_after_value() -> Message {
    Message::from("this condition is after its value")
        .help("write the condition first: `if condition then a else b`")
}

/// `condition ? a : b`.
#[must_use]
pub fn ternary() -> Message {
    Message::from("`?` cannot choose between two values")
        .help("write an `if`: `if condition then a else b`")
}

/// `=>` in a value.
#[must_use]
pub fn fat_arrow(fix: Option<Fix>) -> Message {
    let error = Message::from("`=>` can only be in a type");
    match fix {
        Some(fix) => fix.of(error),
        None => error,
    }
}
