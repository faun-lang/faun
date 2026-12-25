//! Patterns with the wrong number of fields, or with alternatives that do not
//! fit together.

use crate::calls::{Called, miscounted};
use crate::diagnostic::{Advised, Message, with_article};

#[must_use]
pub fn miscounted_fields(constructor: &str, expected: usize, written: usize) -> Message {
    let error = miscounted(Called::Constructor(constructor), expected, written);
    match expected {
        0 => error.help(format!("remove the parentheses: `{constructor}`")),
        _ => error.help(format!(
            "write a pattern for each field: `{constructor}({})`",
            vec!["_"; expected].join(", ")
        )),
    }
}

/// The alternatives of a `|` give one name the types `one` and `other`.
#[must_use]
pub fn one_name_two_types(one: &str, other: &str) -> Message {
    Message::new("this `|` binds one name to two types").label(format!(
        "one alternative binds {}, and another {}",
        with_article(one),
        with_article(other)
    ))
}

/// `|x, A | B| …`, where the second `|` ends the parameters and `B` is read as
/// the body.
///
/// `before` is the code between the first `|` and the last parameter,
/// `pattern` is that parameter, and `alternatives` are the patterns after it.
#[must_use]
pub fn ungrouped_in_lambda(before: &str, pattern: &str, alternatives: &[&str]) -> Message {
    let alternatives = alternatives.join(" | ");
    Message::new("this alternative is outside the lambda's parameter")
        .label("this is read as the lambda's body")
        .help(format!(
            "group the alternatives: `|{before}({pattern} | {alternatives})|`"
        ))
}
