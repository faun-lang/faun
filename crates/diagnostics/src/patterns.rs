//! Patterns that no value or binding fits.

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

/// The alternatives of a `|` bind a name to types `one` and `other`.
#[must_use]
pub fn one_name_two_types(one: &str, other: &str) -> Message {
    Message::from("this `|` binds one name to two types").label(format!(
        "one alternative binds {}, and another {}",
        with_article(one),
        with_article(other)
    ))
}

/// A pattern that only a clause can test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tested {
    Range,
    String,
    ListEnd,
}

#[must_use]
pub fn lambda_tests(tested: Tested) -> Message {
    Message::from(match tested {
        Tested::Range => "this lambda's parameter cannot test a range",
        Tested::String => "this lambda's parameter cannot test a string",
        Tested::ListEnd => "this lambda's parameter cannot test a list's end",
    })
    .note("a test can fail, and a lambda has no other clause")
    .help("name the argument and test it on a line of its body: `value is P else return …`, or match it: `value is (… then …)`")
}
