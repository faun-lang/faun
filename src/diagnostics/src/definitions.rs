//! Mistakes in a definition as a whole, such as a value that needs itself, a
//! member that cannot be derived, or a type that no call determines.

use crate::diagnostic::{Advised, Message, ModuleSite, PassError};

/// `reads` lists the values that lead from `name` back to itself, and ends with
/// `name`.
#[must_use]
pub fn circular_value(name: &str, reads: &[&str]) -> Message {
    let error = Message::new(format!("value `{name}` needs itself"));
    if reads.len() == 1 {
        error.note("a value cannot contain itself, since it is evaluated before anything reads it")
    } else {
        let path: Vec<_> = reads.iter().map(|read| format!("needs `{read}`")).collect();
        error.note(format!("`{name}` {}", path.join(", which ")))
    }
}

/// `expected` is a type `member` could be derived with.
#[must_use]
pub fn underivable(member: &str, expected: &str) -> Message {
    Message::new(format!(
        "the compiler cannot derive `{member}` with this type"
    ))
    .note("a member without clauses is derived")
    .help(format!(
        "write its clauses, or change its type: `{expected}`"
    ))
}

#[must_use]
pub fn equals_and_compare(type_name: &str) -> Message {
    Message::new(format!(
        "`{type_name}` declares both `equals` and `compare`"
    ))
    .note("two values are equal when `compare` returns `Eq`")
    .help("remove `equals`")
}

#[must_use]
pub fn compare_returns_order(type_name: &str) -> Message {
    Message::new(format!(
        "`compare` of `{type_name}` needs to return an `Order`"
    ))
    .note("`==` and `<` read the result of `compare`")
    .help("return `Lt`, `Eq` or `Gt`, or give the method another name")
}

#[must_use]
pub fn growing_recursion(name: &str) -> Message {
    Message::new(format!(
        "this recursive call uses `{name}` at a larger type"
    ))
    .note("the compiler builds a definition for each type, without end")
    .help(format!("pass `{name}` arguments of the same types"))
}

#[must_use]
pub fn undetermined_bound(name: &str, member: &str) -> Message {
    Message::new(format!(
        "`{name}` bounds `{member}` with a type that no call determines"
    ))
    .help("name each of the bound's types in a parameter or the result")
}

#[must_use]
pub fn needs_signature(name: &str) -> Message {
    Message::new(format!("`{name}` needs a signature"))
        .label("the compiler cannot infer a type here")
        .help(format!("write one above the definition: `{name} : … -> …`"))
}

/// `error` is in a dependency. This also marks the definition in the reader's
/// own package that needs that code.
#[must_use]
pub fn needed_by(definition: ModuleSite, error: PassError) -> PassError {
    error.also(
        definition.module,
        definition.span,
        "needed by this definition",
    )
}
