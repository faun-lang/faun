//! The lines of a block: its values, its bindings, and what cannot be one.

use super::fixes::Fix;
use crate::diagnostic::{Advised, Message};

/// Braces around a block's lines.
#[must_use]
pub fn block_in_braces() -> Message {
    Message::from("this block needs parentheses, not braces")
        .help("write its lines in parentheses: `( … )`")
}

#[must_use]
pub fn discarded_value(fix: Fix) -> Message {
    let error = Message::from("this expression's result is discarded").label("unused");
    fix.of(error)
}

/// `name.method(…)`, whose reader may expect it to change `name`.
#[must_use]
pub fn discarded_method(name: &str, call: &str) -> Message {
    let error = Message::from("this expression's result is discarded")
        .label("unused")
        .note(format!(
            "the call returns a new value, and `{name}` stays as it was"
        ));
    if call.contains('\n') {
        return error.help(format!("bind the result: `{name} = {name}.…`"));
    }
    error.help(format!("bind the result: `{name} = {call}`"))
}

#[must_use]
pub fn binding_outside_block() -> Message {
    Message::from("this binding is outside a block")
        .help("write a body of several lines in parentheses: `-> ( … )`")
}

/// `name : Type = value`.
#[must_use]
pub fn binding_with_type(name: &str) -> Message {
    Message::from("this binding cannot have a type").help(format!("remove the type: `{name} = …`"))
}

/// `name = value else …`.
#[must_use]
pub fn binding_with_else() -> Message {
    Message::from("this binding cannot have an `else`")
        .help("bind the value on this line, and test it on the next")
}

/// `pattern = value else …`.
#[must_use]
pub fn pattern_with_else(pattern: &str, value: &str) -> Message {
    Message::from("this binding cannot have an `else`").help(format!(
        "test the value: `{value} is {pattern} else return …`"
    ))
}

#[must_use]
pub fn definition_in_block() -> Message {
    Message::from("this block cannot contain a definition")
        .help("define the function outside the block")
}

/// A function in a block that a lambda with the same parameters could be.
#[must_use]
pub fn lambda_as_definition(name: &str, parameters: &str) -> Message {
    Message::from("this block cannot contain a definition")
        .help(format!("bind a lambda: `{name} = |{parameters}| …`"))
        .help("define the function outside the block")
}

#[must_use]
pub fn type_in_block() -> Message {
    Message::from("this block cannot contain a type's definition")
        .help("define the type outside the block")
}

#[must_use]
pub fn signature_in_block() -> Message {
    Message::from("this block cannot contain a signature")
        .help("remove it: the types of a block's names are inferred")
}

#[must_use]
pub fn expect_in_block() -> Message {
    Message::from("this `expect` cannot be inside a body")
        .help("move it below the definition")
        .help("return early where a condition is false: `condition else return …`")
}

/// A line of a block that is no value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlockLine {
    Binding,
    EarlyReturn,
}

impl BlockLine {
    const fn noun(self) -> &'static str {
        match self {
            Self::Binding => "a binding",
            Self::EarlyReturn => "an early return",
        }
    }
}

#[must_use]
pub fn line_in_tuple(line: BlockLine) -> Message {
    let line = line.noun();
    Message::from(format!("this tuple cannot contain {line}"))
        .help("write it on its own line, above the tuple")
}

#[must_use]
pub fn line_in_pattern(line: BlockLine) -> Message {
    let line = line.noun();
    Message::from(format!("this arm's pattern cannot contain {line}"))
}
