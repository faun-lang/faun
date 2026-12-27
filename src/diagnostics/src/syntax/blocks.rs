//! The lines of a block, and lines that a block cannot contain.

use super::definitions::NamedFunction;
use super::fixes::Fix;
use crate::diagnostic::{Advised, Message};

include!(concat!(env!("OUT_DIR"), "/blocks.rs"));

/// A block in braces. `line` is its code if that is a single value.
pub fn block_in_braces(line: Option<&str>) -> Message {
    let error = Message::new("this block needs parentheses, not braces");
    match line {
        Some(line) => error.help(format!("write `({line})`")),
        None => error.help("write its lines in parentheses: `( … )`"),
    }
}

pub fn discarded_value(fix: Fix) -> Message {
    let error = Message::new("this expression's result is discarded").label("unused");
    fix.of(error)
}

/// `name.method(…)` on a line of its own. The author may expect it to change
/// `name`.
pub fn discarded_method(name: &str, call: &str) -> Message {
    let error = Message::new("this expression's result is discarded")
        .label("unused")
        .note(format!(
            "the call returns a new value, and `{name}` stays as it was"
        ));
    if call.contains('\n') {
        return error.help(format!("bind the result: `{name} = {name}.…`"));
    }
    error.help(format!("bind the result: `{name} = {call}`"))
}

/// `f = |a, b| …` in a block. `read` lists the names from outside the lambda
/// that its body reads.
pub fn lambda_with_name(function: NamedFunction<'_>, read: &[&str], calls_effect: bool) -> Message {
    let NamedFunction {
        name,
        parameters,
        body,
    } = function;
    let parameters = [&[parameters], read].concat().join(", ");
    let mark = if calls_effect { "!" } else { "" };
    let passed = if read.is_empty() {
        ""
    } else {
        " that is passed what it reads"
    };
    let body = body.unwrap_or("…");
    Message::new("this lambda cannot have a name")
        .note("a lambda can only be an argument of a call")
        .help(format!(
            "write it in the call, or as a function outside the block{passed}: `{name}{mark}({parameters}) -> {body}`"
        ))
}

pub fn expect_in_block(condition: Option<&str>) -> Message {
    let condition = condition.unwrap_or("condition");
    Message::new("this `expect` cannot be inside a body")
        .help("move it below the definition")
        .help(format!(
            "return early where a condition is false: `{condition} else return …`"
        ))
}

/// A line of a block that is not a value.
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

pub fn line_in_tuple(line: BlockLine) -> Message {
    let line = line.noun();
    Message::new(format!("this tuple cannot contain {line}"))
        .help("write it on its own line, above the tuple")
}

pub fn line_in_pattern(line: BlockLine) -> Message {
    let line = line.noun();
    Message::new(format!("this arm's pattern cannot contain {line}"))
}
