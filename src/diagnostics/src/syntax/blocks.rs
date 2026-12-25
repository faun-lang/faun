//! The lines of a block, and lines that a block cannot contain.

use super::definitions::NamedFunction;
use super::fixes::Fix;
use crate::diagnostic::{Advised, Message};

/// A block in braces. `line` is its code if that is a single value.
#[must_use]
pub fn block_in_braces(line: Option<&str>) -> Message {
    let error = Message::new("this block needs parentheses, not braces");
    match line {
        Some(line) => error.help(format!("write `({line})`")),
        None => error.help("write its lines in parentheses: `( … )`"),
    }
}

#[must_use]
pub fn discarded_value(fix: Fix) -> Message {
    let error = Message::new("this expression's result is discarded").label("unused");
    fix.of(error)
}

/// `name.method(…)` on a line of its own. The author may expect it to change
/// `name`.
#[must_use]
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

#[must_use]
pub fn binding_outside_block() -> Message {
    Message::new("this body needs parentheses to contain a binding")
        .help("write a body of several lines in parentheses: `-> ( … )`")
}

/// `expect a = b`. `written` is the comparison with `==`.
#[must_use]
pub fn expect_with_equals(written: Option<&str>) -> Message {
    let written = written.unwrap_or("a == b");
    Message::new("this `expect` needs `==`, not `=`")
        .help(format!("compare with `==`: `{written}`"))
}

/// `name : Type = value`.
#[must_use]
pub fn binding_with_type(name: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new("this binding cannot have a type")
        .help(format!("remove the type: `{name} = {value}`"))
}

/// `name = value else …`.
#[must_use]
pub fn binding_with_else() -> Message {
    Message::new("this binding cannot have an `else`")
        .help("bind the value on this line, and test it on the next")
}

/// `pattern = value else early_return`.
#[must_use]
pub fn pattern_with_else(pattern: &str, value: &str, early_return: Option<&str>) -> Message {
    let early_return = early_return.unwrap_or("return …");
    Message::new("this binding cannot have an `else`").help(format!(
        "test the value: `{value} is {pattern} else {early_return}`"
    ))
}

/// `record.path = value`.
#[must_use]
pub fn field_bound_again(record: &str, path: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new(format!("this binding cannot change `{record}.{path}`")).help(format!(
        "bind a changed copy: `{record} = {{{path}: {value}, *{record}}}`"
    ))
}

#[must_use]
pub fn definition_in_block() -> Message {
    Message::new("this block cannot contain a definition")
        .help("define the function outside the block")
}

/// `f = |a, b| …` in a block. `read` lists the names from outside the lambda
/// that its body reads.
#[must_use]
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

#[must_use]
pub fn type_in_block() -> Message {
    Message::new("this block cannot contain a type's definition")
        .help("define the type outside the block")
}

#[must_use]
pub fn signature_in_block() -> Message {
    Message::new("this block cannot contain a signature")
        .help("remove it: the types of a block's names are inferred")
}

#[must_use]
pub fn expect_in_block(condition: Option<&str>) -> Message {
    let condition = condition.unwrap_or("condition");
    Message::new("this `expect` cannot be inside a body")
        .help("move it below the definition")
        .help(format!(
            "return early where a condition is false: `{condition} else return …`"
        ))
}

/// `import name` or `export {…}` as a block's line.
#[must_use]
pub fn module_line_in_block(keyword: &str) -> Message {
    Message::new(format!("this `{keyword}` cannot be inside a body"))
        .help("move it to the top of the file")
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

#[must_use]
pub fn line_in_tuple(line: BlockLine) -> Message {
    let line = line.noun();
    Message::new(format!("this tuple cannot contain {line}"))
        .help("write it on its own line, above the tuple")
}

#[must_use]
pub fn line_in_pattern(line: BlockLine) -> Message {
    let line = line.noun();
    Message::new(format!("this arm's pattern cannot contain {line}"))
}
