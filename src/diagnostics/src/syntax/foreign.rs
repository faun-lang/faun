//! Code that is written in the way of another language.
//!
//! The code that a function here takes is the reader's own, rewritten as Faun.
//! It is `None` if it is too long to show.

use super::definitions::RowKind;
use super::fixes::Fix;
use crate::diagnostic::{Advised, Message};

include!(concat!(env!("OUT_DIR"), "/foreign.rs"));

/// `//`, `/*` or `--`, where a comment begins.
pub fn comment_mark(mark: &str) -> Message {
    Message::new(format!("`{mark}` cannot start a comment")).help(if mark == "/*" {
        "start each line of the comment with `#`"
    } else {
        "start the comment with `#`"
    })
}

pub fn unknown_keyword(word: &str, fix: Fix) -> Message {
    fix.of(Message::new(format!("unknown keyword `{word}`")))
}

/// `for` or `while`.
pub fn unknown_loop(word: &str, fix: Fix) -> Message {
    let error = Message::new(format!("unknown keyword `{word}`"));
    fix.of(error.note("there are no loops in Faun"))
}

pub fn unknown_operator(operator: &str, fix: Option<Fix>) -> Message {
    let error = Message::new(format!("unknown operator `{operator}`"));
    match fix {
        Some(fix) => fix.of(error),
        None => error,
    }
}

// Conditions.

/// The way to finish a condition that is written `if a {` or `if a:`.
#[derive(Clone, Copy, Debug)]
pub enum Chosen<'a> {
    /// The whole `if`, with its `then` and its `else`.
    Value(Option<&'a str>),
    /// The whole line, which returns early.
    Return(Option<&'a str>),
    /// Either of these, if the code is too long to tell which was meant.
    Either,
}

pub fn condition_without_then(found: &str, chosen: Chosen<'_>) -> Message {
    let error = Message::new(format!("this condition needs `then`, not `{found}`"));
    match chosen {
        Chosen::Value(written) => {
            let written = written.unwrap_or("if a then b else c");
            error.help(format!("write `{written}`"))
        }
        Chosen::Return(written) => {
            let written = written.unwrap_or("if a return b");
            Message::new(format!("this condition needs `return`, not `{found}`"))
                .help(format!("write `{written}`"))
        }
        Chosen::Either => {
            error.help("write `if a then b else c`, or return early with `if a return b`")
        }
    }
}

/// `value is pattern then result`, whose arms have no parentheses.
pub fn arms_without_parentheses(test: Option<&str>) -> Message {
    let error = Message::new("these arms need parentheses");
    match test {
        Some(value) => error.help(format!(
            "write them after `is`: `{value} is (pattern then result …)`"
        )),
        None => error.help("write them after `is`: `value is (pattern then result …)`"),
    }
}

/// The position of a comma after an arm's result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArmComma {
    EndsLine,
    BeforeArm,
}

pub fn arm_with_comma(comma: ArmComma) -> Message {
    Message::new("this arm cannot end with a comma").help(match comma {
        ArmComma::EndsLine => "remove the comma",
        ArmComma::BeforeArm => "remove the comma, and write each arm on its own line",
    })
}

// Imports and exports.

/// `import {a, b}`, or `import {a, b} from module`.
pub fn import_without_module(module: Option<&str>, names: Option<&str>) -> Message {
    let (module, names) = (module.unwrap_or("…"), names.unwrap_or("…"));
    Message::new("this import needs its module before the braces")
        .help(format!("write `import {module} {{{names}}}`"))
}

/// `import "module.fn"`.
pub fn import_of_string(module: Option<&str>) -> Message {
    let error = Message::new("this import needs a module's name, not a string");
    match module {
        Some(module) => error.help(format!("write `import {module} {{…}}`")),
        None => error.help("write its name without quotes: `import … {…}`"),
    }
}

/// `import ./module` or `import package/module`. `module` is the path with
/// dots.
pub fn import_of_path(module: Option<&str>, names: Option<&str>) -> Message {
    let names = names.unwrap_or("…");
    let error = Message::new("this import needs a module's name, not a path");
    match module {
        Some(module) => error.help(format!("write `import {module} {{{names}}}`")),
        None => error.help("write a `.` between its names: `import package.module {…}`"),
    }
}

// Definitions and bindings.

/// `f a b = …`.
pub fn parameters_without_parentheses(
    function: &str,
    parameters: &[&str],
    body: Option<&str>,
) -> Message {
    let parameters = parameters.join(", ");
    let body = body.unwrap_or("…");
    Message::new(format!(
        "function `{function}` needs parentheses around its parameters"
    ))
    .help(format!("write `{function}({parameters}) -> {body}`"))
}

// Types.

/// `List<a>`, `List[a]` or `List a`.
pub fn type_arguments_without_parentheses(name: &str, written: Option<&str>) -> Message {
    let error = Message::new(format!(
        "type `{name}` needs parentheses around its arguments"
    ));
    match written {
        Some(written) => error.help(format!("write `{written}`")),
        None => error.help(format!("write `{name}(…)`")),
    }
}

/// `[A, *Other]` or `{x: A, *other}`.
pub fn row_with_named_rest(row: RowKind, rest: &str) -> Message {
    let (noun, members) = (row.noun(), row.members());
    Message::new(format!("this {noun} cannot include `{rest}`")).help(format!(
        "list its {members} here, or write `*` alone for any others"
    ))
}

// Calls and lambdas.

/// `f (x)`.
pub fn space_before_parenthesis(written: Option<&str>, name: &str) -> Message {
    let error = Message::new("this `(` cannot have a space before it");
    match written {
        Some(written) => error.help(format!("remove the space: `{written}`")),
        None => error.help(format!("remove the space: `{name}(…)`")),
    }
}

/// `Tag(x: a)`, where the tag takes a record.
pub fn named_field_of_tag(name: &str, call: Option<&str>) -> Message {
    let error = Message::new(format!("this argument cannot be named `{name}`"));
    match call {
        Some(call) => error.help(format!("write a record: `{call}`")),
        None => error.help("write a record: `{…}`"),
    }
}

/// `f(name: a)` or `f(name = a)`. `call` is the call without the names.
pub fn named_argument(name: &str, call: Option<&str>) -> Message {
    let error = Message::new(format!("this argument cannot be named `{name}`"));
    match call {
        Some(call) => error.help(format!("write only the values, in order: `{call}`")),
        None => error.help("write only its value"),
    }
}

/// `|x| name = …`, where the value reads `name`. `fold` is the whole line,
/// rewritten to call `fold`.
pub fn lambda_changes_name(name: &str, fold: Option<&str>) -> Message {
    let error = Message::new(format!("this lambda cannot change `{name}`"));
    match fold {
        Some(fold) => error.help(format!("bind it again with `fold`: `{fold}`")),
        None => error.help(format!(
            "bind it again with `fold`: `{name} = xs.fold({name}, |{name}, x| …)`"
        )),
    }
}

// Strings, lists, tuples and records.

/// `f"text {name}"`. `written` is the string with Faun's `${name}`.
pub fn string_with_prefix(written: Option<&str>) -> Message {
    let error = Message::new("this string cannot have an `f` before it");
    match written {
        Some(written) => error.help(format!("write a value as `${{…}}`: `{written}`")),
        None => error.help("remove the `f`, and write a value as `${…}`"),
    }
}

/// The code between the brackets of `value[…]`.
#[derive(Clone, Copy, Debug)]
pub enum Index<'a> {
    /// `xs[i]`.
    Position(&'a str),
    /// `xs[-1]`.
    Last,
    /// `xs[from:to]`.
    Slice {
        from: Option<&'a str>,
        to: Option<&'a str>,
    },
    /// `value["key"]`, whose key could be the name of a field.
    Key {
        key: &'a str,
        field: Option<&'a str>,
    },
    /// A key in a string's `${…}`, which cannot contain another string.
    InterpolatedKey { field: Option<&'a str> },
    /// `xs[i] = new`.
    Assigned { index: &'a str, new: &'a str },
    /// `value["key"] = new`.
    AssignedKey { key: &'a str, new: &'a str },
    /// An index that is too long to show or has several lines.
    Unknown,
}

/// `value[…]`. `written` is all of that code.
pub fn index_in_brackets(written: Option<&str>, value: Option<&str>, index: Index<'_>) -> Message {
    let change = matches!(index, Index::Assigned { .. } | Index::AssignedKey { .. });
    let verb = if change { "change" } else { "read" };
    let part = match index {
        Index::Key { .. } | Index::InterpolatedKey { .. } | Index::AssignedKey { .. } => "a value",
        Index::Slice { .. } => "a part of a list",
        _ => "an element",
    };
    written
        .map_or_else(
            || Message::new(format!("these brackets do not {verb} {part}")),
            |written| Message::new(format!("`{written}` does not {verb} {part}")),
        )
        .help(instead_of_brackets(value.unwrap_or("list"), index))
}

fn instead_of_brackets(value: &str, index: Index<'_>) -> String {
    match index {
        Index::Position(index) => {
            format!("call `get`, which returns a `Result`: `{value}.get({index})`")
        }
        Index::Last => format!("call `last`, which returns a `Result`: `{value}.last()`"),
        Index::Slice { from, to } => {
            let dropped = from.map_or_else(String::new, |from| format!(".drop({from})"));
            let kept = to.map_or_else(String::new, |to| {
                format!(".keep({})", slice_length(from, to))
            });
            format!("call the list's methods: `{value}{dropped}{kept}`")
        }
        Index::Key {
            key,
            field: Some(field),
        } => format!(
            "read a record's field: `{value}.{field}`, or a map's value: `{value}.get({key})`"
        ),
        Index::Key { key, field: None } => {
            format!("call `get`, which returns a `Result`: `{value}.get({key})`")
        }
        Index::InterpolatedKey { field: Some(field) } => format!(
            "read a record's field: `{value}.{field}`, or call a map's `get` on the line above"
        ),
        Index::InterpolatedKey { field: None } => {
            "call a map's `get` on the line above, and name its result here".to_owned()
        }
        Index::Assigned { index, new } => {
            format!("bind a changed copy: `{value} = {value}.set({index}, {new})`")
        }
        Index::AssignedKey { key, new } => {
            format!("bind a changed copy: `{value} = {value}.insert({key}, {new})`")
        }
        Index::Unknown => format!("call `get`, which returns a `Result`: `{value}.get(…)`"),
    }
}

/// Returns `2` for `1` and `3`, or `n - 1` for `1` and `n`.
fn slice_length(from: Option<&str>, to: &str) -> String {
    let Some(from) = from else {
        return to.to_owned();
    };
    match (from.parse::<usize>(), to.parse::<usize>()) {
        (Ok(from), Ok(to)) => to.saturating_sub(from).to_string(),
        _ => format!("{to} - {from}"),
    }
}

/// `pair.0`. `written` is all of that code.
pub fn tuple_position(written: Option<&str>, tuple: Option<&str>, position: &str) -> Message {
    let error = written.map_or_else(
        || Message::new("this number does not read a member of a tuple"),
        |written| Message::new(format!("`{written}` does not read a member of a tuple")),
    );
    let (pattern, _) = position_pattern(position);
    let tuple = tuple.unwrap_or("…");
    error.help(format!(
        "name the members on the line above: `{pattern} = {tuple}`"
    ))
}

/// Returns a pattern that names only the member at `position`, and that name.
/// The tuple may have more members than the pattern.
#[must_use]
pub fn position_pattern(position: &str) -> (&'static str, &'static str) {
    match position {
        "0" => ("(first, _)", "first"),
        "1" => ("(_, second)", "second"),
        "2" => ("(_, _, third)", "third"),
        _ => ("(…)", "…"),
    }
}

/// `[...xs]`, `[..xs]` or `{...record}`. `written` is the same code with a `*`.
pub fn copy_with_dots(dots: &str, written: Option<&str>) -> Message {
    let error = Message::new(format!("this copy needs `*`, not `{dots}`"));
    match written {
        Some(written) => error.help(format!("write `{written}`")),
        None => error.help(format!("write `*` in place of `{dots}`")),
    }
}

/// `{"key": value}` or `{1: value}`. `fields` is a record with the keys as
/// field names, or `None` if they cannot be names.
pub fn record_with_keys(key: &str, entries: Option<&str>, fields: Option<&str>) -> Message {
    let error = Message::new(format!("this field cannot be named `{key}`"));
    let entries = entries.unwrap_or("(…, …)");
    match fields {
        Some(fields) => error.help(format!(
            "build a map: `Map.of_list([{entries}])`, or name the fields of a record: `{{{fields}}}`"
        )),
        None => error.help(format!("build a map: `Map.of_list([{entries}])`")),
    }
}

/// `+a` or `&a`.
pub fn sign_without_value(sign: &str, operand: Option<&str>) -> Message {
    let error = Message::new(format!("this `{sign}` has no value before it"));
    match operand {
        Some(operand) => error.help(format!("remove the `{sign}`: `{operand}`")),
        None => error.help(format!("remove the `{sign}`")),
    }
}
