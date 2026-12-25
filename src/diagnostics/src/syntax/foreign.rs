//! Code that is written in the way of another language.
//!
//! The code that a function here takes is the reader's own, rewritten as Faun.
//! It is `None` if it is too long to show.

use super::definitions::RowKind;
use super::fixes::Fix;
use crate::diagnostic::{Advised, Message};

/// `//`, `/*` or `--`, where a comment begins.
#[must_use]
pub fn comment_mark(mark: &str) -> Message {
    Message::new(format!("`{mark}` cannot start a comment")).help(if mark == "/*" {
        "start each line of the comment with `#`"
    } else {
        "start the comment with `#`"
    })
}

#[must_use]
pub fn unknown_keyword(word: &str, fix: Fix) -> Message {
    fix.of(Message::new(format!("unknown keyword `{word}`")))
}

/// `for` or `while`.
#[must_use]
pub fn unknown_loop(word: &str, fix: Fix) -> Message {
    let error = Message::new(format!("unknown keyword `{word}`"));
    fix.of(error.note("there are no loops in Faun"))
}

#[must_use]
pub fn unknown_operator(operator: &str, fix: Option<Fix>) -> Message {
    let error = Message::new(format!("unknown operator `{operator}`"));
    match fix {
        Some(fix) => fix.of(error),
        None => error,
    }
}

// Conditions.

/// `a if condition else b`. `written` has the condition first.
#[must_use]
pub fn condition_after_value(written: Option<&str>) -> Message {
    let written = written.unwrap_or("if condition then a else b");
    Message::new("this condition is after its value")
        .help(format!("write the condition first: `{written}`"))
}

/// `if a b else c`. `written` has the missing `then`.
#[must_use]
pub fn condition_before_value(written: Option<&str>) -> Message {
    let written = written.unwrap_or("if a then b else c");
    Message::new("this condition needs `then` after it").help(format!("write `{written}`"))
}

/// `if pattern = value`. `written` is the test with `is`.
#[must_use]
pub fn condition_with_pattern(written: Option<&str>) -> Message {
    let written = written.unwrap_or("value is pattern");
    Message::new("this condition needs `is`, not `=`")
        .help(format!("test the value with `is`: `{written}`"))
}

/// `f(x) | condition = result` or `f(x) when condition -> result`.
#[must_use]
pub fn guard_with_mark(mark: &str, written: Option<&str>) -> Message {
    let written = written.unwrap_or("f(x) if condition then …");
    Message::new(format!("this guard needs `if`, not `{mark}`")).help(format!("write `{written}`"))
}

/// `condition ? a : b`.
#[must_use]
pub fn ternary(written: Option<&str>) -> Message {
    let written = written.unwrap_or("if condition then a else b");
    Message::new("this `?` cannot choose between two values")
        .help(format!("write an `if`: `{written}`"))
}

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

#[must_use]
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

/// `if a = b`.
#[must_use]
pub fn condition_with_equals(written: Option<&str>) -> Message {
    let written = written.unwrap_or("a == b");
    Message::new("this condition needs `==`, not `=`")
        .help(format!("compare with `==`: `{written}`"))
}

/// `value is pattern then result`, whose arms have no parentheses.
#[must_use]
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

#[must_use]
pub fn arm_with_comma(comma: ArmComma) -> Message {
    Message::new("this arm cannot end with a comma").help(match comma {
        ArmComma::EndsLine => "remove the comma",
        ArmComma::BeforeArm => "remove the comma, and write each arm on its own line",
    })
}

// Imports and exports.

/// `import {a, b}`, or `import {a, b} from module`.
#[must_use]
pub fn import_without_module(module: Option<&str>, names: Option<&str>) -> Message {
    let (module, names) = (module.unwrap_or("…"), names.unwrap_or("…"));
    Message::new("this import needs its module before the braces")
        .help(format!("write `import {module} {{{names}}}`"))
}

/// `import "module.fn"`.
#[must_use]
pub fn import_of_string(module: Option<&str>) -> Message {
    let error = Message::new("this import needs a module's name, not a string");
    match module {
        Some(module) => error.help(format!("write `import {module} {{…}}`")),
        None => error.help("write its name without quotes: `import … {…}`"),
    }
}

/// `import ./module` or `import package/module`. `module` is the path with
/// dots.
#[must_use]
pub fn import_of_path(module: Option<&str>, names: Option<&str>) -> Message {
    let names = names.unwrap_or("…");
    let error = Message::new("this import needs a module's name, not a path");
    match module {
        Some(module) => error.help(format!("write `import {module} {{{names}}}`")),
        None => error.help("write a `.` between its names: `import package.module {…}`"),
    }
}

/// `import Module`, where `lowercase` is the name a module could have.
#[must_use]
pub fn import_of_type(name: &str, lowercase: &str) -> Message {
    Message::new(format!("this import needs a module's name, not `{name}`")).help(format!(
        "name what to import from a module: `import {lowercase} {{{name}}}`"
    ))
}

/// `import List`, which every module has.
#[must_use]
pub fn import_of_built_in(name: &str) -> Message {
    Message::new(format!("`{name}` needs no import")).help("remove the line")
}

/// `import module.*`.
#[must_use]
pub fn import_of_everything(module: &str) -> Message {
    Message::new("this import cannot take every name")
        .help(format!("list the names to use: `import {module} {{…}}`"))
}

/// `import std.io as io`. Only a module's names can be used, not the module.
#[must_use]
pub fn import_with_as(module: &str) -> Message {
    Message::new("this import cannot have an `as`")
        .help(format!("import the names to use: `import {module} {{…}}`"))
}

/// `import std.io {a as b}`.
#[must_use]
pub fn imported_name_with_as(name: &str, alias: &str) -> Message {
    Message::new("this name cannot be changed with `as`")
        .help(format!("write `:` for the `as`: `{name}: {alias}`"))
}

/// `import module.{a, b}`.
#[must_use]
pub fn import_with_dot(module: &str, names: Option<&str>) -> Message {
    let names = names.unwrap_or("…");
    Message::new("this import cannot have a `.` before its braces")
        .help(format!("write a space: `import {module} {{{names}}}`"))
}

/// `import module (a, b)`.
#[must_use]
pub fn import_in_parentheses(module: &str, names: Option<&str>) -> Message {
    let names = names.unwrap_or("…");
    Message::new("this import needs its names in braces")
        .help(format!("write `import {module} {{{names}}}`"))
}

/// `export a, b`.
#[must_use]
pub fn export_without_braces(names: Option<&str>) -> Message {
    let names = names.unwrap_or("a, b");
    Message::new("this export needs its names in braces")
        .help(format!("write `export {{{names}}}`"))
}

/// `export f(x) -> …` or `export type T = …`.
#[must_use]
pub fn export_of_definition(name: &str) -> Message {
    Message::new("this export needs its names in braces").help(format!(
        "write it on a line of its own: `export {{{name}}}`"
    ))
}

// Definitions and bindings.

/// `LIMIT = 5`, where `lowercase` is a name for the value.
#[must_use]
pub fn capitalized_value(name: &str, lowercase: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new(format!("`{name}` is a type's name, not a value's")).help(format!(
        "start a value's name with a lowercase letter: `{lowercase} = {value}`"
    ))
}

/// `Type name = value`.
#[must_use]
pub fn type_before_name(ty: &str, name: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new(format!("`{name}` cannot have a type before it"))
        .help(format!("remove `{ty}`: `{name} = {value}`"))
}

/// `a, b = …`, where `grouped` is `(a, b)`.
#[must_use]
pub fn names_without_parentheses(grouped: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new("these names need parentheses").help(format!("write `{grouped} = {value}`"))
}

/// `f(name: Type)`, with the signature that has the types.
#[must_use]
pub fn parameter_with_type(parameter: &str, signature: &str) -> Message {
    Message::new(format!("parameter `{parameter}` cannot have a type")).help(format!(
        "move the types to a line of their own above: `{signature}`"
    ))
}

/// `f(x) {`.
#[must_use]
pub fn function_in_braces(head: &str) -> Message {
    Message::new("this function needs `->` and parentheses, not braces")
        .help(format!("write `{head} -> ( … )`"))
}

/// `f(x) => …` or `f(x): …`.
#[must_use]
pub fn function_with_mark(mark: &str, head: &str, body: Option<&str>) -> Message {
    let body = body.unwrap_or("…");
    Message::new(format!("this function needs `->`, not `{mark}`"))
        .help(format!("write `{head} -> {body}`"))
}

/// `f(x)` above an indented body.
#[must_use]
pub fn function_without_arrow(head: &str) -> Message {
    Message::new("this function needs `->` after its parameters")
        .help(format!("write `{head} -> …`"))
}

/// `name == …`, where a file defines a value.
#[must_use]
pub fn definition_with_two_equals(name: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new("this definition needs `=`, not `==`").help(format!("write `{name} = {value}`"))
}

/// `f a b = …`.
#[must_use]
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

/// `a -> b -> c` or `a, b -> c`.
#[must_use]
pub fn parameter_types_without_parentheses(written: Option<&str>) -> Message {
    let written = written.unwrap_or("(a, b) -> c");
    Message::new("this function's parameters need parentheses")
        .help(format!("group their types: `{written}`"))
}

// Types.

/// `List<a>`, `List[a]` or `List a`.
#[must_use]
pub fn type_arguments_without_parentheses(name: &str, written: Option<&str>) -> Message {
    let error = Message::new(format!(
        "type `{name}` needs parentheses around its arguments"
    ));
    match written {
        Some(written) => error.help(format!("write `{written}`")),
        None => error.help(format!("write `{name}(…)`")),
    }
}

/// `list(Nat)`, where `capitalized` is a type's name.
#[must_use]
pub fn variable_with_arguments(name: &str, capitalized: &str) -> Message {
    Message::new(format!("type variable `{name}` cannot have arguments")).help(format!(
        "start a type's name with a capital letter: `{capitalized}`"
    ))
}

/// `&Str` or `*Str`.
#[must_use]
pub fn type_with_sign(sign: &str) -> Message {
    Message::new(format!("this type cannot have a `{sign}` before it")).help("remove it")
}

/// `()` as a type.
#[must_use]
pub fn empty_parentheses_as_type() -> Message {
    Message::new("`()` is not a type").help("write the empty record: `{}`")
}

/// `() -> result`.
#[must_use]
pub fn function_type_without_parameters(result: Option<&str>) -> Message {
    let result = result.unwrap_or("…");
    Message::new("this function's type needs a parameter")
        .help(format!("write the type of a value: `{result}`"))
}

/// `T : … ( … )` or `T : ….{ … }`.
#[must_use]
pub fn method_block_with_mark(found: &str) -> Message {
    Message::new(format!(
        "this method block needs to begin with `.(`, not `{found}`"
    ))
    .help("write the methods between `.(` and `)`")
}

/// `[A, *Other]` or `{x: A, *other}`.
#[must_use]
pub fn row_with_named_rest(row: RowKind, rest: &str) -> Message {
    let (noun, members) = (row.noun(), row.members());
    Message::new(format!("this {noun} cannot include `{rest}`")).help(format!(
        "list its {members} here, or write `*` alone for any others"
    ))
}

/// `A | B`.
#[must_use]
pub fn alternatives_with_bars(written: Option<&str>) -> Message {
    let written = written.unwrap_or("[A, B]");
    Message::new("these alternatives need brackets, not `|`").help(format!("write `{written}`"))
}

// Calls and lambdas.

/// `assert(a == b)` outside any function.
#[must_use]
pub fn assertion_outside_function(condition: Option<&str>) -> Message {
    let condition = condition.unwrap_or("…");
    Message::new("this line defines nothing")
        .help(format!("write a test with `expect`: `expect {condition}`"))
}

/// `f (x)`.
#[must_use]
pub fn space_before_parenthesis(written: Option<&str>, name: &str) -> Message {
    let error = Message::new("this `(` cannot have a space before it");
    match written {
        Some(written) => error.help(format!("remove the space: `{written}`")),
        None => error.help(format!("remove the space: `{name}(…)`")),
    }
}

/// `f x y` or `Tag {x: a}`, written as a call.
#[must_use]
pub fn call_without_parentheses(call: &str) -> Message {
    Message::new("this call needs parentheses").help(format!("write `{call}`"))
}

/// `Tag(x: a)`, where the tag takes a record.
#[must_use]
pub fn named_field_of_tag(name: &str, call: Option<&str>) -> Message {
    let error = Message::new(format!("this argument cannot be named `{name}`"));
    match call {
        Some(call) => error.help(format!("write a record: `{call}`")),
        None => error.help("write a record: `{…}`"),
    }
}

/// `println "text"`.
#[must_use]
pub fn print_without_parentheses(printed: &str) -> Message {
    Message::new("this call needs parentheses").help(format!(
        "print a line with the host: `host.println!({printed})`"
    ))
}

/// `f(name: a)` or `f(name = a)`. `call` is the call without the names.
#[must_use]
pub fn named_argument(name: &str, call: Option<&str>) -> Message {
    let error = Message::new(format!("this argument cannot be named `{name}`"));
    match call {
        Some(call) => error.help(format!("write only the values, in order: `{call}`")),
        None => error.help("write only its value"),
    }
}

/// `|x| name = …`, where the value reads `name`. `fold` is the whole line,
/// rewritten to call `fold`.
#[must_use]
pub fn lambda_changes_name(name: &str, fold: Option<&str>) -> Message {
    let error = Message::new(format!("this lambda cannot change `{name}`"));
    match fold {
        Some(fold) => error.help(format!("bind it again with `fold`: `{fold}`")),
        None => error.help(format!(
            "bind it again with `fold`: `{name} = xs.fold({name}, |{name}, x| …)`"
        )),
    }
}

/// `x -> …` or `x => …` as an argument.
#[must_use]
pub fn lambda_with_arrow(parameters: &str, body: Option<&str>) -> Message {
    let body = body.unwrap_or("…");
    Message::new("this lambda needs its parameters between bars, without an arrow")
        .help(format!("write `|{parameters}| {body}`"))
}

/// `{ |x| … }`.
#[must_use]
pub fn lambda_in_braces(lambda: Option<&str>) -> Message {
    let lambda = lambda.unwrap_or("|x| …");
    Message::new("this lambda cannot be in braces").help(format!("remove the braces: `{lambda}`"))
}

/// `=>` in a value.
#[must_use]
pub fn misplaced_fat_arrow() -> Message {
    Message::new("this `=>` cannot be outside a type")
}

// Strings, lists, tuples and records.

/// `f"text {name}"`. `written` is the string with Faun's `${name}`.
#[must_use]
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
#[must_use]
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
#[must_use]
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

/// `|p| p.0`. `lambda` names the member in its parameter, such as
/// `|(first, _)| first`.
#[must_use]
pub fn tuple_position_in_lambda(written: &str, lambda: &str) -> Message {
    Message::new(format!("`{written}` does not read a member of a tuple"))
        .help(format!("name the member in the parameter: `{lambda}`"))
}

/// `f(p) -> p.0`. `clause` names the member in its parameter, such as
/// `f((first, _)) -> first`.
#[must_use]
pub fn tuple_position_in_clause(written: &str, clause: &str) -> Message {
    Message::new(format!("`{written}` does not read a member of a tuple"))
        .help(format!("name the member in the parameter: `{clause}`"))
}

/// `expect pair.0 == 3`. `test` is the same test with a pattern.
#[must_use]
pub fn tuple_position_in_expectation(written: &str, test: Option<&str>) -> Message {
    let test = test.unwrap_or("expect pair is (first, _) & first == …");
    Message::new(format!("`{written}` does not read a member of a tuple"))
        .help(format!("test the tuple with a pattern: `{test}`"))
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
#[must_use]
pub fn copy_with_dots(dots: &str, written: Option<&str>) -> Message {
    let error = Message::new(format!("this copy needs `*`, not `{dots}`"));
    match written {
        Some(written) => error.help(format!("write `{written}`")),
        None => error.help(format!("write `*` in place of `{dots}`")),
    }
}

/// `{*record, x: 1}`. `written` has `copied`, the code `*record`, at the end.
#[must_use]
pub fn field_after_copy(copied: &str, written: Option<&str>) -> Message {
    let written = written.unwrap_or("{…, *record}");
    Message::new(format!("this record cannot have fields after `{copied}`"))
        .help(format!("write it last: `{written}`"))
}

/// `{"key": value}` or `{1: value}`. `fields` is a record with the keys as
/// field names, or `None` if they cannot be names.
#[must_use]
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

/// `{field = …}`.
#[must_use]
pub fn field_with_equals(field: &str, value: Option<&str>) -> Message {
    let value = value.unwrap_or("…");
    Message::new(format!("field `{field}` needs `:`, not `=`"))
        .help(format!("write `{field}: {value}`"))
}

/// `{record | field = …}`.
#[must_use]
pub fn update_with(separator: &str, record: &str, fields: Option<&str>) -> Message {
    let fields = fields.unwrap_or("…");
    Message::new(format!("this record cannot be updated with `{separator}`")).help(format!(
        "write the new fields, then the record: `{{{fields}, *{record}}}`"
    ))
}

/// `[x | rest]`. `written` is the same pattern with a `*`.
#[must_use]
pub fn list_rest_with_bar(written: &str) -> Message {
    Message::new("this list pattern needs `*` for its rest, not `|`")
        .help(format!("write `{written}`"))
}

/// `+a` or `&a`.
#[must_use]
pub fn sign_without_value(sign: &str, operand: Option<&str>) -> Message {
    let error = Message::new(format!("this `{sign}` has no value before it"));
    match operand {
        Some(operand) => error.help(format!("remove the `{sign}`: `{operand}`")),
        None => error.help(format!("remove the `{sign}`")),
    }
}
