//! Suggestions for errors that have many likely causes.
//!
//! The parser chooses the [`Fix`] separately from the error's message, which
//! comes from another function in this crate. The code that it passes is the
//! reader's own, rewritten as Faun. The code is `None` if it is too long to
//! show.

use crate::diagnostic::{Advised, Message};

/// An instruction to the reader.
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use]
pub struct Fix(String);

impl Fix {
    fn new(help: &str) -> Self {
        Self(help.to_owned())
    }

    pub(super) fn of(self, error: Message) -> Message {
        error.help(self.0)
    }
}

// Definitions.

/// `def f(x)`. `head` is the code without the keyword.
pub fn start_with_function(head: &str, body: Option<&str>) -> Fix {
    let body = body.unwrap_or("…");
    Fix(format!(
        "start with the function's name: `{head} -> {body}`"
    ))
}

/// `let x = …`.
pub fn start_with_name(name: &str, value: Option<&str>) -> Fix {
    let value = value.unwrap_or("…");
    Fix(format!("start with the name: `{name} = {value}`"))
}

/// `let (a, b) = …`.
pub fn start_with_pattern(pattern: &str, value: Option<&str>) -> Fix {
    let value = value.unwrap_or("…");
    Fix(format!("start with the pattern: `{pattern} = {value}`"))
}

/// `type T`.
pub fn start_with_type(name: &str, meaning: Option<&str>) -> Fix {
    let written = meaning.map_or_else(
        || format!("`{name} : …`, or `{name} = …` for another name of a type"),
        |meaning| format!("`{name} = {meaning}`"),
    );
    Fix(format!("start with the type's name: {written}"))
}

/// `enum T`.
pub fn start_with_tags(name: &str, tags: Option<&str>) -> Fix {
    let tags = tags.unwrap_or("A, B");
    Fix(format!("start with the type's name: `{name} : [{tags}]`"))
}

/// `struct T`.
pub fn start_with_record(name: &str, fields: Option<&str>) -> Fix {
    let fields = fields.unwrap_or("field: Type");
    Fix(format!(
        "start with the type's name: `{name} : {{{fields}}}`"
    ))
}

/// `impl T` or `extend T`.
pub fn define_methods(name: &str) -> Fix {
    Fix(format!(
        "write a type's methods in parentheses after it: `{name} : ….( … )`"
    ))
}

/// `trait T` or `interface T`.
pub fn name_bounds(name: &str) -> Fix {
    Fix(format!(
        "name the methods that a type needs: `{name}(a) = where a.method : …`"
    ))
}

// Imports and exports.

/// `module Main`.
pub fn remove_module_name() -> Fix {
    Fix::new("remove the line: a module's name is its file's")
}

/// `from module`.
pub fn import_names(module: &str, names: Option<&str>) -> Fix {
    let names = names.unwrap_or("…");
    Fix(format!(
        "import names from a module: `import {module} {{{names}}}`"
    ))
}

/// `pub name`.
pub fn export_names(name: &str) -> Fix {
    Fix(format!(
        "remove it, and list what the module exports on its own line: `export {{{name}}}`"
    ))
}

// Bindings.

/// `name := …`.
pub fn bind_with_equals(bound: &str, value: Option<&str>) -> Fix {
    let value = value.unwrap_or("…");
    Fix(format!("write `=`: `{bound} = {value}`"))
}

/// `name::…`, where a type follows.
pub fn write_one_colon(name: &str, ty: Option<&str>) -> Fix {
    let ty = ty.unwrap_or("…");
    Fix(format!("write one `:`: `{name} : {ty}`"))
}

/// `name += …`. `value` is the whole new value, such as `name + 1`.
pub fn bind_again(name: &str, value: &str) -> Fix {
    Fix(format!("bind the name again: `{name} = {value}`"))
}

/// `record.field += …`.
pub fn bind_changed_copy(record: &str, path: &str, value: &str) -> Fix {
    Fix(format!(
        "bind a changed copy: `{record} = {{{path}: {value}, *{record}}}`"
    ))
}

/// A line `name == …`.
pub fn bind_with_one_equals(name: &str) -> Fix {
    Fix(format!("bind the name with one `=`: `{name} = …`"))
}

pub fn remove_or_bind() -> Fix {
    Fix::new("remove the line, or bind the value to a name")
}

/// `let name = value in …` or `… where name = value`.
pub fn bind_in_block(bound: Option<&str>) -> Fix {
    Fix(bound.map_or_else(
        || "bind the names above the result, in a block: `-> ( … )`".to_owned(),
        |bound| format!("bind the name above the result, in a block: `-> ( {bound} … )`"),
    ))
}

// Tests and failures.

/// `test "name" (…)` or `assert …`, with the condition it tests.
pub fn write_expect(condition: Option<&str>) -> Fix {
    let condition = condition.unwrap_or("…");
    Fix(format!(
        "write a test on a line outside any function: `expect {condition}`"
    ))
}

/// `throw "text"`.
pub fn return_error(reason: Option<&str>) -> Fix {
    let reason = reason.unwrap_or("…");
    Fix(format!(
        "make an `Error` the function's result: `Error({reason})`"
    ))
}

/// `try { … }`.
pub fn match_result() -> Fix {
    Fix::new(
        "return an `Error` early with `?` after a call, or match its result: `value is (Ok(x) then … Error(e) then …)`",
    )
}

/// `try value`.
pub fn return_early_after(value: Option<&str>) -> Fix {
    let value = value.unwrap_or("value");
    Fix(format!(
        "return an `Error` early with `?` after the value: `{value}?`"
    ))
}

/// `new Point(…)`.
pub fn remove_new(call: Option<&str>) -> Fix {
    let left = call.map_or_else(String::new, |call| format!(": `{call}`"));
    Fix(format!("remove it{left}"))
}

// Conditions, matches and loops.

/// `switch value`.
pub fn match_with_is(value: Option<&str>) -> Fix {
    let value = value.unwrap_or("value");
    Fix(format!(
        "match the value with `is`: `{value} is (pattern then result …)`"
    ))
}

/// `elif`.
pub fn write_another_if() -> Fix {
    Fix::new("write `if`: conditions are tried in order")
}

/// The parts of `for x in xs`: the name `x` and the code of the list.
#[derive(Clone, Debug)]
pub struct Loop<'a> {
    pub item: &'a str,
    pub list: String,
}

/// `for x in xs`.
pub fn map_or_fold(written: Option<Loop<'_>>) -> Fix {
    let Loop { item, list } = written.unwrap_or_else(|| Loop {
        item: "x",
        list: "xs".to_owned(),
    });
    Fix(format!(
        "call a list's method: `{list}.map(|{item}| …)`, `.fold(start, |total, {item}| …)`, or `.each!(|{item}| …)` for an effect"
    ))
}

/// `[… for x in xs]`. `written` is the call of a method, such as
/// `xs.map(|x| …)`.
pub fn map_list(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("xs.map(|x| …)");
    Fix(format!("call a list's method: `{written}`"))
}

pub fn write_recursion() -> Fix {
    Fix::new("write a function that calls itself")
}

// Operators. Each function takes the whole expression, already rewritten with
// Faun's operator.

pub fn write_not(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("!a");
    Fix(format!("write `!` before the value: `{written}`"))
}

/// `a is not b`.
pub fn negate_test(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("!(a is b)");
    Fix(format!("negate the whole test: `{written}`"))
}

pub fn write_and(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a & b");
    Fix(format!("write `&`: `{written}`"))
}

pub fn write_or(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a | b");
    Fix(format!("write `|`: `{written}`"))
}

/// `a xor b`.
pub fn write_xor(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a ^ b");
    Fix(format!("write `^`: `{written}`"))
}

pub fn compare_equal(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a == b");
    Fix(format!("compare with `==`: `{written}`"))
}

pub fn compare_unequal(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a != b");
    Fix(format!("compare with `!=`: `{written}`"))
}

/// `a <> b`, which joins text in some languages and compares in others.
pub fn compare_or_join(compared: Option<&str>, joined: Option<&str>) -> Fix {
    let compared = compared.unwrap_or("a != b");
    let joined = joined.unwrap_or("a.concat(b)");
    Fix(format!(
        "compare with `!=`: `{compared}`, or join with `concat`: `{joined}`"
    ))
}

pub fn write_division(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a / b");
    Fix(format!("write `/`: `{written}`"))
}

pub fn write_remainder(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a % b");
    Fix(format!("write `%`: `{written}`"))
}

/// `//`.
pub fn divide_or_comment(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a / b");
    Fix(format!(
        "divide with `/`: `{written}`, or start a comment with `#`"
    ))
}

/// `a ** b`.
pub fn call_pow(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a.pow(b)");
    Fix(format!("call `pow`: `{written}`"))
}

/// `a ++ b`.
pub fn call_concat(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a.concat(b)");
    Fix(format!(
        "join two lists or strings with `concat`: `{written}`"
    ))
}

/// `a in first..last`.
pub fn test_range(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a is 0..9");
    Fix(format!("test the value with `is`: `{written}`"))
}

/// `a in list`.
pub fn call_contains(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("list.contains(a)");
    Fix(format!("call `contains`: `{written}`"))
}

/// `a as T`. `written` is the conversion as a call, such as `a.to_int()`.
pub fn convert_with_call(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("a.to_int()");
    Fix(format!("convert with a call: `{written}`"))
}

/// `before::after`.
pub fn write_dot(before: &str, after: &str) -> Fix {
    Fix(format!("write `.`: `{before}.{after}`"))
}

/// `x::rest`.
pub fn write_list_with_rest(written: Option<&str>) -> Fix {
    let written = written.unwrap_or("[x, *rest]");
    Fix(format!("write a list with its first elements: `{written}`"))
}

// Calls.

/// `a b` between brackets. `written` is the same code with a comma.
pub fn write_comma(written: Option<&str>) -> Fix {
    let written = written.map_or_else(String::new, |written| format!(": `{written}`"));
    Fix(format!("write a comma between them{written}"))
}

/// `` a `function` b ``.
pub fn call_function(call: &str) -> Fix {
    Fix(format!("call the function: `{call}`"))
}

/// `` a `method` b ``.
pub fn call_method(call: &str) -> Fix {
    Fix(format!("call the method: `{call}`"))
}

/// `a |> f`.
pub fn pass_as_argument(call: Option<&str>) -> Fix {
    let call = call.unwrap_or("f(a)");
    Fix(format!("pass the value as an argument: `{call}`"))
}

/// An effect's name on a line of its own.
pub fn call_effect(effect: &str) -> Fix {
    Fix(format!("call the effect: `{effect}(…)`"))
}

/// `xs.map(…)` on a line of its own, with an effect in its function.
pub fn run_on_each() -> Fix {
    Fix::new("run an effect on each element with `each!`: `.each!(|x| …)`")
}

// Lambdas and strings.

/// `lambda x: …`.
pub fn write_lambda(parameters: Option<&str>, body: Option<&str>) -> Fix {
    let parameters = parameters.unwrap_or("x");
    let body = body.unwrap_or("…");
    Fix(format!(
        "write the parameters between bars: `|{parameters}| {body}`"
    ))
}

/// `` `text` ``.
pub fn write_double_quotes(text: Option<&str>) -> Fix {
    let written = text.map_or_else(String::new, |text| format!(": `\"{text}\"`"));
    Fix(format!("write a string in double quotes{written}"))
}
