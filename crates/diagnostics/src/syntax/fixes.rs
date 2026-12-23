//! What to type instead, where one error has many likely causes.
//!
//! The parser finds the [`Fix`] apart from the error it helps, which another
//! function here words.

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

/// `def f(x)`.
pub fn start_with_function(name: &str) -> Fix {
    Fix(format!("start with the function's name: `{name}(…) -> …`"))
}

/// `let x = …`.
pub fn start_with_name(name: &str) -> Fix {
    Fix(format!("start with the name: `{name} = …`"))
}

/// `let (a, b) = …`.
pub fn start_with_pattern() -> Fix {
    Fix::new("start with the pattern: `(a, b) = …`")
}

/// `type T`.
pub fn start_with_type(name: &str) -> Fix {
    Fix(format!(
        "start with the type's name: `{name} : …`, or `{name} = …` for an alias"
    ))
}

/// `enum T`.
pub fn start_with_tags(name: &str) -> Fix {
    Fix(format!("start with the type's name: `{name} : [A, B]`"))
}

/// `struct T`.
pub fn start_with_record(name: &str) -> Fix {
    Fix(format!(
        "start with the type's name: `{name} : {{field: Type}}`"
    ))
}

/// `Type name = …`.
pub fn remove_type(name: &str) -> Fix {
    Fix(format!("remove the type: `{name} = …`"))
}

/// `name == …`.
pub fn define_with_one_equals(name: &str) -> Fix {
    Fix(format!("define a value with one `=`: `{name} = …`"))
}

/// `f(x: Type)`.
pub fn write_signature(function: &str) -> Fix {
    Fix(format!(
        "write the types in a signature above the function: `{function} : (…) -> …`"
    ))
}

/// `f(x) {`.
pub fn write_arrow_and_body() -> Fix {
    Fix::new("write `->`, and the body in parentheses: `-> ( … )`")
}

/// `f(x) => …`.
pub fn write_arrow() -> Fix {
    Fix::new("write `->` before a function's body: `f(x) -> …`")
}

/// `f a b = …`.
pub fn group_parameters(function: &str, parameters: &[&str]) -> Fix {
    let parameters = parameters.join(", ");
    Fix(format!(
        "write the parameters in parentheses: `{function}({parameters}) -> …`"
    ))
}

/// `a -> b -> c`, where every type is one name.
pub fn group_parameter_types(parameters: &[&str], result: &str) -> Fix {
    let parameters = parameters.join(", ");
    Fix(format!(
        "write the parameters in parentheses: `({parameters}) -> {result}`"
    ))
}

/// `a -> List(b) -> c`.
pub fn group_other_parameter_types() -> Fix {
    Fix::new("write the parameters in parentheses: `(a, b) -> c`")
}

// Imports and exports.

/// `from module`.
pub fn import_names() -> Fix {
    Fix::new("import names from a module: `import module {a, b}`")
}

/// `pub name`.
pub fn export_names() -> Fix {
    Fix::new("list what the module exports: `export {a, b}`")
}

/// `import {a, b}`.
pub fn name_module_first() -> Fix {
    Fix::new("write the module before the braces: `import module {a, b}`")
}

/// `import module.{a, b}`.
pub fn separate_module(module: &str) -> Fix {
    Fix(format!(
        "write a space in place of the `.`: `import {module} {{…}}`"
    ))
}

/// `import module (a, b)`.
pub fn brace_imports() -> Fix {
    Fix::new("write the names in braces: `import module {a, b}`")
}

/// `export a, b`.
pub fn brace_exports() -> Fix {
    Fix::new("write the names in braces: `export {a, b}`")
}

// Bindings.

/// `a, b = …`, where `grouped` is `(a, b)`.
pub fn group_names(grouped: &str) -> Fix {
    Fix(format!("write the names in parentheses: `{grouped} = …`"))
}

/// `name := …`.
pub fn bind_with_equals(bound: &str) -> Fix {
    Fix(format!("write `=`: `{bound} = …`"))
}

/// `name::…`, where a type follows.
pub fn write_one_colon(name: &str) -> Fix {
    Fix(format!("write one `:`: `{name} : …`"))
}

/// `name++`.
pub fn bind_incremented(name: &str) -> Fix {
    Fix(format!("bind the name again: `{name} = {name} + 1`"))
}

/// `name += …`.
pub fn bind_again(name: &str, operator: &str) -> Fix {
    Fix(format!(
        "bind the name again: `{name} = {name} {operator} …`"
    ))
}

/// A line `name == …`.
pub fn bind_with_one_equals(name: &str) -> Fix {
    Fix(format!("bind the name with one `=`: `{name} = …`"))
}

pub fn remove_or_bind() -> Fix {
    Fix::new("remove the line, or bind the value to a name")
}

// Conditions, matches and loops.

/// `switch value`.
pub fn match_with_is() -> Fix {
    Fix::new("match the value with `is`: `value is (pattern then result …)`")
}

pub fn group_arms() -> Fix {
    Fix::new("write the arms after `is` in parentheses: `value is (pattern then result …)`")
}

/// `pattern => …`.
pub fn write_then_in_arm() -> Fix {
    Fix::new("write `then` before an arm's result: `pattern then …`")
}

/// `pattern then result,`.
pub fn separate_arms_by_lines() -> Fix {
    Fix::new("remove the comma, and write each arm on its own line")
}

/// `elif`.
pub fn write_another_if() -> Fix {
    Fix::new("write `if`: conditions are tried in order")
}

/// `if a {`.
pub fn write_then_and_else() -> Fix {
    Fix::new("write `if a then b else c`")
}

/// `if a {` where a line begins.
pub fn write_then_or_return() -> Fix {
    Fix::new("write `if a then b else c`, or return early with `if a return b`")
}

/// `for x in xs`.
pub fn map_or_fold() -> Fix {
    Fix::new("call a list's method: `xs.map(|x| …)` or `xs.fold(start, |total, x| …)`")
}

/// `[… for x in xs]`.
pub fn map_list() -> Fix {
    Fix::new("call a list's method: `xs.map(|x| …)`")
}

pub fn write_recursion() -> Fix {
    Fix::new("write a function that calls itself")
}

pub fn call_method_or_write_recursion() -> Fix {
    Fix::new("call a list's method, or write a function that calls itself")
}

// Operators.

pub fn write_not() -> Fix {
    Fix::new("write `!` before the value: `!a`")
}

/// `a is not b`.
pub fn negate_test() -> Fix {
    Fix::new("negate the whole test: `!(a is b)`")
}

pub fn write_and() -> Fix {
    Fix::new("write `&`: `a & b`")
}

pub fn write_or() -> Fix {
    Fix::new("write `|`: `a | b`")
}

pub fn compare_equal() -> Fix {
    Fix::new("compare with `==`: `a == b`")
}

pub fn compare_unequal() -> Fix {
    Fix::new("compare with `!=`: `a != b`")
}

pub fn write_division() -> Fix {
    Fix::new("write `/`: `a / b`")
}

pub fn write_remainder() -> Fix {
    Fix::new("write `%`: `a % b`")
}

/// `//`.
pub fn divide_or_comment() -> Fix {
    Fix::new("divide with `/`, or start a comment with `#`")
}

/// `a ** b`.
pub fn call_pow() -> Fix {
    Fix::new("call `pow`: `a.pow(b)`")
}

/// `a ++ b`.
pub fn call_concat() -> Fix {
    Fix::new("join two lists or strings with `concat`: `a.concat(b)`")
}

/// `+a`.
pub fn remove_plus() -> Fix {
    Fix::new("remove the `+`")
}

/// `before::after`.
pub fn write_dot(before: &str, after: &str) -> Fix {
    Fix(format!("write `.`: `{before}.{after}`"))
}

/// `x::rest`.
pub fn write_list_with_rest() -> Fix {
    Fix::new("write a list with its first elements: `[x, *rest]`")
}

// Calls.

/// `` a `function` b ``.
pub fn call_function(function: &str) -> Fix {
    Fix(format!("call the function: `{function}(a, b)`"))
}

/// `a |> f`.
pub fn pass_as_argument() -> Fix {
    Fix::new("pass the value as an argument: `f(a)`")
}

/// `f (`.
pub fn close_up_call(function: &str) -> Fix {
    Fix(format!(
        "write the `(` straight after the name: `{function}(…)`"
    ))
}

/// `f x y`.
pub fn group_arguments(function: &str, arguments: &[&str]) -> Fix {
    let arguments = arguments.join(", ");
    Fix(format!(
        "write a call's arguments in parentheses: `{function}({arguments})`"
    ))
}

pub fn print_a_line() -> Fix {
    Fix::new("print a line with the host: `host.println!(…)`")
}

/// An effect's name on a line of its own.
pub fn call_effect(effect: &str) -> Fix {
    Fix(format!("call the effect: `{effect}(…)`"))
}

/// `called(host)`.
pub fn call_as_effect(called: &str) -> Fix {
    Fix(format!("call an effect with its `!`: `{called}!(…)`"))
}

// Lambdas.

/// `(a, b) => …`.
pub fn write_bars(parameters: &str) -> Fix {
    Fix(format!("write a lambda between bars: `|{parameters}| …`"))
}

/// `lambda x`.
pub fn write_parameters_in_bars() -> Fix {
    Fix::new("write the parameters between bars: `|x| …`")
}

/// `{ |x| … }`.
pub fn remove_lambda_braces() -> Fix {
    Fix::new("write a lambda without braces: `|x| …`")
}

// Types.

/// `List<A>`.
pub fn group_type_arguments(name: &str) -> Fix {
    Fix(format!(
        "write a type's arguments in parentheses: `{name}(…)`"
    ))
}

/// `A | B`.
pub fn write_tag_row() -> Fix {
    Fix::new("write alternatives as a row of tags: `[A, B]`")
}

// Strings, lists, tuples and records.

/// `` `text` ``.
pub fn write_double_quotes() -> Fix {
    Fix::new("write a string in double quotes: `\"text\"`")
}

/// `f"text"`.
pub fn write_splice() -> Fix {
    Fix::new("remove the `f`, and write a value as `${…}`")
}

/// `xs[…]`, where the list may have no name.
pub fn call_get(list: Option<&str>) -> Fix {
    let list = list.unwrap_or("list");
    Fix(format!("call `get` to read an element: `{list}.get(…)`"))
}

/// `pair.0`.
pub fn destructure_tuple() -> Fix {
    Fix::new("destructure a tuple with a pattern: `(first, _) = …`")
}

/// `[…list]`.
pub fn copy_list() -> Fix {
    Fix::new("write `*` to copy the rest: `[x, *list]`")
}

/// `{…record}`.
pub fn copy_record() -> Fix {
    Fix::new("write `*` to copy the rest: `{x: 1, *record}`")
}

/// `{field = …}`.
pub fn write_field_colon(field: &str) -> Fix {
    Fix(format!("write a field's value after `:`: `{field}: …`"))
}

/// `{record | field = …}`.
pub fn write_update(field: &str, record: &str) -> Fix {
    Fix(format!(
        "write the new fields, then the record: `{{{field}: …, *{record}}}`"
    ))
}
