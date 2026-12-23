//! Operators, lambdas, sections, tuples, ranges and records.

use super::foreign::position_pattern;
use crate::diagnostic::{Advised, Message};

/// The three operands of two operators, where they are short enough to show.
pub type Operands<'a> = Option<[&'a str; 3]>;

const LETTERS: [&str; 3] = ["a", "b", "c"];

/// `a < b < c`. A `Bool` has no order, so neither grouping could be meant.
#[must_use]
pub fn comparison_of_comparison(first: &str, second: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::from(format!("`{second}` cannot compare the result of `{first}`"))
        .help(format!("write `{a} {first} {b} & {b} {second} {c}`"))
}

/// `a == b == c`. A `Bool` can be compared, so either reading could be meant.
#[must_use]
pub fn equality_of_equality(first: &str, second: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::from(format!("`{second}` cannot compare the result of `{first}`")).help(format!(
        "compare each pair: `{a} {first} {b} & {b} {second} {c}`, or group one: `({a} {first} {b}) {second} {c}`"
    ))
}

/// Which of two comparisons side by side puts its operands in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ordering {
    First,
    Second,
}

/// `a < b == c`. A `Bool` has no order, so only the ordering can be grouped.
#[must_use]
pub fn ordering_beside_equality(
    first: &str,
    second: &str,
    ordering: Ordering,
    operands: Operands<'_>,
) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::from(format!("`{first}` beside `{second}` needs parentheses")).help(match ordering {
        Ordering::First => format!("write `({a} {first} {b}) {second} {c}`"),
        Ordering::Second => format!("write `{a} {first} ({b} {second} {c})`"),
    })
}

#[must_use]
pub fn operators_need_parentheses(first: &str, second: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::from(format!("`{first}` beside `{second}` needs parentheses")).help(format!(
        "write `({a} {first} {b}) {second} {c}` or `{a} {first} ({b} {second} {c})`"
    ))
}

/// A shift takes one operand on its right, so a run of one shift groups one
/// way.
#[must_use]
pub fn repeated_shift(shift: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::from(format!("`{shift}` beside `{shift}` needs parentheses"))
        .help(format!("write `({a} {shift} {b}) {shift} {c}`"))
}

/// `()` as a value.
#[must_use]
pub fn empty_parentheses() -> Message {
    Message::from("`()` is not a value").help("write the empty record: `{}`")
}

#[must_use]
pub fn lambda_needs_parameter() -> Message {
    Message::from("this lambda needs a parameter")
        .help("write `_` for a parameter it does not use: `|_| …`")
}

/// `name = x -> …` in a block.
#[must_use]
pub fn lambda_needs_bars(name: &str, parameters: &str, body: Option<&str>) -> Message {
    let body = body.unwrap_or("…");
    Message::from("this lambda needs its parameters between bars, without an arrow")
        .help(format!("write `{name} = |{parameters}| {body}`"))
}

#[must_use]
pub fn lambda_outside_call() -> Message {
    Message::from("this lambda is neither an argument nor bound to a name")
        .note("a lambda can only be passed to a call, or bound to a name in a block")
        .help("define a function, and call it here: `name(x) -> …`")
}

/// The member of a section outside a call.
#[derive(Clone, Copy, Debug)]
pub enum Member<'a> {
    Field(&'a str),
    Method(&'a str),
}

#[must_use]
pub fn section_outside_call(member: Member<'_>) -> Message {
    let (name, member) = match member {
        Member::Field(name) => (name, name.to_owned()),
        Member::Method(name) => (name, format!("{name}(…)")),
    };
    Message::from(format!("`.{name}` needs a value before its dot"))
        .note(format!(
            "it is short for `|x| x.{member}` only as an argument of a call"
        ))
        .help(format!("write the value: `value.{member}`"))
}

/// `.0`.
#[must_use]
pub fn section_by_position(position: &str) -> Message {
    let (pattern, name) = position_pattern(position);
    Message::from(format!("`.{position}` does not read a member of a tuple"))
        .help(format!("name the member in a lambda: `|{pattern}| {name}`"))
}

/// The lambda that says what a section with an operator meant.
#[derive(Clone, Copy, Debug)]
pub struct SectionLambda<'a> {
    pub parameter: &'a str,
    /// The section with its operator, from the dot.
    pub section: &'a str,
}

#[must_use]
pub fn section_with_operator(operator: &str, lambda: Option<SectionLambda<'_>>) -> Message {
    let error = Message::from(format!("this short lambda cannot contain `{operator}`"));
    match lambda {
        Some(SectionLambda { parameter, section }) => error.help(format!(
            "write its parameter: `|{parameter}| {parameter}{section}`"
        )),
        None => error.help("write its parameter: `|x| x.…`"),
    }
}

/// `(a,)`, as a value or a type, where `alone` is `(a)`.
#[must_use]
pub fn tuple_of_one(alone: Option<&str>) -> Message {
    let error = Message::from("this tuple has only one member");
    match alone {
        Some(alone) => error.help(format!("remove the comma: `{alone}`")),
        None => error.help("remove the comma"),
    }
}

/// The end of a range that no number, character or `_` is.
#[derive(Clone, Copy, Debug)]
pub enum RangeEnd<'a> {
    /// `m..9`, whose other end is known where it was read.
    First {
        first: &'a str,
        last: Option<&'a str>,
    },
    /// `0..n`.
    Last { first: &'a str, last: &'a str },
}

/// `is_listed` where the range is alone in a list, `[0..n]`.
#[must_use]
pub fn range_of_values(end: RangeEnd<'_>, is_listed: bool) -> Message {
    let error = match end {
        RangeEnd::First { first, .. } => {
            Message::from(format!("this range cannot start with `{first}`"))
        }
        RangeEnd::Last { last, .. } => {
            Message::from(format!("this range cannot end with `{last}`"))
        }
    };
    let error = error.note("the ends of a range are numbers, characters or `_`");
    let (first, last) = match end {
        RangeEnd::First { first, last } => (first, last.unwrap_or("…")),
        RangeEnd::Last { first, last } => (first, last),
    };
    if is_listed && first == "0" {
        return error.help(format!(
            "list the numbers below `{last}`: `List.range({last})`"
        ));
    }
    if is_listed && first.bytes().all(|byte| byte.is_ascii_digit()) {
        return error.help(format!(
            "list the numbers from `{first}` that are below `{last}`: `List.range({last}).drop({first})`"
        ));
    }
    error.help(if last == "_" {
        format!("compare in a guard: `x if x >= {first}`")
    } else if first == "_" {
        format!("compare in a guard: `x if x <= {last}`")
    } else {
        format!("compare in a guard: `x if x >= {first} & x <= {last}`")
    })
}

#[must_use]
pub fn field_needs_value(path: &str) -> Message {
    Message::from(format!("field `{path}` needs a value"))
        .help(format!("write its value after `:`: `{path}: …`"))
}

/// Adds how to write a builder's `_` field to the error for what follows its
/// `_`.
pub fn help_with_wild_field(error: &mut Message) {
    let help = "write a value after `_`, as any other field has: `_: …`";
    error.advice.help.push(help.to_owned());
}
