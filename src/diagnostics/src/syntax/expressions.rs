//! Operators, lambdas, sections, tuples, ranges and records.

use super::foreign::position_pattern;
use crate::diagnostic::{Advised, Message};

/// The three operands of two operators, where they are short enough to show.
pub type Operands<'a> = Option<[&'a str; 3]>;

const LETTERS: [&str; 3] = ["a", "b", "c"];

/// `a < b < c`. A `Bool` has no order, so neither grouping could be meant.
pub fn comparison_of_comparison(first: &str, second: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::new(format!("`{second}` cannot compare the result of `{first}`"))
        .help(format!("write `{a} {first} {b} & {b} {second} {c}`"))
}

/// `a == b == c`. A `Bool` can be compared, so either reading could be meant.
pub fn equality_of_equality(first: &str, second: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::new(format!("`{second}` cannot compare the result of `{first}`")).help(format!(
        "compare each pair: `{a} {first} {b} & {b} {second} {c}`, or group one: `({a} {first} {b}) {second} {c}`"
    ))
}

/// The position of the ordering, such as `<`, when it is beside an equality. In
/// `a < b == c` it is first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ordering {
    First,
    Second,
}

/// `a < b == c`. A `Bool` has no order, so only the ordering can be grouped.
pub fn ordering_beside_equality(
    first: &str,
    second: &str,
    ordering: Ordering,
    operands: Operands<'_>,
) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::new(format!("`{first}` beside `{second}` needs parentheses")).help(match ordering {
        Ordering::First => format!("write `({a} {first} {b}) {second} {c}`"),
        Ordering::Second => format!("write `{a} {first} ({b} {second} {c})`"),
    })
}

pub fn operators_need_parentheses(first: &str, second: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::new(format!("`{first}` beside `{second}` needs parentheses")).help(format!(
        "write `({a} {first} {b}) {second} {c}` or `{a} {first} ({b} {second} {c})`"
    ))
}

/// `a << b << c`. The right operand of a shift is a count, so the help groups
/// the shifts from the left.
pub fn repeated_shift(shift: &str, operands: Operands<'_>) -> Message {
    let [a, b, c] = operands.unwrap_or(LETTERS);
    Message::new(format!("`{shift}` beside `{shift}` needs parentheses"))
        .help(format!("write `({a} {shift} {b}) {shift} {c}`"))
}

/// `()` as a value.
pub fn empty_parentheses() -> Message {
    Message::new("`()` is not a value").help("write the empty record: `{}`")
}

pub fn lambda_needs_parameter() -> Message {
    Message::new("this lambda needs a parameter")
        .help("write `_` for a parameter it does not use: `|_| …`")
}

pub fn lambda_outside_call() -> Message {
    Message::new("this lambda is not an argument of a call")
        .help("define a function, and call it here: `name(x) -> …`")
}

/// The member in a section, such as `.name`, that is not an argument of a call.
#[derive(Clone, Copy, Debug)]
pub enum Member<'a> {
    Field(&'a str),
    Method(&'a str),
}

pub fn section_outside_call(member: Member<'_>) -> Message {
    let (name, member) = match member {
        Member::Field(name) => (name, name.to_owned()),
        Member::Method(name) => (name, format!("{name}(…)")),
    };
    Message::new(format!("`.{name}` needs a value before its dot"))
        .note(format!(
            "it is short for `|x| x.{member}` only as an argument of a call"
        ))
        .help(format!("write the value: `value.{member}`"))
}

/// `.0`.
pub fn section_by_position(position: &str) -> Message {
    let (pattern, name) = position_pattern(position);
    Message::new(format!("`.{position}` does not read a member of a tuple"))
        .help(format!("name the member in a lambda: `|{pattern}| {name}`"))
}

/// The lambda to write in place of a section that contains an operator, such as
/// `|x| x.size + 1` for `.size + 1`.
#[derive(Clone, Copy, Debug)]
pub struct SectionLambda<'a> {
    pub parameter: &'a str,
    /// The section with its operator, from the dot.
    pub section: &'a str,
}

pub fn section_with_operator(operator: &str, lambda: Option<SectionLambda<'_>>) -> Message {
    let error = Message::new(format!("this short lambda cannot contain `{operator}`"));
    match lambda {
        Some(SectionLambda { parameter, section }) => error.help(format!(
            "write its parameter: `|{parameter}| {parameter}{section}`"
        )),
        None => error.help("write its parameter: `|x| x.…`"),
    }
}

/// `(a,)`, as a value or a type, where `alone` is `(a)`.
pub fn tuple_of_one(alone: Option<&str>) -> Message {
    let error = Message::new("this tuple has only one member");
    match alone {
        Some(alone) => error.help(format!("remove the comma: `{alone}`")),
        None => error.help("remove the comma"),
    }
}

/// `{ticks: .add(1) * 2, *m}`. `section` is `.add(1) * 2` if it is short enough
/// to show.
pub fn field_section_with_operator(operator: &str, section: Option<&str>) -> Message {
    let section = section.unwrap_or(".…");
    Message::new(format!("this short update cannot contain `{operator}`")).help(format!(
        "write the old value before the dot: `base.field{section}`"
    ))
}

/// An end of a range that is not a number, a character or `_`.
#[derive(Clone, Copy, Debug)]
pub enum RangeEnd<'a> {
    /// `m..9`. `last` is `None` if the other end could not be read.
    First {
        first: &'a str,
        last: Option<&'a str>,
    },
    /// `0..n`.
    Last { first: &'a str, last: &'a str },
}

/// `is_listed` is true where the range was probably meant as a list of numbers,
/// such as `[0..n]`.
pub fn range_of_values(end: RangeEnd<'_>, is_listed: bool) -> Message {
    let error = match end {
        RangeEnd::First { first, .. } => {
            Message::new(format!("this range cannot start with `{first}`"))
        }
        RangeEnd::Last { last, .. } => Message::new(format!("this range cannot end with `{last}`")),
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

pub fn field_needs_value(path: &str) -> Message {
    Message::new(format!("field `{path}` needs a value"))
        .help(format!("write its value after `:`: `{path}: …`"))
}

/// Adds a help to the error for a builder's field `_` that has no value.
pub fn help_with_wild_field(error: &mut Message) {
    let help = "write a value after `_`, as any other field has: `_: …`";
    error.advice.help.push(help.to_owned());
}
