//! Operators, lambdas, sections, tuples, ranges and records.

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

#[must_use]
pub fn lambda_needs_parameter() -> Message {
    Message::from("this lambda needs a parameter")
        .help("write `_` for a parameter it does not use: `|_| …`")
}

/// `name = x -> …` in a block.
#[must_use]
pub fn lambda_needs_bars(name: &str, parameters: &str) -> Message {
    Message::from("this lambda needs its parameters between bars")
        .help(format!("write `{name} = |{parameters}| …`"))
}

#[must_use]
pub fn lambda_outside_call() -> Message {
    Message::from("this lambda cannot be used outside a call's arguments")
        .help("pass it to a call, or define a function: `name(x) -> …`")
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
    Message::from("this section cannot be used outside a call's arguments")
        .note(format!(
            "`.{name}` is a section, short for `|x| x.{member}`"
        ))
        .help(format!("write a value before the dot: `value.{member}`"))
}

/// `.0`.
#[must_use]
pub fn section_by_position() -> Message {
    Message::from("this section cannot read a tuple by position")
        .help("destructure the tuple in a lambda: `|(first, _)| first`")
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
    let error = Message::from(format!("this section cannot contain `{operator}`"));
    match lambda {
        Some(SectionLambda { parameter, section }) => error.help(format!(
            "write a lambda: `|{parameter}| {parameter}{section}`"
        )),
        None => error.help("write a lambda: `|x| x.…`"),
    }
}

/// `(a,)`, as a value or a type.
#[must_use]
pub fn tuple_of_one() -> Message {
    Message::from("this tuple has only one member").help("remove the comma: `(a)`")
}

#[must_use]
pub fn range_needs_start() -> Message {
    Message::from("a range starts with a whole number, a character or `_`")
        .help("write the range's ends as literals: `0..9`, `'a'..'z'`, `_..-1`")
}

#[must_use]
pub fn field_needs_value(path: &str) -> Message {
    Message::from(format!("field `{path}` needs a value"))
        .help(format!("write its value after `:`: `{path}: …`"))
}

/// Adds how to write a builder's `_` field to the error for what follows its
/// `_`.
pub fn help_with_wild_field(error: &mut Message) {
    let help = "write the value of a builder's `_` field after `:`: `_: …`";
    error.advice.help.push(help.to_owned());
}
