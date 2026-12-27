//! Code that cannot be a pattern, and patterns that are used as values.

use crate::diagnostic::{Advised, Message};

include!(concat!(env!("OUT_DIR"), "/patterns.rs"));

/// The longest expression that a message quotes.
const LONGEST_SHOWN: usize = 48;

fn not_a_pattern(written: &str) -> Message {
    if written.contains('\n') || written.len() > LONGEST_SHOWN {
        Message::new("this expression is not a pattern")
    } else {
        Message::new(format!("`{written}` is not a pattern"))
    }
}

pub fn value_as_pattern(written: &str) -> Message {
    not_a_pattern(written).note(
        "a pattern is a name, `_`, a constructor, a literal, a range, a list, a record or a tuple",
    )
}

pub fn decimal_as_pattern(written: &str) -> Message {
    not_a_pattern(written).help(format!("compare it in a guard: `x if x == {written}`"))
}

/// A constructor called with no arguments.
pub fn empty_call_as_pattern(written: &str) -> Message {
    not_a_pattern(written).help("remove the parentheses")
}

fn pattern_as_value(written: &str) -> Message {
    Message::new(format!("`{written}` is a pattern, not a value"))
}

/// `_`, as a value.
pub fn wild_as_value() -> Message {
    pattern_as_value("_").help("name the value where it is bound, and write that name here")
}

/// `first..last`, as a value. `listed` is code for a list of its numbers, if
/// they are natural numbers.
pub fn range_as_value(written: &str, listed: Option<&str>) -> Message {
    let error = pattern_as_value(written);
    let test = format!("test a value with it: `x is {written}`");
    match listed {
        Some(listed) => error.help(format!("{test}, or list its numbers: `{listed}`")),
        None => error.help(test),
    }
}

/// `==compared`, as a value.
pub fn comparison_without_left(written: &str, compared: &str) -> Message {
    pattern_as_value(written).help(format!(
        "write a value on both sides to compare: `value == {compared}`"
    ))
}

/// `{a.b: pattern}`, where `path` names each field, the outermost first.
pub fn nested_field_in_pattern(path: &[&str], pattern: Option<&str>) -> Message {
    let mut names = path.iter().rev();
    let last = names.next().copied().unwrap_or("_");
    let innermost = match pattern {
        Some(pattern) if pattern == last => last.to_owned(),
        Some(pattern) => format!("{last}: {pattern}"),
        None => format!("{last}: …"),
    };
    let nested = names.fold(innermost, |inner, name| format!("{name}: {{{inner}, *}}"));
    Message::new("this pattern cannot name a field of a field")
        .help(format!("write a pattern inside the pattern: `{nested}`"))
}
