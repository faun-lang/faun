//! Patterns that match nothing or match no value, and values written as
//! patterns.

use crate::diagnostic::{Advised, Message};

/// A message quotes no longer an expression than this.
const LONGEST_SHOWN: usize = 48;

fn not_a_pattern(written: &str) -> Message {
    if written.contains('\n') || written.len() > LONGEST_SHOWN {
        Message::from("this expression is not a pattern")
    } else {
        Message::from(format!("`{written}` is not a pattern"))
    }
}

#[must_use]
pub fn value_as_pattern(written: &str) -> Message {
    not_a_pattern(written).note(
        "a pattern is a name, `_`, a constructor, a literal, a range, a list, a record or a tuple",
    )
}

#[must_use]
pub fn decimal_as_pattern(written: &str) -> Message {
    not_a_pattern(written).help(format!("compare it in a guard: `x if x == {written}`"))
}

/// A constructor called with no arguments.
#[must_use]
pub fn empty_call_as_pattern(written: &str) -> Message {
    not_a_pattern(written).help("remove the parentheses")
}

/// `_` or a range, as a value.
#[must_use]
pub fn pattern_as_value(written: &str) -> Message {
    Message::from(format!("`{written}` is a pattern, not a value"))
}

/// `==compared`, as a value.
#[must_use]
pub fn comparison_without_left(written: &str, compared: &str) -> Message {
    pattern_as_value(written).help(format!(
        "write a value on both sides to compare: `value == {compared}`"
    ))
}

/// A list's `*` alone, as a value.
#[must_use]
pub fn star_needs_list() -> Message {
    Message::from("this `*` needs a list after it").help("write the list to copy: `[x, *list]`")
}

/// A record's `*` alone, as a value.
#[must_use]
pub fn star_needs_record() -> Message {
    Message::from("this `*` needs a record after it")
        .help("write the record to copy: `{x: 1, *record}`")
}

#[must_use]
pub fn range_without_ends() -> Message {
    Message::from("this range has no start and no end").help("write `_` to match every value")
}

#[must_use]
pub fn reversed_range(first: &str, last: &str) -> Message {
    Message::from(format!("range `{first}..{last}` is reversed"))
        .label("this matches nothing")
        .help(format!("write the smaller end first: `{last}..{first}`"))
}

#[must_use]
pub fn splice_in_pattern() -> Message {
    Message::from("this string pattern cannot contain `${…}`")
        .help("name the string, and compare it in a guard")
}

#[must_use]
pub fn second_star_in_pattern() -> Message {
    Message::from("this list pattern cannot contain a second `*`")
        .note("which elements each `*` matches would be ambiguous")
}

/// `{x, *rest}`.
#[must_use]
pub fn named_record_rest() -> Message {
    Message::from("this record pattern cannot name its rest")
        .help("write `*` alone to ignore the other fields: `{x, *}`")
}

/// `{_: pattern}`.
#[must_use]
pub fn wild_field_in_pattern() -> Message {
    Message::from("this pattern cannot match a field named `_`")
        .help("name the field, or match the fields not named with `*`")
}

/// `{a.b: pattern}`, where `path` names each field, the outermost first.
#[must_use]
pub fn nested_field_in_pattern(path: &[&str]) -> Message {
    let nested = path
        .iter()
        .rev()
        .map(|&name| name.to_owned())
        .reduce(|inner, name| format!("{name}: {{{inner}, *}}"))
        .unwrap_or_default();
    Message::from("this pattern cannot name a field of a field")
        .help(format!("write a pattern inside the pattern: `{nested}`"))
}

#[must_use]
pub fn is_needs_name() -> Message {
    Message::from("this pattern needs a name before `is`")
        .help("write a name for the whole value: `name is pattern`")
}

/// An arm whose pattern begins with an operator, which continues the line
/// above.
#[must_use]
pub fn negative_begins_line(pattern: &str) -> Message {
    Message::from("this pattern cannot begin a line")
        .note("a line that begins with `-` continues the one above")
        .help(format!("group it: `({pattern}) then …`"))
}

/// An arm whose pattern is `==compared`, which continues the line above.
#[must_use]
pub fn comparison_begins_line(compared: &str) -> Message {
    Message::from("this pattern cannot begin a line")
        .note("a line that begins with `==` continues the one above")
        .help(format!("compare in a guard: `x if x == {compared} then …`"))
}
