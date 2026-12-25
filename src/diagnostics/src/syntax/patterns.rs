//! Code that cannot be a pattern, and patterns that are used as values.

use crate::diagnostic::{Advised, Message};

/// The longest expression that a message quotes.
const LONGEST_SHOWN: usize = 48;

fn not_a_pattern(written: &str) -> Message {
    if written.contains('\n') || written.len() > LONGEST_SHOWN {
        Message::new("this expression is not a pattern")
    } else {
        Message::new(format!("`{written}` is not a pattern"))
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

fn pattern_as_value(written: &str) -> Message {
    Message::new(format!("`{written}` is a pattern, not a value"))
}

/// `_`, as a value.
#[must_use]
pub fn wild_as_value() -> Message {
    pattern_as_value("_").help("name the value where it is bound, and write that name here")
}

/// `first..last`, as a value. `listed` is code for a list of its numbers, if
/// they are natural numbers.
#[must_use]
pub fn range_as_value(written: &str, listed: Option<&str>) -> Message {
    let error = pattern_as_value(written);
    let test = format!("test a value with it: `x is {written}`");
    match listed {
        Some(listed) => error.help(format!("{test}, or list its numbers: `{listed}`")),
        None => error.help(test),
    }
}

/// `[first..last]`, as a value.
#[must_use]
pub fn range_in_list(written: &str, listed: &str) -> Message {
    Message::new(format!("`{written}` cannot list the numbers of a range"))
        .help(format!("call `List.range`: `{listed}`"))
}

/// `==compared`, as a value.
#[must_use]
pub fn comparison_without_left(written: &str, compared: &str) -> Message {
    pattern_as_value(written).help(format!(
        "write a value on both sides to compare: `value == {compared}`"
    ))
}

/// A `*` with nothing after it in a list. `written` is the list with a name
/// after the `*`.
#[must_use]
pub fn star_needs_list(written: Option<&str>) -> Message {
    let written = written.unwrap_or("[…, *list]");
    Message::new("this `*` needs a list after it")
        .help(format!("write the list to copy: `{written}`"))
}

/// A `*` with nothing after it in a record. `written` is the record with a name
/// after the `*`.
#[must_use]
pub fn star_needs_record(written: Option<&str>) -> Message {
    let written = written.unwrap_or("{…, *record}");
    Message::new("this `*` needs a record after it")
        .help(format!("write the record to copy: `{written}`"))
}

#[must_use]
pub fn range_without_ends() -> Message {
    Message::new("this range has no start and no end").help("write `_` to match every value")
}

#[must_use]
pub fn reversed_range(first: &str, last: &str) -> Message {
    Message::new(format!("range `{first}..{last}` is reversed"))
        .label("this matches nothing")
        .help(format!("write the smaller end first: `{last}..{first}`"))
}

#[must_use]
pub fn interpolation_in_pattern() -> Message {
    Message::new("this string pattern cannot contain `${…}`")
        .help("name the string, and compare it in a guard")
}

#[must_use]
pub fn second_star_in_pattern() -> Message {
    Message::new("this list pattern cannot contain a second `*`")
        .note("which elements each `*` matches would be ambiguous")
}

/// `{x, *rest}`, as a pattern. `written` has the `*` without a name.
#[must_use]
pub fn named_record_rest(written: Option<&str>) -> Message {
    let written = written.unwrap_or("{x, *}");
    Message::new("this record pattern cannot name its rest").help(format!(
        "write `*` alone to ignore the other fields: `{written}`"
    ))
}

/// `{_: pattern}`.
#[must_use]
pub fn wild_field_in_pattern() -> Message {
    Message::new("this pattern cannot match a field named `_`")
        .help("name the field, or match the fields not named with `*`")
}

/// `{a.b: pattern}`, where `path` names each field, the outermost first.
#[must_use]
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

#[must_use]
pub fn is_needs_name() -> Message {
    Message::new("this pattern needs a name before `is`")
        .help("write a name for the whole value: `name is pattern`")
}

/// An arm whose pattern begins with `-`, so the parser reads it as more of the
/// line above.
#[must_use]
pub fn negative_begins_line(pattern: &str) -> Message {
    Message::new("this pattern cannot begin a line")
        .note("a line that begins with `-` continues the one above")
        .help(format!("group it: `({pattern}) then …`"))
}

/// An arm whose pattern is `==compared`, so the parser reads it as more of the
/// line above.
#[must_use]
pub fn comparison_begins_line(compared: &str) -> Message {
    Message::new("this pattern cannot begin a line")
        .note("a line that begins with `==` continues the one above")
        .help(format!("compare in a guard: `x if x == {compared} then …`"))
}
