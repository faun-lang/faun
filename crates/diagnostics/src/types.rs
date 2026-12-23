//! Types that differ, and why one was expected.

use crate::diagnostic::{Advised, Message, ModuleSite, PassError, counted};

pub(crate) const MISMATCHED: &str = "mismatched types";

const UNIT_BLOCK_NOTE: &str = "a block ending in a binding or an early-return line returns `{}`";

#[must_use]
pub fn mismatch(expected: String, found: String) -> Message {
    Message::from(MISMATCHED).expected_found(expected, found)
}

/// Why two types cannot be one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conflict {
    /// They differ, which a mismatch already says.
    Incompatible,
    ContainsItself,
    /// A signature's `*` meets a type that has none.
    NoRest,
    /// Two of a signature's `*` meet.
    OtherRest,
    SameRest,
    /// The same tag appears with two numbers of fields.
    TagFields(usize, usize),
}

impl Conflict {
    fn text(self) -> String {
        match self {
            Self::Incompatible => "incompatible types".to_owned(),
            Self::ContainsItself => "the unknown type `_` would contain itself".to_owned(),
            Self::NoRest => {
                "the caller chooses what `*` stands for, and the other type has none".to_owned()
            }
            Self::OtherRest => {
                "each `*` in a signature stands for a different rest, which the caller chooses"
                    .to_owned()
            }
            Self::SameRest => "two rows with the same rest have different entries".to_owned(),
            Self::TagFields(one, other) => format!(
                "a tag has {} in one type and {other} in the other",
                counted(one, "field")
            ),
        }
    }
}

#[must_use]
pub fn conflict(conflict: Conflict) -> Message {
    Message::from(conflict.text())
}

#[must_use]
pub fn because_of_conflict(error: PassError, conflict: Conflict) -> PassError {
    match conflict {
        Conflict::Incompatible => error,
        _ => error.note(conflict.text()),
    }
}

#[must_use]
pub fn no_field(record: &str, fields: &[&str]) -> Message {
    Message::from(format!(
        "`{record}` has no field {}",
        quoted(fields).join(" or ")
    ))
}

#[must_use]
pub fn no_tag(row: &str, tags: &[&str]) -> Message {
    Message::from(format!("`{row}` has no tag {}", quoted(tags).join(" or ")))
}

fn quoted(names: &[&str]) -> Vec<String> {
    names.iter().map(|name| format!("`{name}`")).collect()
}

/// What a `*` stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rest {
    Tags,
    Fields,
}

#[must_use]
pub fn caller_chooses(error: PassError, rest: Rest) -> PassError {
    error.note(match rest {
        Rest::Tags => "the caller chooses the tags that `*` stands for",
        Rest::Fields => "the caller chooses the fields that `*` stands for",
    })
}

/// A definition gives `tags` that its row leaves to its `*`.
#[must_use]
pub fn tags_beyond_rest(error: PassError, tags: &[&str]) -> PassError {
    caller_chooses(error, Rest::Tags).help(format!(
        "add {} to the row, before the `*`",
        quoted(tags).join(" and ")
    ))
}

#[must_use]
pub fn infer_rest(error: PassError, rest: Rest) -> PassError {
    error.help(match rest {
        Rest::Tags => "write `_` as the return type to let the compiler infer the row's rest",
        Rest::Fields => "write `_` as the return type to let the compiler infer the record's rest",
    })
}

/// Code whose type the language fixes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expectation {
    IfCondition,
    Guard,
    Expect,
    QuestionMark,
    /// A value that `*` copies into a list.
    CopiedList,
    /// A value that `*` copies into a record.
    CopiedRecord,
    /// A match that is a whole line and gives no value.
    StandaloneMatch,
}

#[must_use]
pub fn because(error: PassError, expectation: Expectation) -> PassError {
    match expectation {
        Expectation::IfCondition => error.note("an `if` condition is a `Bool`"),
        Expectation::Guard => error.note("a guard is a `Bool`"),
        Expectation::Expect => error.note("`expect` takes a `Bool`"),
        Expectation::QuestionMark => error.unrewritten().note("`?` takes a `Result`"),
        Expectation::CopiedList => error.note("`*` in a list copies the elements of another list"),
        Expectation::CopiedRecord => {
            error.note("`*` in a record copies the fields of another record")
        }
        Expectation::StandaloneMatch => {
            error.note("each arm in a standalone match either returns early or produces `{}`")
        }
    }
}

/// Where a signature writes a type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WrittenType {
    Parameter,
    Return,
    /// The type of a definition with no parameters.
    Value,
}

#[must_use]
pub fn because_of_type(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    written: WrittenType,
) -> PassError {
    let label = match written {
        WrittenType::Parameter => "expected because of this parameter type",
        WrittenType::Return => "expected because of this return type",
        WrittenType::Value => "expected because of this type",
    };
    error.also(module, span, label)
}

/// `ty` is the type of the value at the site, if it is short.
#[must_use]
pub fn because_of_value(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    ty: Option<&str>,
) -> PassError {
    let label = ty.map_or_else(
        || "expected because of this".to_owned(),
        |ty| format!("expected because this is `{ty}`"),
    );
    error.also(module, span, label)
}

/// What gives one of several values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    If,
    Is,
}

#[must_use]
pub fn between_branches(error: PassError, choice: Choice) -> PassError {
    error.retitled(match choice {
        Choice::If => "these `if` branches have incompatible types",
        Choice::Is => "these `is` arms have incompatible types",
    })
}

/// The top-level value `name` has a type that another use decided.
#[must_use]
pub fn decided_elsewhere(error: PassError, name: &str) -> PassError {
    error
        .note(format!(
            "`{name}` is a top-level value, so every use of it has one type"
        ))
        .help(format!(
            "give `{name}` a signature, or define a value for each type"
        ))
}

#[must_use]
pub fn block_without_value(error: PassError) -> PassError {
    error.note(UNIT_BLOCK_NOTE)
}

/// Undo [`block_without_value`].
#[must_use]
pub fn line_without_value(mut error: PassError) -> PassError {
    error.advice.notes.retain(|note| note != UNIT_BLOCK_NOTE);
    error
}

/// A type variable is spelled like `ty`, but for its capital.
#[must_use]
pub fn variable_meant_as_type(error: PassError, ty: &str) -> PassError {
    error
        .note("a lowercase name in a signature is a type variable")
        .did_you_mean(Some(ty))
}
