//! Types that differ, and why one was expected.

use crate::diagnostic::{
    Advised, HasAdvice, Message, ModuleSite, PassError, Piece, Rewrite, Types, counted,
    with_article,
};

pub(crate) const MISMATCHED: &str = "mismatched types";

const UNIT_BLOCK_NOTE: &str = "a block ending in a binding or an early-return line returns `{}`";

#[must_use]
pub fn mismatch(types: Types) -> Message {
    Message::new(MISMATCHED).types(types)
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
    Message::new(conflict.text())
}

#[must_use]
pub fn because_of_conflict(error: PassError, conflict: Conflict) -> PassError {
    match conflict {
        Conflict::Incompatible => error,
        Conflict::ContainsItself => wrong_title(error, "this value's type would contain itself")
            .note("`_` stands for a type that is not known yet"),
        _ => error.note(conflict.text()),
    }
}

/// The marked code writes a record without `fields`.
#[must_use]
pub fn record_needs(fields: &[&str]) -> Message {
    let noun = if fields.len() == 1 { "field" } else { "fields" };
    let written: Vec<String> = fields.iter().map(|field| format!("{field}: …")).collect();
    Message::new(format!(
        "this record needs {noun} {}",
        quoted(fields).join(" and ")
    ))
    .help(format!("write the {noun}: `{}`", written.join(", ")))
}

#[must_use]
pub fn no_field(record: &str, fields: &[&str]) -> Message {
    Message::new(format!(
        "`{record}` has no field {}",
        quoted(fields).join(" or ")
    ))
}

#[must_use]
pub fn no_tag(row: &str, tags: &[&str]) -> Message {
    Message::new(format!("`{row}` has no tag {}", quoted(tags).join(" or ")))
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
    /// A branch of an `if` or an `is` that is a whole line.
    NoValue,
}

#[must_use]
pub fn because(error: PassError, expectation: Expectation) -> PassError {
    match expectation {
        Expectation::IfCondition => titled(error, "this condition is not a `Bool`")
            .unwrap_or_else(|error| error.note("an `if` condition is a `Bool`")),
        Expectation::Guard => titled(error, "this guard is not a `Bool`")
            .unwrap_or_else(|error| error.note("a guard is a `Bool`")),
        Expectation::Expect => titled(error, "this expectation is not a `Bool`")
            .unwrap_or_else(|error| error.note("`expect` takes a `Bool`")),
        Expectation::QuestionMark => titled(error, "the value before `?` is not a `Result`")
            .unwrap_or_else(|error| error.note("`?` takes a `Result`"))
            .unrewritten(),
        Expectation::CopiedList => wrong_title(error, "the value after `*` is not a list")
            .note("`*` in a list copies the elements of another list"),
        Expectation::CopiedRecord => wrong_title(error, "the value after `*` is not a record")
            .note("`*` in a record copies the fields of another record"),
        Expectation::NoValue => {
            let ModuleSite { module, span } = error.at;
            let bound = Rewrite {
                help: "bind it to `_`".to_owned(),
                code: vec![Piece::text("(_ = "), Piece::Source(span), Piece::text(")")],
            };
            Message::new("this branch's result is discarded")
                .label("unused")
                .note("nothing reads the value of an `if` or an `is` on a line of its own")
                .at(module, span)
                .rewritten(bound)
        }
    }
}

/// [`titled`], or the error as it was.
fn wrong_title(error: PassError, title: impl Into<String>) -> PassError {
    titled(error, title).unwrap_or_else(|error| error)
}

/// Say what has the wrong type, in an error that says only that types differ.
fn titled(error: PassError, title: impl Into<String>) -> Result<PassError, PassError> {
    if error.message == MISMATCHED {
        Ok(error.retitled(title))
    } else {
        Err(error)
    }
}

/// `subject` has the wrong type, unless the error already says more.
#[must_use]
pub(crate) fn wrong_type(error: PassError, subject: &str) -> PassError {
    wrong_title(error, format!("{subject} has the wrong type"))
}

/// What a signature gives the type of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Signed<'a> {
    Parameter,
    /// What the function of this name returns.
    Result(&'a str),
    /// The definition of this name, which has no parameters.
    Value(&'a str),
}

#[must_use]
pub fn because_of_type(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    signed: Signed<'_>,
) -> PassError {
    let (error, label) = match signed {
        Signed::Parameter => (
            wrong_type(error, "this pattern"),
            "expected because of this parameter type",
        ),
        Signed::Result(name) => (
            titled(error, format!("`{name}` returns the wrong type")).unwrap_or_else(|error| error),
            "expected because of this return type",
        ),
        Signed::Value(name) => (
            wrong_type(error, &format!("`{name}`")),
            "expected because of this type",
        ),
    };
    error.also(module, span, label)
}

/// Values that have one type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Alike {
    Operands,
    Elements,
}

#[must_use]
pub fn between(error: PassError, alike: Alike) -> PassError {
    let title = match alike {
        Alike::Operands => "these operands have different types",
        Alike::Elements => "these elements have different types",
    };
    wrong_title(error, title)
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

/// The other operand is a number.
#[must_use]
pub fn result_as_operand(ty: &str) -> Message {
    Message::new("this operand is a `Result`, not a number").label(format!("this is `{ty}`"))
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

/// `ty` contains a record with the fields that are read.
#[must_use]
pub fn contains_a_record(error: PassError, ty: &str) -> PassError {
    error.note(format!(
        "{} contains a record, but it is a type of its own",
        with_article(ty)
    ))
}

/// Undo [`block_without_value`].
#[must_use]
pub fn line_without_value(mut error: PassError) -> PassError {
    error.advice.notes.retain(|note| note != UNIT_BLOCK_NOTE);
    error
}

/// `[Nat]` in a signature, where a list was meant.
#[must_use]
pub fn tag_meant_as_element(error: PassError, ty: &str) -> PassError {
    error.note(format!(
        "`[{ty}]` is the type of the tag `{ty}`, and a list's type is `List({ty})`"
    ))
}

/// A type variable is spelled like `ty`, but for its capital.
#[must_use]
pub fn variable_meant_as_type(error: PassError, ty: &str) -> PassError {
    error
        .note("a lowercase name in a signature is a type variable")
        .did_you_mean(Some(ty))
}
