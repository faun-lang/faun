//! Numerals and characters, and the types they can have.

use crate::Span;
use crate::diagnostic::{Advised, Message, ModuleSite, PassError, Piece, Rewrite, with_article};
use crate::methods::{add_bound, any_type};
use crate::types::MISMATCHED;

pub(crate) const NUMERAL_NOTE: &str = "a number is a `Nat`, `Int`, `U8`, `U16`, `U32` or `U64`";

pub(crate) const DECIMAL_NOTE: &str =
    "a number with a decimal point or an exponent is an `F32` or an `F64`";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Literal {
    Numeral,
    Character,
}

pub fn cannot_be(literal: Literal, ty: &str) -> Message {
    let ty = with_article(ty);
    Message::new(match literal {
        Literal::Numeral => format!("this number cannot be {ty}"),
        Literal::Character => format!("this character cannot be {ty}"),
    })
}

pub fn mismatch(literal: Literal, expected: &str) -> Message {
    cannot_be(literal, expected).label(match literal {
        Literal::Numeral => format!("expected `{expected}`, found a number"),
        Literal::Character => format!("expected `{expected}`, found a character"),
    })
}

/// The marked code has the type of a numeral that it gets through a name or a
/// generic function, and `expected` is not a number's type.
pub fn carried_mismatch(expected: &str) -> Message {
    Message::new(MISMATCHED).label(format!("expected `{expected}`, found a number"))
}

pub fn integer_cannot_be(ty: &str) -> Message {
    cannot_be(Literal::Numeral, ty).note(NUMERAL_NOTE)
}

pub fn decimal_cannot_be(ty: &str) -> Message {
    cannot_be(Literal::Numeral, ty).note(DECIMAL_NOTE)
}

/// `definition` is used at the type `ty`.
pub fn needs_numeral_type(definition: &str, ty: &str) -> Message {
    Message::new(format!(
        "`{definition}` needs a number, not {}",
        with_article(ty)
    ))
    .note(NUMERAL_NOTE)
}

pub fn needs_point(numeral: &str, float: &str) -> Message {
    Message::new(format!(
        "this number needs a decimal point or an exponent to be an `{float}`"
    ))
    .help(format!("write a decimal point: `{numeral}.0`"))
}

pub fn would_be(error: PassError, ModuleSite { module, span }: ModuleSite, ty: &str) -> PassError {
    let label = format!("this number would be {}", with_article(ty));
    error.also(module, span, label)
}

/// `definition` is called at the marked place, where its numeral is a `ty`.
pub fn because_of_call(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    definition: &str,
    ty: &str,
) -> PassError {
    let label = format!("this uses `{definition}` with {}", with_article(ty));
    error.also(module, span, label)
}

pub fn defaults_to(
    error: PassError,
    ModuleSite { module, span }: ModuleSite,
    ty: &str,
) -> PassError {
    error.also(module, span, format!("this number defaults to `{ty}`"))
}

pub fn because_of_numeral_types(error: PassError) -> PassError {
    error.note(NUMERAL_NOTE)
}

pub fn no_value_has_type(error: PassError) -> PassError {
    error.note("no value has type `[]`")
}

pub fn build_from_nat(error: PassError, ty: &str, numeral: &str) -> PassError {
    error.help(format!("build one from a `Nat`: `{ty}.of_nat({numeral})`"))
}

pub fn quoted_numeral(numeral: Span) -> Rewrite {
    let quote = || Piece::text("\"");
    Rewrite {
        help: "write a string".to_owned(),
        code: vec![quote(), Piece::Source(numeral), quote()],
    }
}

pub fn quoted_character(character: char) -> Rewrite {
    Rewrite {
        help: "write a string".to_owned(),
        code: vec![Piece::Text(format!("\"{character}\""))],
    }
}

/// A numeral is used where the type is a type variable, which may have no name.
/// The caller chooses that type, so the value has to be a parameter or a member
/// that a bound names.
pub fn integer_on_variable(variable: Option<&str>, value: Option<usize>) -> Message {
    const WORDS: [&str; 11] = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
    ];
    let example = value.and_then(|value| WORDS.get(value).copied());
    let error = beyond_variable("number", variable).note(NUMERAL_NOTE);
    take_as_parameter(error, variable, example.unwrap_or("value"))
}

pub fn decimal_on_variable(variable: Option<&str>) -> Message {
    let error = beyond_variable("number", variable).note(DECIMAL_NOTE);
    take_as_parameter(error, variable, "half")
}

/// The code is a `noun`, such as a number, where the type is a type variable.
fn beyond_variable(noun: &str, variable: Option<&str>) -> Message {
    let error = Message::new(variable.map_or_else(
        || format!("this {noun} cannot have a type that the caller chooses"),
        |variable| format!("this {noun} cannot have the type `{variable}`"),
    ));
    any_type(error, variable)
}

fn take_as_parameter(error: Message, variable: Option<&str>, example: &str) -> Message {
    let variable = variable.unwrap_or("a");
    error.help(format!(
        "take the value as a parameter, or name a member that gives it: `where {variable}.{example} : {variable}`"
    ))
}

pub fn negative_on_variable(variable: Option<&str>) -> Message {
    let error = beyond_variable("negative number", variable);
    let variable = variable.unwrap_or("a");
    let error = error.label(format!("negating this number needs `{variable}.neg`"));
    add_bound(error, &format!("{variable}.neg : {variable} -> {variable}"))
}
