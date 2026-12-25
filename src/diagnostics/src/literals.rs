//! Mistakes with a numeral or a character whose type is known, and with a list
//! that is too long for the target.

use crate::diagnostic::{Advised, Message, ModuleSite, PassError, with_article};
use crate::numerals::{DECIMAL_NOTE, NUMERAL_NOTE};
use crate::{ModuleId, Span};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiteralElaborationError {
    NegativeNat,
    Negative(String),
    /// The conversion returned `Error` for the numeral.
    TooLarge {
        written: String,
        /// The character that the literal is, where it is not a number.
        character: Option<char>,
        name: String,
        /// The conversion result in source notation.
        result: String,
    },
    NotOneByte {
        scalar: char,
        name: String,
    },
}

impl LiteralElaborationError {
    #[must_use]
    pub fn at(&self, module: ModuleId, span: Span) -> PassError {
        Message::from(self).at(module, span)
    }
}

impl From<&LiteralElaborationError> for Message {
    fn from(error: &LiteralElaborationError) -> Self {
        use LiteralElaborationError as E;
        match error {
            E::NegativeNat => {
                Self::new("this negative number cannot be a `Nat`").help(NEGATIVE_NUMBERS)
            }
            E::Negative(name) => Self::new(format!(
                "this negative number cannot be {}",
                with_article(name)
            ))
            .note(NEGATIVE_NUMBERS_NOTE)
            .help(format!(
                "to wrap one around, call `{name}.wrap`: `{name}.wrap(-1)`"
            )),
            E::TooLarge {
                written,
                character,
                name,
                result,
            } => Self::new(character.map_or_else(
                || format!("`{written}` is out of range for `{name}`"),
                |character| {
                    format!(
                        "`'{}'` (U+{:04X}, {written}) is out of range for `{name}`",
                        character.escape_debug(),
                        u32::from(character)
                    )
                },
            ))
            .note(format!("`{name}.from_nat({written})` is `{result}`")),
            E::NotOneByte { scalar, name } => not_one_byte(*scalar, name),
        }
    }
}

const NEGATIVE_NUMBERS: &str = "use `Int`, which has negative numbers";
const NEGATIVE_NUMBERS_NOTE: &str = "of the integer types, only `Int` has negative numbers";

fn not_one_byte(scalar: char, name: &str) -> Message {
    let mut encoded = [0; 4];
    let bytes = scalar.encode_utf8(&mut encoded).as_bytes();
    let shown: Vec<String> = bytes.iter().map(|byte| format!("{byte:#04x}")).collect();
    let text = format!("{:?}", scalar.to_string());
    let code = u32::from(scalar);
    Message::new(format!(
        "`{scalar:?}` is not one byte in UTF-8, so it cannot be a `{name}`"
    ))
    .note(format!(
        "`{scalar:?}` is {} bytes in UTF-8: `[{}]`",
        bytes.len(),
        shown.join(", ")
    ))
    .help(if code < 256 {
        format!("write `{code:#04x}` for the byte {code}, or `{text}.to_utf8()` for its encoding")
    } else {
        format!("write `{text}.to_utf8()` for its encoding")
    })
}

/// Arithmetic on numbers in the source, such as `200 + 100`. The compiler
/// computes the exact result, and it is outside the range of the type.
#[derive(Clone, Copy, Debug)]
pub struct OutOfRange<'a> {
    /// Its result, in decimal.
    pub exact: &'a str,
    pub name: &'a str,
    /// The type's highest number, if it has one.
    pub most: Option<&'a str>,
}

impl OutOfRange<'_> {
    #[must_use]
    pub fn at(self, at: ModuleSite) -> PassError {
        let Self { exact, name, most } = self;
        // A longer number would only show that it is far too large.
        let error = if exact.len() <= 24 {
            Message::new(format!("`{exact}` is out of range for `{name}`"))
                .label(format!("this is `{exact}`"))
        } else {
            Message::new(format!("this number is out of range for `{name}`"))
        };
        let error = match most {
            Some(most) => error.note(format!("a `{name}` is from `0` to `{most}`")),
            None => error,
        };
        match (exact.starts_with('-'), most) {
            (true, None) => error.help(NEGATIVE_NUMBERS),
            (true, Some(_)) => error.help(format!("to wrap, write `{name}.wrap({exact})`")),
            (false, _) => error.help(format!("to wrap, write the whole in `{name}.wrap(…)`")),
        }
        .at(at.module, at.span)
    }
}

/// The code at `used` gave `value`, the name of a number, the type `ty`.
#[must_use]
pub fn decided_by(error: PassError, value: &str, ty: &str, used: ModuleSite) -> PassError {
    let label = format!("this use makes `{value}` a `{ty}`");
    error
        .also(used.module, used.span, label)
        .help(format!("give `{value}` a signature"))
}

/// The notation of a numeral, which limits the types that it can have.
#[derive(Clone, Copy, Debug)]
pub enum NumeralForm {
    Whole,
    Decimal,
}

/// A numeral is used at a type that is not a number. `name` is the type's name,
/// if it has one.
#[must_use]
pub fn not_numeric(name: Option<&str>, form: NumeralForm) -> Message {
    let error = name.map_or_else(
        || Message::new("this number cannot have the type it is used at"),
        |name| Message::new(format!("this number cannot be {}", with_article(name))),
    );
    error.note(match form {
        NumeralForm::Whole => NUMERAL_NOTE,
        NumeralForm::Decimal => DECIMAL_NOTE,
    })
}

const EVALUATED_CONVERSION: &str = "the compiler evaluates it to read the number";

/// `conversion` here and below is a function that the type itself defines, such
/// as `Percent.from_nat`.
#[must_use]
pub fn conversion_needs_run_time(conversion: &str, written: &str) -> Message {
    Message::new(format!(
        "`{conversion}({written})` needs a value from run time"
    ))
    .note(EVALUATED_CONVERSION)
}

#[must_use]
pub fn conversion_takes_too_long(conversion: &str, written: &str) -> Message {
    Message::new(format!(
        "`{conversion}({written})` takes too long to evaluate"
    ))
    .note(EVALUATED_CONVERSION)
}

#[must_use]
pub fn unreadable_conversion(conversion: &str, written: &str) -> Message {
    Message::new(format!(
        "`{conversion}({written})` returns a value the compiler cannot write as a number"
    ))
}

#[must_use]
pub fn conversion_of_own_numeral(conversion: &str) -> Message {
    Message::new(format!(
        "`{conversion}` cannot use a number of its own type"
    ))
    .note(format!("the compiler runs `{conversion}` to read one"))
}

#[must_use]
pub fn oversized_list(count: usize, target: &str, longest: u64) -> Message {
    Message::new(format!(
        "this list has {count} elements, but one on {target} has at most {longest}"
    ))
}
