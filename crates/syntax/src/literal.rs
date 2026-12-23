//! Lossless literal decoding and validation.
//!
//! Parsing stores source spans, not allocated decoded values. Consumers decode
//! only literals they reach; this module is the single authority on escapes,
//! character scalars, and arbitrary-size integer magnitudes.

use faun_diagnostics::diagnostic::{Advised, Message};
use std::borrow::Cow;

use num_bigint::BigUint;

use super::ast::{Numeral, NumeralKind, Span};
use super::error::{LateCheck, SyntaxError};
use super::lex::{Kind, Token};

/// Decode raw string text, allocating only when it contains an escape.
///
/// # Errors
///
/// Rejects an unknown or trailing escape, at its place in `text`.
pub fn decode_text(text: &str) -> Result<Cow<'_, str>, SyntaxError> {
    if !text.as_bytes().contains(&b'\\') {
        return Ok(Cow::Borrowed(text));
    }
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(character) = chars.next() {
        if character != '\\' {
            out.push(character);
            continue;
        }
        let start = text.len() - chars.as_str().len() - 1;
        let escape = |end: &str| Span::new(start, text.len() - end.len());
        match chars.next() {
            Some('n') => out.push('\n'),
            Some('r') => out.push('\r'),
            Some('t') => out.push('\t'),
            Some('0') => out.push('\0'),
            Some(itself @ ('\\' | '"' | '\'' | '$')) => out.push(itself),
            Some('u') => match unicode(&mut chars) {
                Ok(character) => out.push(character),
                Err(error) => {
                    return Err(error.at(escape(chars.as_str())));
                }
            },
            Some(other) => {
                return Err(unknown_escape(
                    escape(chars.as_str()),
                    other,
                    chars.as_str(),
                ));
            }
            None => {
                return Err(malformed(
                    escape(""),
                    "this text cannot end with a backslash",
                ));
            }
        }
    }
    Ok(Cow::Owned(out))
}

fn malformed(span: Span, message: impl Into<Message>) -> SyntaxError {
    SyntaxError::late(LateCheck::Literal, span, message)
}

fn unknown_escape(span: Span, escaped: char, after: &str) -> SyntaxError {
    let error = malformed(span, format!("unknown escape `\\{escaped}`"))
        .note(r#"the escapes are `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\'`, `\$` and `\u{…}`"#);
    match after.get(..2) {
        Some(code) if escaped == 'x' && code.bytes().all(|byte| byte.is_ascii_hexdigit()) => {
            error.help(format!("write the character's code: `\\u{{{code}}}`"))
        }
        _ => error.help(r"write `\\` for a backslash"),
    }
}

enum UnicodeError {
    Malformed,
    NotScalar(u32),
}

impl UnicodeError {
    fn at(self, span: Span) -> SyntaxError {
        match self {
            Self::Malformed => malformed(
                span,
                r"this `\u` escape needs one to six hexadecimal digits in braces",
            )
            .help(r"write the character's code: `\u{e9}`"),
            Self::NotScalar(code) => {
                malformed(span, format!("`\\u{{{code:x}}}` is not a character"))
            }
        }
    }
}

/// `chars` must start just after the `u`. The escape is written as in Rust:
/// one to six hexadecimal digits in braces.
fn unicode(chars: &mut std::str::Chars<'_>) -> Result<char, UnicodeError> {
    if chars.next() != Some('{') {
        return Err(UnicodeError::Malformed);
    }
    let mut value: u32 = 0;
    let mut digits = 0;
    loop {
        match chars.next() {
            Some('}') if digits > 0 => break,
            Some(digit) if digits < 6 => {
                let digit = digit.to_digit(16).ok_or(UnicodeError::Malformed)?;
                value = value * 16 + digit;
                digits += 1;
            }
            _ => return Err(UnicodeError::Malformed),
        }
    }
    char::from_u32(value).ok_or(UnicodeError::NotScalar(value))
}

/// Decode a numeral or character literal to its magnitude.
///
/// # Errors
///
/// Rejects a malformed source range, which the lexer normally prevents.
pub fn magnitude(numeral: Numeral, source: &str) -> Result<BigUint, SyntaxError> {
    let text = numeral.text(source);
    match numeral.kind {
        NumeralKind::Decimal => Err(malformed(
            numeral.span,
            format!("`{text}` is a decimal, not an integer"),
        )),
        NumeralKind::Number => {
            BigUint::parse_bytes(numeral.digits(source).as_bytes(), numeral.radix(source))
                .ok_or_else(|| malformed(numeral.span, format!("`{text}` is not a numeral")))
        }
        NumeralKind::Character => {
            character(numeral.span, text).map(|value| BigUint::from(u32::from(value)))
        }
    }
}

/// Decode a character literal to its scalar.
///
/// # Errors
///
/// Rejects a malformed literal.
pub fn scalar(numeral: Numeral, source: &str) -> Result<char, SyntaxError> {
    character(numeral.span, numeral.text(source))
}

fn character(span: Span, text: &str) -> Result<char, SyntaxError> {
    let not_one = || malformed(span, format!("`{text}` is not one character"));
    let inner = text
        .strip_prefix('\'')
        .and_then(|text| text.strip_suffix('\''))
        .ok_or_else(not_one)?;
    let decoded = decode_text(inner).map_err(|error| shifted(error, span.start + 1))?;
    let mut characters = decoded.chars();
    match (characters.next(), characters.next()) {
        (Some(character), None) => Ok(character),
        _ => Err(not_one()),
    }
}

/// Moves an error in a literal's text to its place in the source.
fn shifted(mut error: SyntaxError, by: u32) -> SyntaxError {
    error.span.start += by;
    error.span.end += by;
    error
}

/// Integers need no check here: the lexer has already checked their digits.
pub(crate) fn validate(tokens: &[Token], source: &str) -> Result<(), SyntaxError> {
    for token in tokens {
        let span = token.span();
        match token.kind {
            Kind::Char => {
                character(span, token.text(source))?;
            }
            Kind::Decimal => {
                decimal(
                    Numeral {
                        span,
                        kind: NumeralKind::Decimal,
                    },
                    source,
                )?;
            }
            Kind::StrText => {
                decode_text(token.text(source)).map_err(|error| shifted(error, span.start))?;
            }
            _ => {}
        }
    }
    Ok(())
}

/// The limit applies to both signs. It lies well past where every float is
/// zero or infinite, and short of numbers too long to store.
const EXPONENT_LIMIT: u32 = 10_000;

/// Returns `(digits, scale)` for `digits / 10^scale`, so `1.25` gives
/// `(125, 2)`.
///
/// # Errors
///
/// Rejects an exponent beyond ten thousand either way.
///
/// # Panics
///
/// Panics if the numeral is longer than a source can be.
pub fn decimal(numeral: Numeral, source: &str) -> Result<(BigUint, u32), SyntaxError> {
    let text = numeral.text(source);
    let (significand, exponent) = text
        .split_once(['e', 'E'])
        .map_or((text, "0"), |(significand, exponent)| {
            (significand, exponent)
        });
    let (whole, fraction) = significand.split_once('.').unwrap_or((significand, ""));
    let digits: String = whole.chars().chain(fraction.chars()).collect();
    let digits = BigUint::parse_bytes(digits.as_bytes(), 10)
        .ok_or_else(|| malformed(numeral.span, format!("`{text}` is not a decimal")))?;
    let (negative, magnitude) = exponent.strip_prefix('-').map_or_else(
        || (false, exponent.trim_start_matches('+')),
        |rest| (true, rest),
    );
    let magnitude: u32 = magnitude
        .parse()
        .ok()
        .filter(|magnitude| *magnitude <= EXPONENT_LIMIT)
        .ok_or_else(|| {
            let length = u32::try_from(exponent.len()).expect("a source is below 4 GiB");
            let span = Span {
                start: numeral.span.end - length,
                end: numeral.span.end,
            };
            malformed(span, format!("this exponent is outside ±{EXPONENT_LIMIT}"))
                .note("a float that far from 1 rounds to zero or infinity")
        })?;
    let places = u32::try_from(fraction.len()).expect("a source is below 4 GiB");
    if negative {
        return Ok((digits, places + magnitude));
    }
    if magnitude >= places {
        return Ok((digits * BigUint::from(10u8).pow(magnitude - places), 0));
    }
    Ok((digits, places - magnitude))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decodes_escapes_and_borrows_plain_text() {
        assert!(matches!(
            decode_text("plain").unwrap(),
            Cow::Borrowed("plain")
        ));
        assert_eq!(decode_text("a\\nb").unwrap(), "a\nb");
        let error = decode_text("a\\q").unwrap_err();
        assert_eq!(error.message.text, "unknown escape `\\q`");
        assert_eq!((error.span.start, error.span.end), (1, 3));
    }

    #[test]
    fn decodes_zero_and_unicode_escapes() {
        assert_eq!(decode_text("a\\0b").unwrap(), "a\0b");
        assert_eq!(decode_text("\\u{e9}\\u{1F600}").unwrap(), "\u{e9}\u{1F600}");
        for malformed in ["\\u", "\\u{}", "\\u{1234567}", "\\u{zz}", "\\ue9", "\\u{e9"] {
            assert!(
                decode_text(malformed)
                    .unwrap_err()
                    .message
                    .text
                    .contains("hexadecimal"),
                "{malformed}"
            );
        }
        assert!(
            decode_text("\\u{D800}")
                .unwrap_err()
                .message
                .text
                .contains("is not a character")
        );
        assert!(
            decode_text("\\u{110000}")
                .unwrap_err()
                .message
                .text
                .contains("is not a character")
        );
    }

    #[test]
    fn reads_numeral_wider_than_u128() {
        let source = "340282366920938463463374607431768211456";
        let numeral = Numeral {
            span: Span::new(0, source.len()),
            kind: NumeralKind::Number,
        };
        assert_eq!(magnitude(numeral, source).unwrap().bits(), 129);
    }
}
