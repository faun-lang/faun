//! Reads the values of strings, characters and numbers.
//!
//! The tree only has their places in the source, so `"a\n"` is decoded when a
//! later pass needs it.

use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::literals;
use std::borrow::Cow;

use num_bigint::BigUint;

use super::ast::{Numeral, NumeralKind, Span};
use super::error::{LateCheck, SyntaxError};
use super::lex::{Kind, Token};

/// Decodes the text of a string, such as `a\tb`. A line break in it is `\n`,
/// even if the file has CRLF or CR, so that Git can't change what a program
/// does.
///
/// # Errors
///
/// Returns an error for a wrong escape, such as `\q` or `\u{`. Its span counts
/// from the start of `text`, not of the file.
pub fn decode_text(text: &str) -> Result<Cow<'_, str>, SyntaxError> {
    if !text.contains(['\\', '\r']) {
        return Ok(Cow::Borrowed(text));
    }
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(character) = chars.next() {
        match character {
            '\\' => out.push(escape(text, &mut chars)?),
            '\r' if chars.as_str().starts_with('\n') => {}
            '\r' => out.push('\n'),
            character => out.push(character),
        }
    }
    Ok(Cow::Owned(out))
}

/// Decodes an escape of `text`, where `chars` is just after its `\`.
fn escape(text: &str, chars: &mut std::str::Chars<'_>) -> Result<char, SyntaxError> {
    let start = text.len() - chars.as_str().len() - 1;
    let up_to = |end: &str| Span::new(start, text.len() - end.len());
    match chars.next() {
        Some('n') => Ok('\n'),
        Some('r') => Ok('\r'),
        Some('t') => Ok('\t'),
        Some('0') => Ok('\0'),
        Some(itself @ ('\\' | '"' | '\'' | '$')) => Ok(itself),
        Some('u') => {
            let code = chars.as_str();
            unicode(chars).map_err(|error| error.at(up_to(chars.as_str()), code))
        }
        Some(other) => Err(unknown_escape(up_to(chars.as_str()), other, chars.as_str())),
        None => Err(malformed(up_to(""), literals::unfinished_escape())),
    }
}

fn malformed(span: Span, message: Message) -> SyntaxError {
    SyntaxError::late(LateCheck::Literal, span, message)
}

fn unknown_escape(span: Span, escaped: char, after: &str) -> SyntaxError {
    let message = match after.get(..2) {
        Some(code) if escaped == 'x' && code.bytes().all(|byte| byte.is_ascii_hexdigit()) => {
            literals::hexadecimal_escape(code)
        }
        _ => literals::unknown_escape(escaped),
    };
    malformed(span, message)
}

enum UnicodeError {
    Malformed,
    NotScalar(u32),
}

impl UnicodeError {
    /// `span` is the escape, and `after` the text after its `\u`.
    fn at(self, span: Span, after: &str) -> SyntaxError {
        let message = match self {
            Self::Malformed => literals::malformed_unicode_escape(meant_code(after)),
            Self::NotScalar(code) => literals::escape_of_no_character(code),
        };
        malformed(span, message)
    }
}

/// Returns the `41` of `\u41` or `\u{41`, if it is a character's code.
fn meant_code(after: &str) -> Option<&str> {
    let (digits, longest) = after
        .strip_prefix('{')
        .map_or((after, 4), |digits| (digits, 6));
    let length = digits
        .bytes()
        .take_while(u8::is_ascii_hexdigit)
        .count()
        .min(longest + 1);
    let is_whole = length <= longest || longest == 4;
    let code = &digits[..length.min(longest)];
    let value = u32::from_str_radix(code, 16).ok()?;
    (is_whole && char::from_u32(value).is_some()).then_some(code)
}

/// Decodes the `{41}` of `\u{41}`, where `chars` starts. It has one to six
/// digits.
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

/// Returns the value of `12` or `0xff`, or the code of `'a'`.
///
/// # Errors
///
/// Returns an error for `1.5`, and for a character with a wrong escape.
///
/// # Panics
///
/// Panics if the numeral isn't from `source`.
pub fn magnitude(numeral: Numeral, source: &str) -> Result<BigUint, SyntaxError> {
    let text = numeral.text(source);
    match numeral.kind {
        NumeralKind::Decimal => Err(malformed(numeral.span, literals::decimal_as_integer(text))),
        NumeralKind::Number => {
            let digits = numeral.digits(source);
            Ok(
                BigUint::parse_bytes(digits.as_bytes(), numeral.radix(source))
                    .expect("the lexer has checked a number's digits"),
            )
        }
        NumeralKind::Character => {
            character(numeral.span, text).map(|value| BigUint::from(u32::from(value)))
        }
    }
}

/// Returns the character of `'a'` or `'\n'`.
///
/// # Errors
///
/// Returns an error if it isn't one character, or if its escape is wrong.
pub fn scalar(numeral: Numeral, source: &str) -> Result<char, SyntaxError> {
    character(numeral.span, numeral.text(source))
}

fn character(span: Span, text: &str) -> Result<char, SyntaxError> {
    let not_one = || malformed(span, literals::not_one_character(text));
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

/// Moves an error in the text of a string that starts at `by`.
fn shifted(mut error: SyntaxError, by: u32) -> SyntaxError {
    error.span.start += by;
    error.span.end += by;
    error
}

/// Checks the characters, decimals and strings. The lexer has checked integers.
pub(crate) fn validate(tokens: &[Token], source: &str) -> Result<(), SyntaxError> {
    for token in tokens {
        let span = token.span();
        match token.kind {
            Kind::Char => {
                character(span, token.text(source))?;
            }
            Kind::Decimal => {
                if let Some((_, power)) = token.text(source).split_once(['e', 'E']) {
                    exponent(power, span.end)?;
                }
            }
            Kind::StrText => {
                let text = token.text(source);
                let mut chars = text.chars();
                while let Some((_, rest)) = chars.as_str().split_once('\\') {
                    chars = rest.chars();
                    escape(text, &mut chars).map_err(|error| shifted(error, span.start))?;
                }
            }
            _ => {}
        }
    }
    Ok(())
}

/// The largest exponent. `1e10000` is stored with all its 10,001 digits.
const EXPONENT_LIMIT: u32 = 10_000;

fn exponent(exponent: &str, end: u32) -> Result<(bool, u32), SyntaxError> {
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
                start: end - length,
                end,
            };
            malformed(span, literals::exponent_outside_limit(EXPONENT_LIMIT))
        })?;
    Ok((negative, magnitude))
}

/// Returns `(125, 2)` for `1.25`, which is `125 / 10^2`.
///
/// # Errors
///
/// Returns an error if the exponent is over 10,000 or under -10,000.
///
/// # Panics
///
/// Panics if the numeral isn't from `source`.
pub fn decimal(numeral: Numeral, source: &str) -> Result<(BigUint, u32), SyntaxError> {
    let text = numeral.text(source);
    let (significand, power) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let (whole, fraction) = significand.split_once('.').unwrap_or((significand, ""));
    let digits: String = whole.chars().chain(fraction.chars()).collect();
    let digits = BigUint::parse_bytes(digits.as_bytes(), 10)
        .expect("the lexer has checked a decimal's digits");
    let (negative, magnitude) = exponent(power, numeral.span.end)?;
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
    fn a_line_break_is_the_same_in_every_file() {
        for written in ["a\nb", "a\r\nb", "a\rb"] {
            assert_eq!(decode_text(written).unwrap(), "a\nb", "{written:?}");
        }
        assert_eq!(decode_text("\r\r\n\n").unwrap(), "\n\n\n");
        // An escape is what it says.
        assert_eq!(decode_text("a\\r\\n\r\n").unwrap(), "a\r\n\n");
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
