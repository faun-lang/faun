//! Explains numbers that are written as in other languages, such as `.5`,
//! `1_000` and `5u8`.

use super::Unexpected;
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::expressions::{self, Member};
use faun_diagnostics::syntax::literals;

/// The types that other languages write after a number, as in Rust's `5u8`
/// and C's `1.5f`.
const NUMBER_TYPES: [&str; 20] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32",
    "f64", "f", "F", "L", "u", "U", "n",
];

/// Up to this many digits, an `f64` has the exact value of a hexadecimal
/// number.
const LONGEST_EXACT: usize = 12;

impl Unexpected<'_> {
    /// Explains `.5`, and `.name` that isn't an argument.
    pub(super) fn misplaced_dot(&self) -> Option<SyntaxError> {
        if self.kind(0) != Kind::Dot || self.follows_operand() {
            return None;
        }
        let name = self.text(1);
        let message = if self.code.touches_next(self.at) && self.kind(1) == Kind::Number {
            literals::decimal_needs_whole(name)
        } else if !self.kind(1).is_name() {
            return None;
        } else if self.kind(2) == Kind::CallParen {
            expressions::section_outside_call(Member::Method(name))
        } else {
            expressions::section_outside_call(Member::Field(name))
        };
        Some(SyntaxError::new(self.span(0, 1), message))
    }

    /// Explains `1.` without digits after it. In `1.max(2)`, the `max` is a
    /// method.
    pub(super) fn unfinished_decimal(&self) -> Option<SyntaxError> {
        let is_member = self.kind(0).is_name() && !self.code.begins_row(self.at);
        if is_member || !self.follows_number_and_dot() {
            return None;
        }
        let digits = self.text(-2);
        let message = if has_radix(digits) {
            literals::decimal_in_another_base(decimal_of(digits, "").as_deref())
        } else {
            literals::decimal_needs_fraction(digits, "")
        };
        Some(SyntaxError::new(self.span(-2, -1), message))
    }

    /// Explains `0x1.8p3`, whose `8p3` is the token.
    pub(super) fn decimal_in_another_base(&self) -> Option<SyntaxError> {
        let (whole, fraction) = (self.text(-2), self.text(0));
        let is_decimal = self.follows_number_and_dot()
            && self.touches_previous()
            && has_radix(whole)
            && fraction.starts_with(|c: char| c.is_ascii_digit());
        is_decimal.then(|| {
            let decimal = decimal_of(whole, fraction);
            SyntaxError::new(
                self.span(-2, 0),
                literals::decimal_in_another_base(decimal.as_deref()),
            )
        })
    }

    /// Whether the token is after a `1.` without a space in it.
    fn follows_number_and_dot(&self) -> bool {
        self.kind(-1) == Kind::Dot
            && self.kind(-2) == Kind::Number
            && self.code.touches_next(self.at - 2)
    }
}

/// Returns `12.0` for `0x1` and `8p3`, the parts of C's `0x1.8p3`: 1.5 times 2
/// to the power of 3.
fn decimal_of(whole: &str, fraction: &str) -> Option<String> {
    let (radix, base) = if whole.starts_with("0x") {
        (16, 16.0)
    } else {
        (2, 2.0)
    };
    let (fraction, exponent) = match fraction.split_once(['p', 'P']) {
        Some((fraction, exponent)) => (fraction, exponent.parse::<i32>().ok()?),
        None => (fraction, 0),
    };
    let digits = format!("{}{fraction}", &whole[2..]);
    if digits.len() > LONGEST_EXACT {
        return None;
    }
    let places = i32::try_from(fraction.len()).ok()?;
    let digits = u32::from_str_radix(&digits, radix).ok()?;
    let value = f64::from(digits) / f64::powi(base, places) * f64::powi(2.0, exponent);
    value.is_finite().then(|| format!("{value:?}"))
}

fn has_radix(number: &str) -> bool {
    number.starts_with("0x") || number.starts_with("0b")
}

/// Explains a number that the lexer couldn't read, such as `0o17`, `5u8`,
/// `0x`, `1_000` and `0b12`.
pub(super) fn unreadable_number(text: &str) -> Message {
    if let Some(decimal) = octal(text) {
        return literals::octal_number(&decimal);
    }
    if let Some((number, suffix)) = typed_number(text) {
        return literals::number_with_type(number, suffix);
    }
    let radix = match text.get(..2) {
        Some("0x") => 16,
        Some("0b") => 2,
        _ => 10,
    };
    let (prefix, digits) = text.split_at(if radix == 10 { 0 } else { 2 });
    let mut may_have_exponent = true;
    let is_wrong = |c: &char| match c {
        '.' | '+' | '-' => false,
        'e' | 'E' if radix == 10 && may_have_exponent => {
            may_have_exponent = false;
            false
        }
        c => !c.is_digit(radix),
    };
    let Some(wrong) = digits.chars().find(is_wrong) else {
        return literals::number_needs_digits(prefix);
    };
    let plain = digits.replace('_', "");
    if digits.contains('_') && plain.chars().all(|c| c.is_digit(radix)) {
        return literals::number_with_underscore(&format!("{prefix}{plain}"));
    }
    literals::number_with_character(wrong)
}

/// Returns `15` for `0o17`.
fn octal(text: &str) -> Option<String> {
    let digits = text.strip_prefix("0o")?;
    let value = u64::from_str_radix(digits, 8).ok()?;
    Some(value.to_string())
}

/// Returns `5` and `u8` for `5u8`.
fn typed_number(text: &str) -> Option<(&str, &str)> {
    NUMBER_TYPES.into_iter().find_map(|suffix| {
        let number = text.strip_suffix(suffix)?;
        let is_number = number.ends_with(|c: char| c.is_ascii_digit())
            && number.chars().all(|c| c.is_ascii_digit() || c == '.');
        is_number.then_some((number, suffix))
    })
}
