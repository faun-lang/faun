use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::expressions::{self, Member};
use faun_diagnostics::syntax::literals;

/// The types other languages write after a number. `f`, `L`, `u` and `n` are
/// C's and JavaScript's.
const NUMBER_TYPES: [&str; 20] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32",
    "f64", "f", "F", "L", "u", "U", "n",
];

impl Unexpected<'_> {
    /// A `.` that begins a decimal or, outside a call, a section.
    pub(super) fn misplaced_dot(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::Dot) {
            return None;
        }
        if self.follows_operand() {
            return None;
        }
        if self.touches(0) && self.kind(1) == Some(Kind::Number) {
            return Some(SyntaxError::new(
                self.span(0, 1),
                literals::decimal_needs_whole(self.text(1)),
            ));
        }
        self.kind(1)
            .is_some_and(Kind::is_name)
            .then(|| self.misplaced_section())
    }

    /// A numeral and a `.` with no member after it, as other languages write
    /// a decimal.
    pub(super) fn unfinished_decimal(&self) -> Option<SyntaxError> {
        let token = self.code.tokens[self.at];
        let ends_line = token.kind == Kind::Eof || self.code.is_first_on_line(token);
        if self.kind(-1) != Some(Kind::Dot)
            || self.kind(-2) != Some(Kind::Number)
            || !self.touches(-2)
            || !ends_line && token.kind.is_name()
        {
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

    /// `0x1.8p3`, whose digits after the point are no member.
    pub(super) fn decimal_in_another_base(&self) -> Option<SyntaxError> {
        let is_decimal = self.kind(-2) == Some(Kind::Number)
            && self.kind(-1) == Some(Kind::Dot)
            && self.touches(-2)
            && self.touches(-1)
            && self.text(0).starts_with(|c: char| c.is_ascii_digit())
            && has_radix(self.text(-2));
        is_decimal.then(|| {
            let decimal = decimal_of(self.text(-2), self.text(0));
            SyntaxError::new(
                self.span(-2, 0),
                literals::decimal_in_another_base(decimal.as_deref()),
            )
        })
    }

    fn misplaced_section(&self) -> SyntaxError {
        let member = self.text(1);
        let member = if self.kind(2) == Some(Kind::CallParen) {
            Member::Method(member)
        } else {
            Member::Field(member)
        };
        SyntaxError::new(self.span(0, 1), expressions::section_outside_call(member))
    }
}

/// `1.5` for `0b1` and `1`, or `12.0` for `0x1` and `8p3`: a number in base 16
/// or 2, whose fraction can have an exponent of 2.
fn decimal_of(whole: &str, fraction: &str) -> Option<String> {
    let radix = if whole.starts_with("0x") { 16 } else { 2 };
    let (fraction, exponent) = match fraction.split_once(['p', 'P']) {
        Some((fraction, exponent)) => (fraction, exponent.parse::<i32>().ok()?),
        None => (fraction, 0),
    };
    let digits = format!("{}{fraction}", &whole[2..]);
    // An `f64` has every number of this many digits.
    if digits.len() > 12 {
        return None;
    }
    let places = i32::try_from(fraction.len()).ok()?;
    let digits = u32::try_from(u64::from_str_radix(&digits, radix).ok()?).ok()?;
    let base = if radix == 16 { 16.0 } else { 2.0 };
    let value = f64::from(digits) / f64::powi(base, places) * f64::powi(2.0, exponent);
    value.is_finite().then(|| format!("{value:?}"))
}

fn has_radix(numeral: &str) -> bool {
    numeral.starts_with("0x") || numeral.starts_with("0b")
}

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

/// `15` for `0o17`.
fn octal(text: &str) -> Option<String> {
    let digits = text.strip_prefix("0o")?;
    let value = u64::from_str_radix(digits, 8).ok()?;
    Some(value.to_string())
}

/// `5` and `u8` for `5u8`, and `1.5` and `f` for `1.5f`.
fn typed_number(text: &str) -> Option<(&str, &str)> {
    NUMBER_TYPES
        .into_iter()
        .filter_map(|suffix| text.strip_suffix(suffix))
        .map(|number| (number, &text[number.len()..]))
        .find(|(number, _)| {
            let ends_in_digit = number.ends_with(|c: char| c.is_ascii_digit());
            ends_in_digit
                && number
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || byte == b'.')
        })
}
