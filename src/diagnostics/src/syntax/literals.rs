//! Strings, characters, numbers and their escapes.

use crate::diagnostic::{Advised, Message};

#[must_use]
pub fn unknown_escape(escaped: char) -> Message {
    unlisted_escape(escaped).help(r"write `\\` for a backslash")
}

/// `\xe9`, whose `code` is two hexadecimal digits.
#[must_use]
pub fn hexadecimal_escape(code: &str) -> Message {
    unlisted_escape('x').help(format!(
        "write the character's code in braces: `\\u{{{code}}}`"
    ))
}

fn unlisted_escape(escaped: char) -> Message {
    Message::new(format!("unknown escape `\\{escaped}`"))
        .note(r#"the escapes are `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\'`, `\$` and `\u{…}`"#)
}

#[must_use]
pub fn unfinished_escape() -> Message {
    Message::new("this text cannot end with a backslash")
}

/// `\u41`, whose `code` is the digits after the `u`.
#[must_use]
pub fn malformed_unicode_escape(code: Option<&str>) -> Message {
    let code = code.unwrap_or("…");
    Message::new(r"this `\u` escape needs one to six hexadecimal digits in braces").help(format!(
        "write the character's code in braces: `\\u{{{code}}}`"
    ))
}

#[must_use]
pub fn escape_of_no_character(code: u32) -> Message {
    let error = Message::new(format!("`\\u{{{code:x}}}` is not a character"));
    if (0xD800..=0xDFFF).contains(&code) {
        return error.note("codes from `d800` to `dfff` are halves of a character in UTF-16");
    }
    error.note("the last character is `10ffff`")
}

#[must_use]
pub fn unclosed_string() -> Message {
    Message::new("this string needs a closing `\"`")
}

#[must_use]
pub fn unclosed_character() -> Message {
    Message::new("this character needs a closing `'`")
}

/// `'\'`.
#[must_use]
pub fn backslash_character() -> Message {
    unclosed_character()
        .note(r"`\'` is a quote, not a backslash")
        .help(r"write a backslash as `'\\'`")
}

#[must_use]
pub fn empty_character() -> Message {
    Message::new("this character is empty").help("write an empty string in double quotes: `\"\"`")
}

/// `'text'`. `string` is the same text with the escapes that a string needs.
#[must_use]
pub fn several_characters(text: &str, string: &str) -> Message {
    Message::new(format!("`'{text}'` is more than one character"))
        .help(format!("write a string in double quotes: `\"{string}\"`"))
}

#[must_use]
pub fn not_one_character(written: &str) -> Message {
    Message::new(format!("`{written}` is not one character"))
}

#[must_use]
pub fn decimal_as_integer(written: &str) -> Message {
    Message::new(format!("`{written}` is a decimal, not an integer"))
}

/// A number with nothing after its `0x` or `0b`.
#[must_use]
pub fn number_needs_digits(prefix: &str) -> Message {
    Message::new(format!("this number needs digits after its `{prefix}`"))
}

/// `1.5e`, where `written` is all of that code.
#[must_use]
pub fn number_needs_exponent(written: &str) -> Message {
    Message::new("this number needs digits after its `e`")
        .help(format!("write the exponent: `{written}…`"))
}

/// `limit` applies to both signs.
#[must_use]
pub fn exponent_outside_limit(limit: u32) -> Message {
    Message::new(format!("this exponent is outside ±{limit}"))
        .note("a float that far from 1 rounds to zero or infinity")
}

#[must_use]
pub fn number_with_character(wrong: char) -> Message {
    Message::new(format!("this number cannot contain `{wrong}`"))
        .note("a number is written in base 10, in base 16 after `0x`, or in base 2 after `0b`")
}

/// `5u8` or `1.5f`.
#[must_use]
pub fn number_with_type(number: &str, suffix: &str) -> Message {
    Message::new(format!(
        "this number cannot have a type after it, `{suffix}`"
    ))
    .note("a signature or the number's use decides its type")
    .help(format!("remove the `{suffix}`: `{number}`"))
}

/// `0o17`, which is `decimal` in base 10.
#[must_use]
pub fn octal_number(decimal: &str) -> Message {
    Message::new("this number cannot be in base 8")
        .help(format!("write it in base 10: `{decimal}`"))
}

/// `1_000`, which is `joined` without the `_`.
#[must_use]
pub fn number_with_underscore(joined: &str) -> Message {
    Message::new("this number cannot contain `_`")
        .help(format!("write the digits together: `{joined}`"))
}

/// `0x1.8`, which is `decimal` in base 10.
#[must_use]
pub fn decimal_in_another_base(decimal: Option<&str>) -> Message {
    let error = Message::new("this number cannot contain `.`");
    match decimal {
        Some(decimal) => error.help(format!("write a decimal in base 10: `{decimal}`")),
        None => error.help("write a decimal in base 10"),
    }
}

/// `.5`.
#[must_use]
pub fn decimal_needs_whole(digits: &str) -> Message {
    Message::new("this decimal needs a digit before its `.`").help(format!("write `0.{digits}`"))
}

/// `1.`, or `1.e5`, whose `exponent` is `e5`.
#[must_use]
pub fn decimal_needs_fraction(whole: &str, exponent: &str) -> Message {
    Message::new("this decimal needs a digit after its `.`")
        .help(format!("write `{whole}.0{exponent}`"))
}

/// A quote that ends a string too early, as in `"a "b" c"`. `is_in_braces` is
/// true if the string has a `{` before the quote, as in `"{f("b")}"`.
#[must_use]
pub fn quote_ends_string(is_in_braces: bool) -> Message {
    Message::new("this quote ends the string").help(if is_in_braces {
        "bind the value on the line above, and write its name: `${name}`"
    } else {
        r#"write a quote inside the string as `\"`"#
    })
}

/// A quote, a `#` or a brace, `written`, in a string's `${…}`.
#[must_use]
pub fn interpolation_cannot_contain(written: &str) -> Message {
    let bind = "bind the value on the line above, and write its name: `${name}`";
    match written {
        "\"" => Message::new("this `${…}` cannot contain a string").help(bind),
        "#" => Message::new("this `${…}` cannot contain a comment")
            .help("write the comment on the line above"),
        _ => Message::new(format!("this `${{…}}` cannot contain `{written}`")).help(bind),
    }
}

/// The call that pads an interpolation's text.
#[derive(Clone, Copy, Debug)]
pub struct Padding<'a> {
    pub value: &'a str,
    pub method: &'a str,
    /// The width, where it was written as a number.
    pub width: Option<&'a str>,
}

/// `${value:<12}`.
#[must_use]
pub fn interpolation_with_width(padding: Option<Padding<'_>>) -> Message {
    let error = Message::new("this `${…}` cannot have a width");
    let Some(Padding {
        value,
        method,
        width,
    }) = padding
    else {
        return error.help("pad its text with `pad_end` or `pad_start`");
    };
    let width = width.unwrap_or("n");
    error.help(format!(
        "pad its text outside the string: `\"${{{value}}}\".{method}({width})`"
    ))
}

const REORDERS: &str =
    "it is invisible, and changes the order in which the text around it is shown";

/// A character in a string that reorders the text shown around it.
#[must_use]
pub fn reordered_string(character: char) -> Message {
    let code = u32::from(character);
    Message::new(format!("this string cannot contain U+{code:04X}"))
        .note(REORDERS)
        .help(format!("write `\\u{{{code:x}}}`"))
}

/// A character literal that reorders the text shown around it.
#[must_use]
pub fn reordered_character(character: char) -> Message {
    let code = u32::from(character);
    Message::new(format!("this literal cannot contain U+{code:04X}"))
        .note(REORDERS)
        .help(format!("write `'\\u{{{code:x}}}'`"))
}

/// A character in a comment that reorders the text shown around it.
#[must_use]
pub fn reordered_comment(character: char) -> Message {
    let code = u32::from(character);
    Message::new(format!("this comment cannot contain U+{code:04X}"))
        .note(REORDERS)
        .help("remove it")
}
