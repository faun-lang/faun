//! Strings, characters, numerals and their escapes.

use crate::diagnostic::{Advised, Message};

#[must_use]
pub fn unknown_escape(escaped: char) -> Message {
    unlisted_escape(escaped).help(r"write `\\` for a backslash")
}

/// `\xe9`, whose `code` is two hexadecimal digits.
#[must_use]
pub fn hexadecimal_escape(code: &str) -> Message {
    unlisted_escape('x').help(format!("write the character's code: `\\u{{{code}}}`"))
}

fn unlisted_escape(escaped: char) -> Message {
    Message::from(format!("unknown escape `\\{escaped}`"))
        .note(r#"the escapes are `\n`, `\r`, `\t`, `\0`, `\\`, `\"`, `\'`, `\$` and `\u{…}`"#)
}

#[must_use]
pub fn unfinished_escape() -> Message {
    Message::from("this text cannot end with a backslash")
}

#[must_use]
pub fn malformed_unicode_escape() -> Message {
    Message::from(r"this `\u` escape needs one to six hexadecimal digits in braces")
        .help(r"write the character's code: `\u{e9}`")
}

#[must_use]
pub fn escape_of_no_character(code: u32) -> Message {
    Message::from(format!("`\\u{{{code:x}}}` is not a character"))
}

#[must_use]
pub fn unclosed_string() -> Message {
    Message::from("this string needs a closing `\"`")
}

#[must_use]
pub fn unclosed_character() -> Message {
    Message::from("this character needs a closing `'`")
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
    Message::from("this character is empty").help("write an empty string in double quotes: `\"\"`")
}

/// `'text'`.
#[must_use]
pub fn several_characters(text: &str) -> Message {
    let error = Message::from(format!("`'{text}'` is more than one character"));
    if text.contains(['"', '\\', '$']) {
        error.help("write a string in double quotes")
    } else {
        error.help(format!("write a string in double quotes: `\"{text}\"`"))
    }
}

#[must_use]
pub fn not_one_character(written: &str) -> Message {
    Message::from(format!("`{written}` is not one character"))
}

#[must_use]
pub fn not_a_numeral(written: &str) -> Message {
    Message::from(format!("`{written}` is not a numeral"))
}

#[must_use]
pub fn not_a_decimal(written: &str) -> Message {
    Message::from(format!("`{written}` is not a decimal"))
}

#[must_use]
pub fn decimal_as_integer(written: &str) -> Message {
    Message::from(format!("`{written}` is a decimal, not an integer"))
}

/// A numeral with nothing after its `0x` or `0b`.
#[must_use]
pub fn numeral_needs_digits(prefix: &str) -> Message {
    Message::from(format!("this numeral needs digits after `{prefix}`"))
}

#[must_use]
pub fn numeral_needs_exponent() -> Message {
    Message::from("this numeral needs digits after its `e`").help("write the exponent: `1e2`")
}

/// `limit` applies to both signs.
#[must_use]
pub fn exponent_outside_limit(limit: u32) -> Message {
    Message::from(format!("this exponent is outside ±{limit}"))
        .note("a float that far from 1 rounds to zero or infinity")
}

#[must_use]
pub fn numeral_with_character(wrong: char) -> Message {
    Message::from(format!("this numeral cannot contain `{wrong}`"))
        .note("a numeral is written in base 10, in base 16 after `0x`, or in base 2 after `0b`")
}

/// `1_000`, which is `joined` without the `_`.
#[must_use]
pub fn numeral_with_underscore(joined: &str) -> Message {
    Message::from("this numeral cannot contain `_`")
        .help(format!("write the digits together: `{joined}`"))
}

/// `0x1.8`.
#[must_use]
pub fn decimal_in_another_base() -> Message {
    Message::from("this numeral cannot contain `.`").help("write a decimal in base 10: `1.5`")
}

/// `.5`.
#[must_use]
pub fn decimal_needs_whole(digits: &str) -> Message {
    Message::from("this decimal needs a digit before its `.`").help(format!("write `0.{digits}`"))
}

/// `1.`, or `1.e5`, whose `exponent` is `e5`.
#[must_use]
pub fn decimal_needs_fraction(whole: &str, exponent: &str) -> Message {
    Message::from("this decimal needs a digit after its `.`")
        .help(format!("write `{whole}.0{exponent}`"))
}

/// A quote, a `#` or a brace, `written`, in a string's `${…}`.
#[must_use]
pub fn splice_cannot_contain(written: &str) -> Message {
    let bind = "bind the value on the line above, and splice its name: `${name}`";
    match written {
        "\"" => Message::from("this splice cannot contain a string").help(bind),
        "#" => Message::from("this splice cannot contain a comment")
            .help("write the comment on the line above"),
        _ => Message::from(format!("this splice cannot contain `{written}`")).help(bind),
    }
}

/// The call that pads a splice's text.
#[derive(Clone, Copy, Debug)]
pub struct Padding<'a> {
    pub value: &'a str,
    pub method: &'a str,
    /// The width, where it was written as a number.
    pub width: Option<&'a str>,
}

/// `${value:<12}`.
#[must_use]
pub fn splice_with_width(padding: Option<Padding<'_>>) -> Message {
    let error = Message::from("a splice takes no width");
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
    Message::from(format!("a string cannot contain U+{code:04X}"))
        .note(REORDERS)
        .help(format!("write `\\u{{{code:x}}}`"))
}

/// A character in a comment that reorders the text shown around it.
#[must_use]
pub fn reordered_comment(character: char) -> Message {
    let code = u32::from(character);
    Message::from(format!("a comment cannot contain U+{code:04X}"))
        .note(REORDERS)
        .help("remove it")
}
