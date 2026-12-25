//! Tokens the parser cannot continue with, brackets without a partner, and
//! characters that begin no token.

use super::fixes::Fix;
use crate::ERRORS_SHOWN;
use crate::diagnostic::{Advised, Message};

#[must_use]
pub fn source_too_large() -> Message {
    Message::new("this file contains 4 GiB or more")
}

#[must_use]
pub fn nested_too_deeply(deepest: u32) -> Message {
    Message::new(format!("this code nests more than {deepest} levels deep"))
        .help("move part of it into a definition of its own")
}

/// Adds a note to the first error of a file, which says that the compiler did
/// not read the rest of the file.
pub fn note_reading_stopped(first: &mut Message) {
    first.advice.notes.push(format!(
        "the compiler stops reading a file after {ERRORS_SHOWN} errors"
    ));
}

/// `expected` has the grammar's names for the tokens that could come next.
#[must_use]
pub fn unexpected_token(expected: &[&str], found: &str) -> Message {
    let expected = any_of(expected);
    Message::new(format!("expected {expected}, found `{found}`"))
}

/// `a b` between brackets, which `error` reports.
#[must_use]
pub fn missing_comma(error: Message, fix: Fix) -> Message {
    fix.of(error)
}

#[must_use]
pub fn unexpected_keyword(expected: &[&str], keyword: &str) -> Message {
    unexpected_token(expected, keyword)
        .note(format!("`{keyword}` is a keyword, so it cannot be a name"))
}

#[must_use]
pub fn unexpected_end_of_line(expected: &[&str]) -> Message {
    let expected = any_of(expected);
    Message::new(format!("expected {expected} before the end of the line"))
}

#[must_use]
pub fn unexpected_end_of_file(expected: &[&str]) -> Message {
    let expected = any_of(expected);
    Message::new(format!("expected {expected} before the end of the file"))
}

fn any_of(expected: &[&str]) -> String {
    let mut expected = expected.to_vec();
    expected.sort_unstable();
    match expected.split_last() {
        None => "a definition".to_owned(),
        Some((one, [])) => (*one).to_owned(),
        Some((last, others)) => format!("{} or {last}", others.join(", ")),
    }
}

/// A token at a line's end that needs an operand after it.
#[must_use]
pub fn unfinished_line(last: &str) -> Message {
    Message::new(format!("this `{last}` has nothing after it"))
}

#[must_use]
pub fn unopened(close: &str, open: &str) -> Message {
    Message::new(format!("this `{close}` has no opening `{open}`"))
}

#[must_use]
pub fn unclosed(open: &str, close: &str) -> Message {
    Message::new(format!("this `{open}` needs a closing `{close}`"))
}

/// A bracket that closes a block, a list or a record, where the next line is
/// still indented as part of it.
#[must_use]
pub fn closes_early(close: &str) -> Message {
    let ended = match close {
        "]" => "list",
        "}" => "record",
        _ => "block",
    };
    Message::new(format!("this `{close}` ends its {ended} too early"))
        .note(format!("the next line is indented as part of the {ended}"))
        .help("remove it")
}

/// A body of several indented lines that ends with `)` but has no `(`. `before`
/// is the token above it, such as `->` or `then`.
#[must_use]
pub fn unopened_body(before: &str) -> Message {
    Message::new(format!("this `{before}` needs a `(` after it"))
        .help(format!("write `{before} (`"))
}

/// `(a, b]`. `partner` is the bracket that would close `open`.
#[must_use]
pub fn mismatched(open: &str, close: &str, partner: &str) -> Message {
    Message::new(format!("this `{close}` cannot close a `{open}`"))
        .help(format!("write `{partner}`"))
}

/// A `;` at a line's end.
#[must_use]
pub fn semicolon_after_line() -> Message {
    unknown_character(';').help("remove it")
}

/// A `;` between two lines on one row.
#[must_use]
pub fn semicolon_between_lines() -> Message {
    unknown_character(';').help("write what follows it on the next line")
}

/// `\parameter -> body`.
#[must_use]
pub fn backslash_before_name(parameters: &str, body: Option<&str>) -> Message {
    let body = body.unwrap_or("…");
    unknown_character('\\').help(format!(
        "write a lambda's parameters between bars: `|{parameters}| {body}`"
    ))
}

/// `~value`.
#[must_use]
pub fn tilde(fix: Fix) -> Message {
    fix.of(unknown_character('~'))
}

/// A quote of a template string, or of a function between its operands.
#[must_use]
pub fn backtick(fix: Fix) -> Message {
    fix.of(Message::new("unknown character `` ` ``"))
}

/// A character that begins no token. If it is not in ASCII, it may be invisible
/// or look like an ASCII character, so the message gives its code.
#[must_use]
pub fn unknown_character(character: char) -> Message {
    if character.is_ascii_graphic() {
        return Message::new(format!("unknown character `{character}`"));
    }
    let code = format!("U+{:04X}", u32::from(character));
    if character.is_whitespace() {
        return Message::new(format!("unknown character {code}")).help("write a space instead");
    }
    if character.is_control() || is_invisible(character) {
        return Message::new(format!("unknown character {code}")).help("remove it");
    }
    let error = Message::new(format!("unknown character `{character}` ({code})"));
    match character {
        '“' | '”' | '„' | '«' | '»' => error.help("write a straight quote: `\"`"),
        '‘' | '’' => error.help("write a straight quote: `'`"),
        '‐'..='―' | '−' => error.help("write a hyphen: `-`"),
        '！'..='～' => match char::from_u32(u32::from(character) - FULL_WIDTH) {
            Some(narrow) => error.help(format!("write `{narrow}`")),
            None => error,
        },
        _ if character.is_alphanumeric() => {
            error.note("a name contains only ASCII letters, digits and `_`")
        }
        _ => error,
    }
}

/// The distance from an ASCII character to its full-width form.
const FULL_WIDTH: u32 = 0xFEE0;

const fn is_invisible(character: char) -> bool {
    matches!(
        character,
        '\u{ad}'
            | '\u{34f}'
            | '\u{61c}'
            | '\u{115f}'..='\u{1160}'
            | '\u{180b}'..='\u{180e}'
            | '\u{200b}'..='\u{200f}'
            | '\u{202a}'..='\u{202e}'
            | '\u{2060}'..='\u{206f}'
            | '\u{3164}'
            | '\u{fe00}'..='\u{fe0f}'
            | '\u{feff}'
            | '\u{ffa0}'
            | '\u{e0000}'..='\u{e0fff}'
    )
}
