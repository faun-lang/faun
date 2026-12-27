//! Explains strings and characters that end too early or never, and the
//! `f"a {b}"` of Python.

use super::records::is_field_name;
use super::{Kind, Part, Span, SyntaxError, Unexpected, index};
use crate::lex::Kind::{Ident, KwImport, Number, StrEnd, StrStart};
use crate::literal::decode_text;
use faun_diagnostics::syntax::{foreign, literals};

impl Unexpected<'_> {
    pub(super) fn string_mistake(&self, kind: Kind) -> Option<SyntaxError> {
        if self.kind(-1) == StrEnd && self.touches_previous() {
            let is_code = kind.is_name() || matches!(kind, Number | StrStart);
            return is_code.then(|| self.code_after_string()).flatten();
        }
        if kind != StrStart {
            return None;
        }
        if self.kind(-1) == Ident && self.text(-1) == "f" && self.touches_previous() {
            let string = self.code.group(self.at).and_then(Part::shown);
            let written = string.and_then(with_interpolations);
            return Some(self.error_at(-1, -1, foreign::string_with_prefix(written.as_deref())));
        }
        let is_imported =
            self.at == self.code.line + 1 && self.code.kind_at(self.code.line) == KwImport;
        is_imported.then(|| self.import_of_string())
    }

    /// Explains `"a "b" c"`, whose `b` is the token.
    fn code_after_string(&self) -> Option<SyntaxError> {
        let end = self.at - 1;
        let start = self.code.opening_of(end)?;
        let string = self.code.part(start..end + 1).span()?;
        let text = string.text(self.code.source);
        // A closing quote is missing somewhere above, so this string began at
        // the quote that was meant to end the next one.
        if text.contains('\n') {
            let quote = self.code.tokens[start].span();
            return Some(SyntaxError::new(quote, literals::unclosed_string()));
        }
        let is_in_braces = text.rfind('{') > text.rfind('}');
        Some(self.error_at(-1, -1, literals::quote_ends_string(is_in_braces)))
    }

    pub(super) fn unterminated_string(&self) -> SyntaxError {
        let quote = (0..self.at)
            .rev()
            .find(|&at| self.code.kind_at(at) == StrStart)
            .unwrap_or(self.at);
        SyntaxError::new(self.code.tokens[quote].span(), literals::unclosed_string())
    }

    /// Explains `'`, `''`, `'ab'`, `'\'` and `'\q'`.
    pub(super) fn unreadable_character(&self) -> SyntaxError {
        let start = index(self.code.tokens[self.at].start);
        let row = self.code.source[start..].lines().next().unwrap_or_default();
        let Some(length) = closing_quote(&row[1..]) else {
            return self.here(literals::unclosed_character());
        };
        let text = &row[1..=length];
        if text == "\\" {
            return self.here(literals::backslash_character());
        }
        if let Err(mut error) = decode_text(text) {
            error.span = Span::new(
                start + 1 + index(error.span.start),
                start + 1 + index(error.span.end),
            );
            error.late = None;
            return error;
        }
        let message = if text.is_empty() {
            literals::empty_character()
        } else {
            literals::several_characters(text, &escaped_for_string(text))
        };
        SyntaxError::new(Span::new(start, start + length + 2), message)
    }
}

/// Returns the position of the `'` that ends `ab'` or `a\'b'`. In `\'`, it is the
/// only one.
fn closing_quote(text: &str) -> Option<usize> {
    let mut quotes = text.match_indices('\'').map(|(at, _)| at);
    let first = quotes.next()?;
    if !text[..first].ends_with('\\') {
        return Some(first);
    }
    quotes.next().or(Some(first))
}

/// Returns `"a ${b}"` for `"a {b}"`, if every `{…}` contains a name.
fn with_interpolations(string: &str) -> Option<String> {
    let mut parts = string.split('{');
    let mut written = parts.next()?.to_owned();
    for part in parts {
        let (name, _) = part.split_once('}')?;
        let is_path = !name.is_empty() && name.split('.').all(is_field_name);
        if !is_path {
            return None;
        }
        written.push_str("${");
        written.push_str(part);
    }
    Some(written)
}

/// Returns `a\"b` for the `a"b` of `'a"b'`, to write between double quotes.
fn escaped_for_string(text: &str) -> String {
    let mut written = String::with_capacity(text.len());
    let mut is_escaped = false;
    let mut characters = text.chars().peekable();
    while let Some(character) = characters.next() {
        let interpolations = character == '$' && characters.peek() == Some(&'{');
        if !is_escaped && (character == '"' || interpolations) {
            written.push('\\');
        }
        is_escaped = character == '\\' && !is_escaped;
        written.push(character);
    }
    written
}
