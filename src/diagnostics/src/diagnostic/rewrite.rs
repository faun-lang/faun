//! Help that quotes the reader's own code with a fix applied.
//!
//! A pass has spans but no source text, so it builds a [`Rewrite`] from spans
//! and the text to put around them. The quoted code is read later, when the
//! error is turned into a [`Diagnostic`](super::Diagnostic).

use crate::source::Span;

/// The most characters of code to quote. Longer code becomes `…`.
const SHORT: usize = 40;

/// A help that ends in `code`.
#[derive(Clone, Debug, PartialEq, Eq)]
#[must_use]
pub struct Rewrite {
    pub(crate) help: String,
    pub(crate) code: Vec<Piece>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    /// The code at the span.
    Source(Span),
    /// The code at the span, a value. If it is the section of a field's old
    /// value, such as `.add(1)`, a `…` stands for that value.
    Value(Span),
    /// The code at the span, in parentheses where a `.` after it needs them.
    Receiver(Span),
    /// The code at the span, for use inside a string's `${}`. Code that cannot
    /// be written there becomes `…`.
    Interpolation(Span),
}

impl Piece {
    pub fn text(text: impl Into<String>) -> Self {
        Self::Text(text.into())
    }

    fn written(&self, source: &str) -> String {
        let short = |span: Span| Some(span.text(source)).filter(|code| is_short(code));
        match self {
            Self::Text(text) => text.clone(),
            Self::Source(span) => short(*span).unwrap_or("…").to_owned(),
            Self::Value(span) => value(short(*span).unwrap_or("…")),
            Self::Receiver(span) => match short(*span) {
                Some(code) if is_operand(code) => value(code),
                code => format!("({})", code.unwrap_or("…")),
            },
            Self::Interpolation(span) => value(
                short(*span)
                    .filter(|code| !code.contains(['"', '{', '}', '#']))
                    .unwrap_or("…"),
            ),
        }
    }
}

impl Rewrite {
    #[must_use]
    pub fn written(&self, source: &str) -> String {
        let code: String = self
            .code
            .iter()
            .map(|piece| piece.written(source))
            .collect();
        format!("{}: `{code}`", self.help)
    }
}

/// Writes a `…` for the old value that a section such as `.add(1)` reads.
fn value(code: &str) -> String {
    match code {
        "." => "…".to_owned(),
        _ if code.starts_with('.') => format!("…{code}"),
        _ => code.to_owned(),
    }
}

fn is_short(code: &str) -> bool {
    !code.contains('\n') && code.chars().count() <= SHORT
}

/// Returns whether a `.` after `code` applies to all of it. It does in `f(x)`,
/// but in `-x` or `a + b` it applies only to the last part.
fn is_operand(code: &str) -> bool {
    let mut depth = 0_usize;
    let mut characters = code.chars();
    while let Some(character) = characters.next() {
        match character {
            '"' | '\'' => skip_quoted(&mut characters, character),
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            _ if depth > 0 => {}
            'a'..='z' | 'A'..='Z' | '0'..='9' | '_' | '.' | '?' => {}
            '!' if !code.starts_with('!') => {}
            _ => return false,
        }
    }
    true
}

fn skip_quoted(characters: &mut std::str::Chars<'_>, quote: char) {
    while let Some(character) = characters.next() {
        match character {
            '\\' => {
                characters.next();
            }
            _ if character == quote => return,
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn whole(code: &str) -> Span {
        Span::new(0, code.len())
    }

    #[test]
    fn parenthesizes_a_receiver_only_where_needed() {
        for (code, expected) in [
            ("n", "n"),
            ("f(a, b)", "f(a, b)"),
            ("host.read!(x)?", "host.read!(x)?"),
            ("(a + b)", "(a + b)"),
            ("\"a b\"", "\"a b\""),
            ("'('", "'('"),
            ("a + b", "(a + b)"),
            ("-n", "(-n)"),
            ("!done", "(!done)"),
            ("a\n.b()", "(…)"),
        ] {
            assert_eq!(Piece::Receiver(whole(code)).written(code), expected);
        }
    }

    #[test]
    fn inserts_only_code_an_interpolation_can_contain() {
        for (code, expected) in [("a + b", "a + b"), ("f(\"a\")", "…"), ("{a: 1}", "…")] {
            assert_eq!(Piece::Interpolation(whole(code)).written(code), expected);
        }
    }
}
