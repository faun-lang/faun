//! Quotes the reader's own code in a help, fixed.
//!
//! A pass has no source text, so it says how the code is written around the
//! spans it quotes, and the text is read when the error is rendered.

use crate::source::Span;

/// Longer code is written `…`.
const SHORT: usize = 40;

/// A help that ends in `code`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rewrite {
    pub(crate) help: String,
    pub(crate) code: Vec<Piece>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    /// The code at the span.
    Source(Span),
    /// The code at the span, in parentheses where a `.` after it needs them.
    Receiver(Span),
    /// The code at the span, inside a string's `${}`.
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
            Self::Receiver(span) => match short(*span) {
                Some(code) if is_operand(code) => code.to_owned(),
                code => format!("({})", code.unwrap_or("…")),
            },
            Self::Interpolation(span) => short(*span)
                .filter(|code| !code.contains(['"', '{', '}', '#']))
                .unwrap_or("…")
                .to_owned(),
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

fn is_short(code: &str) -> bool {
    !code.contains('\n') && code.chars().count() <= SHORT
}

/// Whether a `.` after `code` applies to all of it, as in `f(x)` and not in
/// `-x` or `a + b`.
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
