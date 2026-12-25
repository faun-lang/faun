//! Rejects the characters that reorder the text shown around them.
//!
//! An editor obeys one inside a string or a comment, and can then show code as
//! part of the text, or text as code. Anywhere else, one is an unknown
//! character already. Text of a right-to-left script needs none of them.

use super::ast::Span;
use super::error::{LateCheck, SyntaxError};
use super::lex::{Kind, Token};
use faun_diagnostics::syntax::literals;

pub(crate) fn validate(tokens: &[Token], source: &str) -> Result<(), SyntaxError> {
    let is_reordering = |c: char| matches!(c, '\u{202a}'..='\u{202e}' | '\u{2066}'..='\u{2069}');
    // Each is three bytes and begins with this one, which little else does.
    if !source.as_bytes().contains(&0xe2) {
        return Ok(());
    }
    let Some((start, character)) = source.char_indices().find(|&(_, c)| is_reordering(c)) else {
        return Ok(());
    };
    let span = Span::new(start, start + character.len_utf8());
    let next = tokens.partition_point(|token| token.end <= span.start);
    let within = tokens.get(next).filter(|token| token.start <= span.start);
    let message = match within.map(|token| token.kind) {
        Some(Kind::StrText) => literals::reordered_string(character),
        Some(Kind::Char) => literals::reordered_character(character),
        _ => literals::reordered_comment(character),
    };
    Err(SyntaxError::late(LateCheck::ReorderedText, span, message))
}
