//! Finds one mistake in what reads as two lines on a row.
//!
//! No separator stands between lines, so `let x = 1` reads as the line `let`
//! and the line `x = 1`, and `f x` as `f` and `x`. Two lines on a row are
//! allowed, `(a = 1 b = 2 a + b)`, and only what fails near them tells that
//! one was meant: the parser notes each [`Joint`] as it passes, and an error
//! is then explained by the first joint before it that spells a known mistake.

use super::error::{LateCheck, SyntaxError};
use super::lex::{Kind, Token};
use super::nearby::row_start;
use super::unexpected::Unexpected;

/// Where a line follows another on its row.
#[derive(Clone, Copy, Debug)]
struct Joint {
    /// The index of the second line's first token.
    at: usize,
    /// The index of the first token of the item the first line is in.
    line: usize,
    /// Whether the second line turned out to be a binding or an early return,
    /// which no mistaken half of a line does.
    is_meant: bool,
}

/// The joints of a file, in the order they were passed.
#[derive(Debug, Default)]
pub(crate) struct Joints(Vec<Joint>);

impl Joints {
    /// Notes that a line begins at the token `at` on the row of the one before
    /// it, in the item whose first token is `line`.
    pub(crate) fn join(&mut self, at: usize, line: usize) {
        if self.0.last().is_none_or(|last| last.at != at) {
            self.0.push(Joint {
                at,
                line,
                is_meant: false,
            });
        }
    }

    /// Marks the joint before the line that began at `start`, if there is one.
    pub(crate) fn mark_meant(&mut self, start: usize) {
        if let Ok(joint) = self.0.binary_search_by_key(&start, |joint| joint.at) {
            self.0[joint].is_meant = true;
        }
    }

    /// The first mistake at a joint on the row of `error`, up to it, or else
    /// `error`. `reached` is the token the parser stopped at. A token that
    /// cannot be read is a mistake of its own.
    pub(crate) fn explain(
        &self,
        error: SyntaxError,
        reached: Token,
        tokens: &[Token],
        source: &str,
    ) -> SyntaxError {
        if error.late == Some(LateCheck::Depth) {
            return error;
        }
        // A discarded name is itself the mistake, with the joint after it.
        let last = if error.late == Some(LateCheck::DiscardedValue) {
            reached.start
        } else {
            error.span.start
        };
        let after = tokens.partition_point(|token| token.start <= last);
        let at = after.saturating_sub(1);
        if tokens[at].kind == Kind::Error {
            return error;
        }
        let row = row_start(tokens, source, at);
        let from = self.0.partition_point(|joint| joint.at <= row);
        self.0[from..]
            .iter()
            .take_while(|joint| joint.at < after)
            .filter(|joint| !joint.is_meant)
            .find_map(|joint| joint.mistake(&error, tokens, source))
            .unwrap_or(error)
    }

    /// The mistake at either end of a line whose value nothing reads, as `f`
    /// and `x` are in a block's `f x`.
    pub(crate) fn explain_discarded(
        &self,
        discarded: &SyntaxError,
        tokens: &[Token],
        source: &str,
    ) -> Option<SyntaxError> {
        self.0
            .iter()
            .filter(|joint| {
                tokens[joint.at].start == discarded.span.start
                    || tokens[joint.at - 1].end == discarded.span.end
            })
            .find_map(|joint| joint.mistake(discarded, tokens, source))
    }
}

impl Joint {
    /// The mistake here that `error` follows from, if a known one.
    fn mistake(&self, error: &SyntaxError, tokens: &[Token], source: &str) -> Option<SyntaxError> {
        let unexpected = Unexpected {
            tokens,
            line: self.line,
            at: self.at,
            source,
            expected: &["a new line"],
        };
        let mut mistake = unexpected.mistake()?;
        mistake.late = error.late;
        Some(mistake)
    }
}
