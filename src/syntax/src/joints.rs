//! Finds the mistake when two lines on one row were meant as one.
//!
//! Faun doesn't need a separator between the lines of a block, so `let x = 1` is
//! read as the line `let` followed by the line `x = 1`. The error would then be
//! that the value of `let` is unused. The parser records where a line starts in
//! the middle of a row, which is a [`Joint`]. If there is an error on that row,
//! this module looks at the joint for a known mistake, such as the `let` of
//! another language.

use super::code::{Code, row_start};
use super::error::{LateCheck, SyntaxError};
use super::lex::{Kind, Token};
use super::mistakes::Unexpected;

/// Where a line starts on the same row as the line before.
#[derive(Clone, Copy, Debug)]
struct Joint {
    /// The index of the first token of the second line.
    at: usize,
    /// The index of the first token of the item that contains the first line.
    line: usize,
    /// Whether the second line was parsed as a binding or an early return. An
    /// error after it is about something else. `let x = 1` fails before this is
    /// set, because `let` is rejected first.
    is_meant: bool,
}

/// The joints of a file, in source order.
#[derive(Debug, Default)]
pub(crate) struct Joints(Vec<Joint>);

impl Joints {
    /// Records that a line starts at the token `at`. The line before it is in the
    /// item that starts at the token `line`.
    pub(crate) fn join(&mut self, at: usize, line: usize) {
        if self.0.last().is_none_or(|last| last.at != at) {
            self.0.push(Joint {
                at,
                line,
                is_meant: false,
            });
        }
    }

    /// Removes the joints from the token `at` on, before the parser reads
    /// those tokens again.
    pub(crate) fn truncate(&mut self, at: usize) {
        let kept = self.0.partition_point(|joint| joint.at < at);
        self.0.truncate(kept);
    }

    /// Sets `is_meant` on the joint at the token `start`, if there is one.
    pub(crate) fn mark_meant(&mut self, start: usize) {
        if let Ok(joint) = self.0.binary_search_by_key(&start, |joint| joint.at) {
            self.0[joint].is_meant = true;
        }
    }

    /// Returns the first mistake at a joint on the row of `error`, or `error` if
    /// there is none. `reached` is the token where the parser stopped.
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
        // The error is at the `let` of `let x = 1`, and the joint is at the `x`,
        // so the search has to go past the error.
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

    /// Looks for a mistake at the joints before and after `discarded`, a line
    /// whose value is unused, such as the `f` of `f x`.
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
    fn mistake(&self, error: &SyntaxError, tokens: &[Token], source: &str) -> Option<SyntaxError> {
        let unexpected = Unexpected {
            code: Code {
                tokens,
                source,
                line: self.line,
            },
            at: self.at,
            expected: &["a new line"],
        };
        let mut mistake = unexpected.mistake()?;
        mistake.late = error.late;
        Some(mistake)
    }
}
