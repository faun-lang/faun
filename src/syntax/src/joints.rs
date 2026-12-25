//! Finds the mistake when two lines on one row were meant as one.
//!
//! Faun doesn't need a separator between lines, so `let x = 1` is read as the
//! line `let` followed by the line `x = 1`. The error would then be about `let`,
//! an unknown name. The parser records where a line starts in the middle of a
//! row, which is a [`Joint`]. If there is an error on that row, this module
//! looks at the joint for a known mistake, such as another language's `let`.

use super::error::{LateCheck, SyntaxError};
use super::lex::{Kind, Token};
use super::nearby::row_start;
use super::unexpected::Unexpected;

/// Where a line starts on the same row as the line before.
#[derive(Clone, Copy, Debug)]
struct Joint {
    /// The index of the first token of the second line.
    at: usize,
    /// The index of the first token of the item that contains both.
    line: usize,
    /// Whether the second line is a binding or an early return. The author then
    /// meant two lines, as in `(a = 1 b = 2 a + b)`.
    is_meant: bool,
}

/// The joints of a file, in source order.
#[derive(Debug, Default)]
pub(crate) struct Joints(Vec<Joint>);

impl Joints {
    /// Records that a line starts at the token `at`, in the item that starts at
    /// the token `line`.
    pub(crate) fn join(&mut self, at: usize, line: usize) {
        if self.0.last().is_none_or(|last| last.at != at) {
            self.0.push(Joint {
                at,
                line,
                is_meant: false,
            });
        }
    }

    /// Marks the joint at the token `start`, if there is one.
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
        // In `let x = 1`, `let` is reported, and the joint comes after it.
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

    /// Returns the mistake at the start or end of `discarded`, a line that does
    /// nothing. In `f x`, both `f` and `x` are such lines.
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
    /// Returns the known mistake at this joint, if there is one.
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
