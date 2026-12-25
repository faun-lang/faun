//! Splits a file or a method block into lines, and finds the next line after an
//! error.
//!
//! One mistake often causes several errors. An error isn't reported if the one
//! before it is earlier on the same row, or if its line is indented below one that
//! failed, since it was probably part of that line.

use super::{Marks, Parsed, Parser};
use crate::ast::Span;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::lines::Read;
use crate::nearby::row_start;
use faun_diagnostics::ERRORS_SHOWN;

/// The place that contains the lines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Enclosing {
    File,
    MethodBlock,
}

impl Parser<'_> {
    pub(super) fn lines(&mut self, enclosing: Enclosing, each: impl FnMut(&mut Self, Read)) {
        let outer = self.line;
        self.lines_until_end(enclosing, each);
        self.line = outer;
    }

    fn lines_until_end(&mut self, enclosing: Enclosing, mut each: impl FnMut(&mut Self, Read)) {
        let mut failed_column = None;
        let mut failures = 0;
        loop {
            match self.peek() {
                Kind::Eof => return,
                Kind::RParen if enclosing == Enclosing::MethodBlock => return,
                _ => {}
            }
            let start = self.at;
            self.line = start;
            let marks = self.stacks.marks();
            // In a file, if the failed line is itself indented, later lines with
            // the same indentation were probably part of the same item.
            let follows_failure = failed_column.is_some_and(|failed| {
                let column = self.row_column(start);
                column > failed || column == failed && column > 0 && enclosing == Enclosing::File
            });
            let line = self
                .line()
                .and_then(|line| self.line_end(enclosing).map(|()| line));
            let line = match line {
                Ok(line) => {
                    if !follows_failure {
                        failed_column = None;
                    }
                    Some(line)
                }
                Err(error) => {
                    failures += 1;
                    if !follows_failure {
                        failed_column = Some(self.row_column(start));
                        self.report(error);
                    }
                    self.recover(start, marks, failures, enclosing);
                    None
                }
            };
            let span = self.written_since(start);
            each(self, Read { line, span });
        }
    }

    fn report(&mut self, error: SyntaxError) {
        let mistake = self
            .joints
            .explain(error, self.current, self.tokens, self.source);
        // After an unclosed `(`, the lines of its block are parsed again as lines
        // of the file, and can repeat an error.
        self.errors.retain(|earlier| earlier.span != mistake.span);
        if !self.follows_on_row(&mistake) {
            self.errors.push(mistake);
        }
    }

    /// Whether the last error is earlier on the same row.
    fn follows_on_row(&self, error: &SyntaxError) -> bool {
        self.errors.last().is_some_and(|last| {
            let between = Span {
                start: last.span.start,
                end: error.span.start,
            };
            between.start < between.end && !between.text(self.source).contains('\n')
        })
    }

    /// Skips the line that failed. After [`ERRORS_SHOWN`] errors, skips the rest
    /// of the file.
    fn recover(&mut self, start: usize, marks: Marks, failures: usize, enclosing: Enclosing) {
        if failures.max(self.errors.len()) >= ERRORS_SHOWN {
            self.seek(self.tokens.len() - 1);
            return;
        }
        // Starts from the line's first token, to skip all of a block that has
        // the error inside it.
        self.seek(start);
        self.stacks.truncate(marks);
        self.pass_line(enclosing);
        self.joints.truncate(self.at);
    }

    /// Returns the span from the token `start` to the last one parsed.
    fn written_since(&self, start: usize) -> Span {
        let first = self.tokens[start].span();
        self.at
            .checked_sub(1)
            .filter(|&last| last >= start)
            .map_or(first, |last| first.through(self.tokens[last].span()))
    }

    /// Checks that a line ends here: at a row's end, or where another line can
    /// start.
    fn line_end(&mut self, enclosing: Enclosing) -> Parsed<()> {
        match self.peek() {
            Kind::Eof => Ok(()),
            Kind::RParen if enclosing == Enclosing::MethodBlock => Ok(()),
            _ if self.breaks_line() => Ok(()),
            kind if begins_item(kind) => {
                self.join_lines();
                Ok(())
            }
            _ => {
                self.note("a new line");
                if enclosing == Enclosing::MethodBlock {
                    self.note("`)`");
                }
                Err(self.fail())
            }
        }
    }

    /// Skips to the next row that is outside any brackets and starts like a
    /// definition.
    fn pass_line(&mut self, enclosing: Enclosing) {
        let start = self.at;
        let mut depth = 0_usize;
        let mut first_break = None;
        loop {
            if self.at > start && self.breaks_line() && begins_line(self.peek()) {
                if depth == 0 {
                    return;
                }
                if enclosing == Enclosing::File {
                    first_break.get_or_insert(self.at);
                }
            }
            match self.peek() {
                Kind::Eof => {
                    // A bracket was never closed. Continues inside it, so that
                    // later definitions are still checked.
                    if depth > 0
                        && let Some(at) = first_break
                    {
                        self.seek(at);
                    }
                    return;
                }
                Kind::RParen if depth == 0 && enclosing == Enclosing::MethodBlock => return,
                Kind::LParen | Kind::CallParen | Kind::LBracket | Kind::LBrace => {
                    depth += 1;
                }
                Kind::RParen | Kind::RBracket | Kind::RBrace => depth = depth.saturating_sub(1),
                _ => {}
            }
            self.bump();
        }
    }

    pub(super) fn row_start(&self, at: usize) -> usize {
        row_start(self.tokens, self.source, at)
    }

    fn row_column(&self, at: usize) -> usize {
        self.unexpected().column(self.row_start(at))
    }
}

const fn begins_item(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Ident
            | Kind::EffectIdent
            | Kind::TypeIdent
            | Kind::KwPackage
            | Kind::KwImport
            | Kind::KwExport
            | Kind::KwExpect
    )
}

/// Whether a line, once one has failed, can start again at `kind`. No item
/// starts with a `(`, but it starts a new error instead of hiding one.
const fn begins_line(kind: Kind) -> bool {
    begins_item(kind) || matches!(kind, Kind::LParen)
}
