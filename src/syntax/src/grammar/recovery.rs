use super::{Marks, Parsed, Parser};
use crate::ast::Span;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::lines::Read;
use crate::nearby::row_start;
use faun_diagnostics::ERRORS_SHOWN;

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
            // Lines indented below a failed one are most likely its own, and
            // what is wrong with them follows from its error. In a file, so
            // are those indented as much as one that is itself indented.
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
        // The lines of an unclosed block are read again as the file's own.
        self.errors.retain(|earlier| earlier.span != mistake.span);
        if !self.follows_on_row(&mistake) {
            self.errors.push(mistake);
        }
    }

    /// Whether the row of `error` failed before it, and a bracket that no
    /// longer pairs then ended the item it was in.
    fn follows_on_row(&self, error: &SyntaxError) -> bool {
        self.errors.last().is_some_and(|last| {
            let between = Span {
                start: last.span.start,
                end: error.span.start,
            };
            between.start < between.end && !between.text(self.source).contains('\n')
        })
    }

    /// Past [`ERRORS_SHOWN`] failures, the parse no longer follows what was
    /// meant, and each failure costs as much as the text before it.
    fn recover(&mut self, start: usize, marks: Marks, failures: usize, enclosing: Enclosing) {
        if failures.max(self.errors.len()) >= ERRORS_SHOWN {
            self.seek(self.tokens.len() - 1);
            return;
        }
        // Skipping from the line's start also skips the rest of any block the
        // error is in.
        self.seek(start);
        self.stacks.truncate(marks);
        self.pass_line(enclosing);
    }

    fn written_since(&self, start: usize) -> Span {
        let first = self.tokens[start].span();
        self.at
            .checked_sub(1)
            .filter(|&last| last >= start)
            .map_or(first, |last| first.through(self.tokens[last].span()))
    }

    /// A line ends where the next token cannot continue it.
    fn line_end(&mut self, enclosing: Enclosing) -> Parsed<()> {
        match self.peek() {
            Kind::Eof => Ok(()),
            Kind::RParen if enclosing == Enclosing::MethodBlock => Ok(()),
            _ if self.breaks_line() => Ok(()),
            kind if kind.begins_item() && kind != Kind::LParen => {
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

    /// Skips to the next token at the line's depth that begins a line and
    /// could begin an item, past the lines that go on with the failed one.
    fn pass_line(&mut self, enclosing: Enclosing) {
        let start = self.at;
        let mut depth = 0_usize;
        let mut first_break = None;
        loop {
            if self.at > start && self.breaks_line() && self.peek().begins_item() {
                if depth == 0 {
                    return;
                }
                if enclosing == Enclosing::File {
                    first_break.get_or_insert(self.at);
                }
            }
            match self.peek() {
                Kind::Eof => {
                    // An unclosed delimiter should not hide later definitions.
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

    /// The index of the first token on the row of the token at `at`.
    pub(super) fn row_start(&self, at: usize) -> usize {
        row_start(self.tokens, self.source, at)
    }

    fn row_column(&self, at: usize) -> usize {
        self.unexpected().column(self.row_start(at))
    }
}
