//! Finds a bracket without its partner by how the lines are indented.
//!
//! ```text
//! f(x) -> (
//!   y = (x + 1
//!   y
//! )
//!
//! h(x) -> x
//! ```
//!
//! The parser takes the `)` as the partner of the second `(`, and first fails
//! at the `->` of `h`. But the `)` is indented like the line of the first `(`,
//! so the second isn't closed.
//!
//! Indentation has no meaning in Faun, so this runs only after the parser has
//! found an error.

use super::ast::Span;
use super::code::{Code, index};
use super::error::SyntaxError;
use super::grammar::operators;
use super::lex::{Kind, Token};
use super::mistakes::unclosed;
use faun_diagnostics::syntax::tokens as token_errors;
use std::ops::RangeInclusive;

/// Replaces the `errors` that unpaired brackets lead to with an error at each
/// of these brackets. The errors are in the order of the file.
pub(crate) fn correct(errors: &mut Vec<SyntaxError>, tokens: &[Token], source: &str) {
    let mut code = Code::new(tokens, source, 0);
    while let Some(problem) = code.unpaired() {
        let resumed = code.definition_after(problem.at);
        problem.correct(errors, resumed);
        let next = code
            .tokens
            .partition_point(|token| index(token.start) < resumed);
        code.tokens = &code.tokens[next..];
    }
}

struct Unpaired {
    at: usize,
    /// A mismatch such as `(a, b]` already has a parser error.
    error: Option<SyntaxError>,
    /// Here a parser error can say more, as in `g(x y`.
    explained: RangeInclusive<usize>,
    around: Vec<Span>,
}

impl Unpaired {
    fn correct(self, errors: &mut Vec<SyntaxError>, resumed: usize) {
        let last = *self.explained.end();
        // Errors before the bracket and after its definition have other causes.
        // An error at an enclosing bracket only says that it isn't closed either.
        let keep = |error: &SyntaxError| {
            let start = index(error.span.start);
            (start <= last || start >= resumed) && !self.around.contains(&error.span)
        };
        let found = errors.len();
        if self.error.is_some() || errors.iter().any(keep) {
            errors.retain(keep);
        }
        let Some(error) = self.error else {
            return;
        };
        if errors
            .iter()
            .any(|e| self.explained.contains(&index(e.span.start)))
        {
            return;
        }
        // If nothing was removed, the bracket made the parser fail at
        // the next definition.
        if errors.len() == found {
            let next = errors.partition_point(|e| index(e.span.start) <= last);
            if next < found {
                errors.remove(next);
            }
        }
        let place = errors.partition_point(|e| e.span.start < error.span.start);
        errors.insert(place, error);
    }
}

/// A bracket's token and the indentation of its row.
#[derive(Clone, Copy)]
struct Open {
    at: usize,
    indent: usize,
}

impl Code<'_> {
    /// Finds the first bracket whose partner is missing.
    fn unpaired(&self) -> Option<Unpaired> {
        let mut open: Vec<Open> = Vec::new();
        let mut left_over = None;
        // Last closing bracket on this row whose partner ended a row.
        let mut closed = None;
        let mut indent = 0;
        for (at, kind, begins_row) in self.rows_from(0) {
            // A missing quote can make the lexer read text as code.
            if matches!(kind, Kind::Error | Kind::Nested) {
                return None;
            }
            if begins_row {
                indent = self.column(at);
                if left_over.is_none()
                    && let Some((close, opened, depth)) = closed.take()
                    && open.len() <= depth
                    && !continues_value(kind)
                {
                    left_over = self.closed_early(close, opened, indent, &open);
                }
                if self.is_outside(at, indent, &open) {
                    return self.unclosed(&open);
                }
            }
            if kind.is_opening() {
                open.push(Open { at, indent });
            } else if kind.is_closing() {
                let Some(opened) = open.pop() else {
                    return left_over.or_else(|| self.unopened(at, &open));
                };
                if left_over.is_none() && !pairs(self.kind_at(opened.at), kind) {
                    return Some(self.row_mistake(at, &[], None));
                }
                if self.begins_code_row(opened.at + 1) {
                    closed = Some((at, opened, open.len()));
                }
            }
        }
        self.unclosed(&open)
    }

    /// The next row is indented as if `close` hadn't closed `opened`.
    fn closed_early(
        &self,
        close: usize,
        opened: Open,
        indent: usize,
        open: &[Open],
    ) -> Option<Unpaired> {
        // A closing bracket on its own row may line up with its opening.
        if indent <= opened.indent
            || self.begins_code_row(close) && self.column(close) <= opened.indent
        {
            return None;
        }
        if let Some(missing) = self.unopened(close, open) {
            return Some(missing);
        }
        let token = self.tokens[close];
        let message = token_errors::closes_early(token.text(self.source));
        let mut problem =
            self.row_mistake(close, open, Some(SyntaxError::new(token.span(), message)));
        problem.explained = index(self.tokens[opened.at].end)..=index(token.start);
        Some(problem)
    }

    /// The innermost bracket left open.
    fn unclosed(&self, open: &[Open]) -> Option<Unpaired> {
        let (last, outer) = open.split_last()?;
        let error = unclosed(self.tokens[last.at], self.source);
        Some(self.row_mistake(last.at, outer, Some(error)))
    }

    fn row_mistake(&self, at: usize, open: &[Open], error: Option<SyntaxError>) -> Unpaired {
        let from = index(self.tokens[at].start);
        let start = self.source[..from].rfind('\n').map_or(0, |i| i + 1);
        let end = self.source[from..]
            .find('\n')
            .map_or(self.source.len(), |i| from + i);
        let around = open.iter().map(|o| self.tokens[o.at].span()).collect();
        Unpaired {
            at,
            error,
            explained: start..=end,
            around,
        }
    }

    /// Whether the row that begins at `at` is indented as if a bracket that is
    /// still open had been closed: a `)` below the line of an outer `(`, or a
    /// definition that isn't indented.
    fn is_outside(&self, at: usize, indentation: usize, open: &[Open]) -> bool {
        let Some((innermost, outer)) = open.split_last() else {
            return false;
        };
        let kind = self.kind_at(at);
        if kind.is_closing() {
            innermost.indent > indentation
                && outer
                    .iter()
                    .any(|outer| outer.indent == indentation && pairs(self.kind_at(outer.at), kind))
        } else {
            indentation == 0 && self.begins_definition(at)
        }
    }

    /// Returns where the next definition after the token at `at` begins in the
    /// source.
    fn definition_after(&self, at: usize) -> usize {
        self.rows_from(at + 1)
            .find(|&(i, _, begins)| begins && self.column(i) == 0 && self.begins_definition(i))
            .map_or(self.source.len() + 1, |(i, _, _)| {
                index(self.tokens[i].start)
            })
    }

    /// A line break inside a string cannot begin a new definition.
    fn rows_from(&self, first: usize) -> impl Iterator<Item = (usize, Kind, bool)> {
        let mut strings = 0_usize;
        (first..self.tokens.len()).map(move |at| {
            let kind = self.tokens[at].kind;
            match kind {
                Kind::StrStart => strings += 1,
                Kind::StrEnd => strings = strings.saturating_sub(1),
                _ => {}
            }
            (at, kind, strings == 0 && self.begins_code_row(at))
        })
    }

    fn begins_definition(&self, at: usize) -> bool {
        match self.kind_at(at) {
            Kind::KwExpect | Kind::KwImport | Kind::KwExport => true,
            kind => {
                kind.is_name()
                    && matches!(
                        self.kind_at(at + 1),
                        Kind::Colon | Kind::Eq | Kind::CallParen
                    )
            }
        }
    }

    /// Returns the `->` of `f(x) ->` if the rows below it end with a `)` at
    /// `close`, so that a `(` is missing after it.
    fn unopened(&self, close: usize, open: &[Open]) -> Option<Unpaired> {
        if !self.begins_code_row(close) {
            return None;
        }
        let outer = self.column(close);
        let head = (0..close)
            .rev()
            .find(|&at| self.begins_code_row(at) && self.column(at) <= outer)?;
        let body = (head + 1..close).find(|&at| self.begins_code_row(at))?;
        let last = self.tokens[body - 1];
        let needs_body = matches!(
            last.kind,
            Kind::Arrow | Kind::KwThen | Kind::KwElse | Kind::KwIs | Kind::Eq
        );
        (needs_body && self.column(head) == outer).then(|| {
            let message = token_errors::unopened_body(last.text(self.source));
            self.row_mistake(body - 1, open, Some(SyntaxError::new(last.span(), message)))
        })
    }

    fn begins_code_row(&self, at: usize) -> bool {
        self.kind_at(at) != Kind::Eof && self.begins_row(at)
    }
}

const fn pairs(open: Kind, close: Kind) -> bool {
    match open {
        Kind::LBracket => matches!(close, Kind::RBracket),
        Kind::LBrace => matches!(close, Kind::RBrace),
        _ => matches!(close, Kind::RParen),
    }
}

/// Whether a row that begins with a token of `kind`, such as `+`, continues the
/// row above it.
fn continues_value(kind: Kind) -> bool {
    use Kind::{Arrow, Comma, Dot, Eq, KwElse, KwIf, KwThen, Question};
    kind.is_closing()
        || operators::level(kind).is_some()
        || matches!(
            kind,
            Dot | Comma | Question | KwIf | KwThen | KwElse | Arrow | Eq
        )
}
