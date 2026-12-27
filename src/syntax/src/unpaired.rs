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
    let mut rest = tokens;
    while let Some(resumed) = correct_first(errors, rest, source) {
        let next = rest.partition_point(|token| index(token.start) < resumed);
        rest = &rest[next..];
    }
}

/// Corrects the errors of the first unpaired bracket in `tokens`. Returns where
/// the next definition begins, and [`correct`] continues there.
fn correct_first(errors: &mut Vec<SyntaxError>, tokens: &[Token], source: &str) -> Option<usize> {
    let code = Code {
        tokens,
        source,
        line: 0,
    };
    let Unpaired {
        at,
        mistake,
        around,
    } = code.unpaired()?;
    let resumed = code.definition_after(at);
    let last = mistake.as_ref().map_or_else(
        || code.row_end_offset(at),
        |mistake| *mistake.explained.end(),
    );
    // The errors before the bracket and after its definition have other causes.
    // One at a bracket around it only says that this one isn't closed either.
    let is_kept = |earlier: &SyntaxError| {
        let start = index(earlier.span.start);
        (start <= last || start >= resumed)
            && !around.iter().any(|open| open.span() == earlier.span)
    };
    let Some(Mistake { error, explained }) = mistake else {
        if errors.iter().any(is_kept) {
            errors.retain(is_kept);
        }
        return Some(resumed);
    };
    let found = errors.len();
    errors.retain(is_kept);
    let is_explained = errors
        .iter()
        .any(|earlier| explained.contains(&index(earlier.span.start)));
    if !is_explained {
        // The parser found one error because of the bracket. If it wasn't among
        // those removed, it is the next one, in the definition below.
        let next = errors.partition_point(|earlier| index(earlier.span.start) <= last);
        if errors.len() == found && next < found {
            errors.remove(next);
        }
        let place = errors.partition_point(|earlier| earlier.span.start < error.span.start);
        errors.insert(place, error);
    }
    Some(resumed)
}

struct Unpaired {
    /// The index of the bracket's token.
    at: usize,
    /// `None` for the `]` of `(a, b]`, which the parser has an error for.
    mistake: Option<Mistake>,
    /// The brackets that are open around it.
    around: Vec<Token>,
}

impl Unpaired {
    const fn mismatched(at: usize) -> Self {
        Self {
            at,
            mistake: None,
            around: Vec::new(),
        }
    }
}

struct Mistake {
    error: SyntaxError,
    /// The part of the source where an error of the parser is about the same
    /// mistake and says more, such as what is missing in `g(x y`.
    explained: RangeInclusive<usize>,
}

#[derive(Clone, Copy)]
struct Open {
    at: usize,
    /// The indentation of its row.
    indentation: usize,
    ends_row: bool,
}

/// A closing bracket whose partner was the last token on its row.
#[derive(Clone, Copy)]
struct Closed {
    at: usize,
    opened: Open,
    /// How many brackets are open around it.
    outside: usize,
}

impl Code<'_> {
    /// Finds the first bracket whose partner is missing.
    fn unpaired(&self) -> Option<Unpaired> {
        let mut open: Vec<Open> = Vec::new();
        let mut left_over = None;
        // The last bracket on this row that closes one at the end of a row.
        let mut closed: Option<Closed> = None;
        let mut indentation = 0;
        for (at, kind, begins_row) in self.rows_from(0) {
            // A missing quote can make the lexer read text as code.
            if matches!(kind, Kind::Error | Kind::Nested) {
                return None;
            }
            if begins_row {
                indentation = self.column(at);
                left_over =
                    left_over.or_else(|| self.closed_early(closed.take()?, at, indentation, &open));
                if self.is_outside(at, indentation, &open) {
                    return self.unclosed(&mut open);
                }
            }
            if kind.is_opening() {
                open.push(self.opening(at, indentation));
            } else if kind.is_closing() {
                let Some(opened) = open.pop() else {
                    return left_over.or_else(|| self.unopened(at, &open));
                };
                if left_over.is_none() && !pairs(self.kind_at(opened.at), kind) {
                    return Some(Unpaired::mismatched(at));
                }
                if opened.ends_row {
                    closed = Some(Closed {
                        at,
                        opened,
                        outside: open.len(),
                    });
                }
            }
        }
        self.unclosed(&mut open)
    }

    fn opening(&self, at: usize, indentation: usize) -> Open {
        Open {
            at,
            indentation,
            ends_row: self.begins_code_row(at + 1),
        }
    }

    /// Returns the mistake at `closed` if the row that begins at `at` is
    /// indented as if it were still in the bracket.
    fn closed_early(
        &self,
        closed: Closed,
        at: usize,
        indentation: usize,
        open: &[Open],
    ) -> Option<Unpaired> {
        let Closed {
            at: close,
            opened,
            outside,
        } = closed;
        // A closing bracket on its own row may line up with its opening.
        if open.len() > outside
            || indentation <= opened.indentation
            || continues_value(self.kind_at(at))
            || self.begins_code_row(close) && self.column(close) <= opened.indentation
        {
            return None;
        }
        if let Some(missing) = self.unopened(close, open) {
            return Some(missing);
        }
        let token = self.tokens[close];
        let message = token_errors::closes_early(token.text(self.source));
        Some(Unpaired {
            at: close,
            mistake: Some(Mistake {
                error: SyntaxError::new(token.span(), message),
                explained: index(self.tokens[opened.at].end)..=index(token.start),
            }),
            around: self.brackets(open),
        })
    }

    /// Returns the innermost bracket of `open`, which is never closed.
    fn unclosed(&self, open: &mut Vec<Open>) -> Option<Unpaired> {
        let at = open.pop()?.at;
        Some(self.row_mistake(at, open, unclosed(self.tokens[at], self.source)))
    }

    fn brackets(&self, open: &[Open]) -> Vec<Token> {
        open.iter().map(|open| self.tokens[open.at]).collect()
    }

    fn row_mistake(&self, at: usize, open: &[Open], error: SyntaxError) -> Unpaired {
        let start = self.source[..index(self.tokens[at].start)]
            .rfind('\n')
            .map_or(0, |newline| newline + 1);
        let explained = start..=self.row_end_offset(at);
        Unpaired {
            at,
            mistake: Some(Mistake { error, explained }),
            around: self.brackets(open),
        }
    }

    fn row_end_offset(&self, at: usize) -> usize {
        let start = index(self.tokens[at].start);
        self.source[start..]
            .find('\n')
            .map_or(self.source.len(), |length| start + length)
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
            innermost.indentation > indentation
                && outer.iter().any(|outer| {
                    outer.indentation == indentation && pairs(self.kind_at(outer.at), kind)
                })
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
            kind if kind.is_name() => {
                matches!(
                    self.kind_at(at + 1),
                    Kind::Colon | Kind::Eq | Kind::CallParen
                )
            }
            _ => false,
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
            self.row_mistake(body - 1, open, SyntaxError::new(last.span(), message))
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
    kind.is_closing()
        || operators::level(kind).is_some()
        || matches!(
            kind,
            Kind::Dot
                | Kind::Comma
                | Kind::Question
                | Kind::KwIf
                | Kind::KwThen
                | Kind::KwElse
                | Kind::Arrow
                | Kind::Eq
        )
}
