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
//! The parser takes the `)` as the partner of the second `(`, and first fails at
//! the `->` of `h`. But the `)` is indented like the line of the first `(`, so
//! the second isn't closed. A correct program can be indented in any way.

use super::code::{Code, index};
use super::error::SyntaxError;
use super::lex::{Kind, Token};
use super::mistakes::unclosed;
use faun_diagnostics::syntax::tokens as token_errors;
use std::ops::RangeInclusive;

/// Replaces the `errors` that unpaired brackets lead to with an error at each of
/// these brackets. The errors are in the order of the file.
pub(crate) fn correct(errors: &mut Vec<SyntaxError>, tokens: &[Token], source: &str) {
    let mut rest = tokens;
    while let Some(resumed) = correct_first(errors, rest, source) {
        let next = rest.partition_point(|token| index(token.start) < resumed);
        rest = &rest[next..];
    }
}

/// Does this for the first unpaired bracket of `tokens`. Returns where the next
/// definition begins, from which the brackets are counted anew.
fn correct_first(errors: &mut Vec<SyntaxError>, tokens: &[Token], source: &str) -> Option<usize> {
    let brackets = Brackets::new(tokens, source);
    let Unpaired {
        at,
        mistake,
        around,
    } = brackets.unpaired()?;
    let resumed = brackets.definition_after(at);
    let last = mistake
        .as_ref()
        .map_or_else(|| brackets.row_end(at), |mistake| *mistake.explained.end());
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

struct Brackets<'a> {
    code: Code<'a>,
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

impl<'a> Brackets<'a> {
    const fn new(tokens: &'a [Token], source: &'a str) -> Self {
        Self {
            code: Code {
                tokens,
                source,
                line: 0,
            },
        }
    }

    /// Finds the first bracket whose partner is missing.
    fn unpaired(&self) -> Option<Unpaired> {
        let mut open: Vec<Open> = Vec::new();
        let mut left_over = None;
        // The last bracket on this row that closes one at the end of a row.
        let mut closed: Option<Closed> = None;
        let mut indentation = 0;
        let mut strings = 0_usize;
        for (at, token) in self.code.tokens.iter().enumerate() {
            let kind = token.kind;
            match kind {
                // A quote is probably missing. Text was then read as code, and
                // its brackets and indentation say nothing.
                Kind::Error | Kind::Nested => return None,
                Kind::StrStart => strings += 1,
                Kind::StrEnd => strings = strings.saturating_sub(1),
                _ => {}
            }
            if strings == 0 && self.begins_row(at) {
                indentation = self.code.column(at);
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
                if left_over.is_none() && !pairs(self.code.tokens[opened.at].kind, kind) {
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
            ends_row: self.begins_row(at + 1),
        }
    }

    /// Returns the mistake at `closed` if the row that begins at `at` is indented
    /// as if it were still in the bracket.
    fn closed_early(
        &self,
        closed: Closed,
        at: usize,
        indentation: usize,
        open: &[Open],
    ) -> Option<Unpaired> {
        if !self.closes_early(closed, at, indentation, open.len()) {
            return None;
        }
        let around = &open[..open.len().min(closed.outside)];
        let unopened = self.unopened(closed.at, around);
        Some(unopened.unwrap_or_else(|| self.left_over(closed, around)))
    }

    /// Returns the innermost bracket of `open`, which is never closed.
    fn unclosed(&self, open: &mut Vec<Open>) -> Option<Unpaired> {
        let Open { at, .. } = open.pop()?;
        Some(Unpaired {
            at,
            mistake: Some(Mistake {
                error: unclosed(self.code.tokens[at], self.code.source),
                explained: self.row_begin(at)..=self.row_end(at),
            }),
            around: self.brackets(open),
        })
    }

    fn brackets(&self, open: &[Open]) -> Vec<Token> {
        open.iter().map(|open| self.code.tokens[open.at]).collect()
    }

    /// Returns where the row of the token at `at` begins in the source.
    fn row_begin(&self, at: usize) -> usize {
        self.code.source[..index(self.code.tokens[at].start)]
            .rfind('\n')
            .map_or(0, |newline| newline + 1)
    }

    /// Returns where the row of the token at `at` ends in the source.
    fn row_end(&self, at: usize) -> usize {
        let start = index(self.code.tokens[at].start);
        self.code.source[start..]
            .find('\n')
            .map_or(self.code.source.len(), |length| start + length)
    }

    /// Whether the row that begins at `at` is indented as if a bracket that is
    /// still open had been closed: a `)` below the line of an outer `(`, or a
    /// definition that isn't indented.
    fn is_outside(&self, at: usize, indentation: usize, open: &[Open]) -> bool {
        let Some((innermost, outer)) = open.split_last() else {
            return false;
        };
        let kind = self.code.tokens[at].kind;
        if kind.is_closing() {
            innermost.indentation > indentation
                && outer.iter().any(|outer| {
                    outer.indentation == indentation && pairs(self.code.tokens[outer.at].kind, kind)
                })
        } else {
            indentation == 0 && self.begins_definition(at)
        }
    }

    /// Returns where the next definition after the token at `at` begins in the
    /// source.
    fn definition_after(&self, at: usize) -> usize {
        let mut strings = 0_usize;
        let next = (at + 1..self.code.tokens.len()).find(|&at| {
            let kind = self.code.tokens[at].kind;
            match kind {
                Kind::StrStart => strings += 1,
                Kind::StrEnd => strings = strings.saturating_sub(1),
                _ => {}
            }
            strings == 0
                && self.begins_row(at)
                && self.code.column(at) == 0
                && self.begins_definition(at)
        });
        next.map_or(self.code.source.len() + 1, |next| {
            index(self.code.tokens[next].start)
        })
    }

    fn begins_definition(&self, at: usize) -> bool {
        match self.code.tokens[at].kind {
            Kind::KwExpect | Kind::KwImport | Kind::KwExport => true,
            kind if kind.is_name() => {
                self.code.tokens.get(at + 1).is_some_and(|next| {
                    matches!(next.kind, Kind::Colon | Kind::Eq | Kind::CallParen)
                })
            }
            _ => false,
        }
    }

    /// Whether the row that begins at `next` is indented like the rows that
    /// `closed` ends, as in `f(x) -> (`, `  y = 1)`, `  y + 1`.
    fn closes_early(&self, closed: Closed, next: usize, indentation: usize, open: usize) -> bool {
        let Closed {
            at,
            opened,
            outside,
        } = closed;
        open <= outside
            && indentation > opened.indentation
            && !continues_value(self.code.tokens[next].kind)
            // A `)` on its own row, indented like that of the `(`, is right.
            && (!self.begins_row(at) || self.code.column(at) > opened.indentation)
    }

    fn left_over(&self, closed: Closed, open: &[Open]) -> Unpaired {
        let token = self.code.tokens[closed.at];
        let error = SyntaxError::new(
            token.span(),
            token_errors::closes_early(token.text(self.code.source)),
        );
        Unpaired {
            at: closed.at,
            // An error after it on its row is caused by it.
            mistake: Some(Mistake {
                error,
                explained: index(self.code.tokens[closed.opened.at].end)..=index(token.start),
            }),
            around: self.brackets(open),
        }
    }

    /// Returns the `->` of `f(x) ->` if the rows below it end with a `)` at
    /// `close`, so that a `(` is missing after it.
    fn unopened(&self, close: usize, open: &[Open]) -> Option<Unpaired> {
        if !self.begins_row(close) {
            return None;
        }
        let outer = self.code.column(close);
        let head = (0..close)
            .rev()
            .find(|&at| self.begins_row(at) && self.code.column(at) <= outer)?;
        let body = (head + 1..close).find(|&at| self.begins_row(at))?;
        let last = self.code.tokens[body - 1];
        let needs_body = matches!(
            last.kind,
            Kind::Arrow | Kind::KwThen | Kind::KwElse | Kind::KwIs | Kind::Eq
        );
        (needs_body && self.code.column(head) == outer).then(|| {
            let message = token_errors::unopened_body(last.text(self.code.source));
            Unpaired {
                at: body - 1,
                mistake: Some(Mistake {
                    error: SyntaxError::new(last.span(), message),
                    explained: self.row_begin(body - 1)..=self.row_end(body - 1),
                }),
                around: self.brackets(open),
            }
        })
    }

    fn begins_row(&self, at: usize) -> bool {
        self.code.kind_at(at) != Kind::Eof && self.code.begins_row(at)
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
const fn continues_value(kind: Kind) -> bool {
    kind.is_closing()
        || matches!(
            kind,
            Kind::Dot
                | Kind::Comma
                | Kind::Question
                | Kind::Plus
                | Kind::Minus
                | Kind::Star
                | Kind::Slash
                | Kind::Percent
                | Kind::Amp
                | Kind::Bar
                | Kind::Caret
                | Kind::EqEq
                | Kind::Ne
                | Kind::Lt
                | Kind::Le
                | Kind::Gt
                | Kind::Ge
                | Kind::Shl
                | Kind::Shr
                | Kind::KwIs
                | Kind::KwIf
                | Kind::KwThen
                | Kind::KwElse
                | Kind::Arrow
                | Kind::Eq
        )
}
