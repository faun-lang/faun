//! Finds the bracket that is missing or left over, by how the lines are
//! indented.
//!
//! Indentation decides nothing about a valid program. In one whose brackets
//! do not pair, it shows which line they stopped pairing on, where the parser
//! only fails at the next definition.

use super::ast::Span;
use super::error::SyntaxError;
use super::grammar::is_name;
use super::lex::{BYTE_ORDER_MARK, Kind, Token};
use super::unexpected::unclosed;
use faun_diagnostics::syntax::tokens as token_errors;
use std::ops::RangeInclusive;

/// Reports each unpaired bracket that `errors`, in the order they were found,
/// follow from. The next one is looked for from the next definition on.
pub(crate) fn blame(errors: &mut Vec<SyntaxError>, tokens: &[Token], source: &str) {
    let mut rest = tokens;
    while let Some(resumed) = blame_first(errors, rest, source) {
        let next = rest.partition_point(|token| index(token.start) < resumed);
        rest = &rest[next..];
    }
}

/// Reports the first unpaired bracket of `tokens`. The errors above it and
/// below the next definition, whose start this returns, are kept, and so is
/// one on its row, which says more of how that line goes on.
fn blame_first(errors: &mut Vec<SyntaxError>, tokens: &[Token], source: &str) -> Option<usize> {
    let brackets = Brackets { tokens, source };
    let Unpaired { at, error, around } = brackets.unpaired()?;
    let resumed = brackets.definition_after(at);
    let last = error
        .as_ref()
        .map_or_else(|| brackets.row_end(at), |(_, told)| *told.end());
    // An error at a bracket around this one only says that it is open too.
    let is_kept = |earlier: &SyntaxError| {
        let start = index(earlier.span.start);
        (start <= last || start >= resumed)
            && !around.iter().any(|open| open.span() == earlier.span)
    };
    let Some((error, told)) = error else {
        // The parser has a message for a bracket of the wrong kind.
        if errors.iter().any(is_kept) {
            errors.retain(is_kept);
        }
        return Some(resumed);
    };
    let found = errors.len();
    errors.retain(is_kept);
    let is_told = errors
        .iter()
        .any(|earlier| told.contains(&index(earlier.span.start)));
    if !is_told {
        // The parser fails once in the item with the bracket, at the latest
        // where the next definition goes on.
        let first = errors.partition_point(|earlier| index(earlier.span.start) <= last);
        if errors.len() == found && first < found {
            errors.remove(first);
        }
        let place = errors.partition_point(|earlier| earlier.span.start < error.span.start);
        errors.insert(place, error);
    }
    Some(resumed)
}

struct Unpaired {
    /// The bracket's token.
    at: usize,
    /// `None` where it closes one of another kind. Otherwise its error, and
    /// where in the source an error says what is wrong with it.
    error: Option<(SyntaxError, RangeInclusive<usize>)>,
    /// The brackets open around it.
    around: Vec<Token>,
}

impl Unpaired {
    /// The bracket at `at` closes one of another kind.
    const fn mismatched(at: usize) -> Self {
        Self {
            at,
            error: None,
            around: Vec::new(),
        }
    }
}

struct Brackets<'a> {
    tokens: &'a [Token],
    source: &'a str,
}

#[derive(Clone, Copy)]
struct Open {
    at: usize,
    /// How far the row it is on is indented.
    indentation: usize,
    ends_row: bool,
}

/// A bracket that ends one whose row it is not on.
#[derive(Clone, Copy)]
struct Closed {
    at: usize,
    opened: Open,
    /// How many brackets are open around it.
    outside: usize,
}

impl Brackets<'_> {
    fn unpaired(&self) -> Option<Unpaired> {
        let mut open: Vec<Open> = Vec::new();
        let mut left_over = None;
        // The last bracket on the row that ends several rows.
        let mut closed: Option<Closed> = None;
        let mut indentation = 0;
        let mut strings = 0_usize;
        for (at, token) in self.tokens.iter().enumerate() {
            let kind = token.kind;
            match kind {
                // What a string contains was not meant as code where a quote
                // is missing, and its rows are not indented as code is.
                Kind::Error | Kind::Nested => return None,
                Kind::StrStart => strings += 1,
                Kind::StrEnd => strings = strings.saturating_sub(1),
                _ => {}
            }
            if strings == 0 && kind != Kind::Eof && token.begins_line(self.source) {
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
                if left_over.is_none() && !pairs(self.tokens[opened.at].kind, kind) {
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

    /// The error of `closed`, where the row that begins at `at` shows that it
    /// ends too much.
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

    /// The innermost open bracket.
    fn unclosed(&self, open: &mut Vec<Open>) -> Option<Unpaired> {
        let Open { at, .. } = open.pop()?;
        Some(Unpaired {
            at,
            error: Some((
                unclosed(self.tokens[at], self.source),
                self.row(at)..=self.row_end(at),
            )),
            around: self.brackets(open),
        })
    }

    fn brackets(&self, open: &[Open]) -> Vec<Token> {
        open.iter().map(|open| self.tokens[open.at]).collect()
    }

    /// Where in the source the row of the token at `at` begins.
    fn row(&self, at: usize) -> usize {
        self.source[..index(self.tokens[at].start)]
            .rfind('\n')
            .map_or(0, |newline| newline + 1)
    }

    /// Where in the source the row of the token at `at` ends.
    fn row_end(&self, at: usize) -> usize {
        let start = index(self.tokens[at].start);
        self.source[start..]
            .find('\n')
            .map_or(self.source.len(), |length| start + length)
    }

    /// Whether the row that begins at `at` is indented as one outside a
    /// bracket that is still open.
    fn is_outside(&self, at: usize, indentation: usize, open: &[Open]) -> bool {
        let Some((innermost, outer)) = open.split_last() else {
            return false;
        };
        let kind = self.tokens[at].kind;
        if kind.is_closing() {
            innermost.indentation > indentation
                && outer.iter().any(|outer| {
                    outer.indentation == indentation && pairs(self.tokens[outer.at].kind, kind)
                })
        } else {
            indentation == 0 && self.begins_definition(at)
        }
    }

    /// Where in the source the next definition of the file after the token at
    /// `at` begins.
    fn definition_after(&self, at: usize) -> usize {
        let mut strings = 0_usize;
        let next = (at + 1..self.tokens.len()).find(|&at| {
            let kind = self.tokens[at].kind;
            match kind {
                Kind::StrStart => strings += 1,
                Kind::StrEnd => strings = strings.saturating_sub(1),
                _ => {}
            }
            strings == 0
                && self.begins_row(at)
                && self.column(at) == 0
                && self.begins_definition(at)
        });
        next.map_or(self.source.len() + 1, |next| index(self.tokens[next].start))
    }

    fn begins_definition(&self, at: usize) -> bool {
        match self.tokens[at].kind {
            Kind::KwExpect | Kind::KwImport | Kind::KwExport => true,
            kind if is_name(kind) => self
                .tokens
                .get(at + 1)
                .is_some_and(|next| matches!(next.kind, Kind::Colon | Kind::Eq | Kind::CallParen)),
            _ => false,
        }
    }

    /// Whether the row that begins at `next` is still indented as one of those
    /// that `closed` ends, where no bracket opened after it goes on.
    fn closes_early(&self, closed: Closed, next: usize, indentation: usize, open: usize) -> bool {
        let Closed {
            at,
            opened,
            outside,
        } = closed;
        open <= outside
            && indentation > opened.indentation
            && !continues_value(self.tokens[next].kind)
            // On a row of its own, it is where it was meant to be.
            && (!self.begins_row(at) || self.column(at) > opened.indentation)
    }

    fn left_over(&self, closed: Closed, open: &[Open]) -> Unpaired {
        let token = self.tokens[closed.at];
        let error = SyntaxError::new(
            token.span(),
            token_errors::closes_early(token.text(self.source)),
        );
        Unpaired {
            at: closed.at,
            // What its row goes on with only follows from it.
            error: Some((
                error,
                index(self.tokens[closed.opened.at].end)..=index(token.start),
            )),
            around: self.brackets(open),
        }
    }

    /// What the rows closed at `close` follow, where that ends its row and
    /// opens no bracket.
    fn unopened(&self, close: usize, open: &[Open]) -> Option<Unpaired> {
        if !self.begins_row(close) {
            return None;
        }
        let outer = self.column(close);
        let head = (0..close)
            .rev()
            .find(|&at| self.begins_row(at) && self.column(at) <= outer)?;
        let body = (head + 1..close).find(|&at| self.begins_row(at))?;
        let last = self.tokens[body - 1];
        let needs_body = matches!(
            last.kind,
            Kind::Arrow | Kind::KwThen | Kind::KwElse | Kind::KwIs | Kind::Eq
        );
        (needs_body && self.column(head) == outer).then(|| {
            let message = token_errors::unopened_body(last.text(self.source));
            Unpaired {
                at: body - 1,
                error: Some((
                    SyntaxError::new(last.span(), message),
                    self.row(body - 1)..=self.row_end(body - 1),
                )),
                around: self.brackets(open),
            }
        })
    }

    fn begins_row(&self, at: usize) -> bool {
        self.tokens
            .get(at)
            .is_some_and(|token| token.kind != Kind::Eof && token.begins_line(self.source))
    }

    fn column(&self, at: usize) -> usize {
        let Span { start, .. } = self.tokens[at].span();
        let before = &self.source[..index(start)];
        let row = before.rfind('\n').map_or(0, |newline| newline + 1);
        before[row..].trim_start_matches(BYTE_ORDER_MARK).len()
    }
}

const fn pairs(open: Kind, close: Kind) -> bool {
    match open {
        Kind::LBracket => matches!(close, Kind::RBracket),
        Kind::LBrace => matches!(close, Kind::RBrace),
        _ => matches!(close, Kind::RParen),
    }
}

/// Whether a row that begins with a token of `kind` goes on with the value
/// above it.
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

fn index(offset: u32) -> usize {
    usize::try_from(offset).expect("spans fit in usize")
}
