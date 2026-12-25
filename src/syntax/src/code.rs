//! Finds expressions, brackets and rows in a file's tokens.
//!
//! The tree doesn't contain code that failed to parse. An error for `a && b`
//! suggests `a & b`, and finds the `a` and the `b` with this module instead.
//! It looks at brackets, and at tokens that can't be in an expression, such as
//! `then`.
//!
//! In names here, a *line* is an item of the file with all its rows, such as a
//! function, or a line of a block. A *row* is what is between two newlines.

use crate::ast::Span;
use crate::lex::{BYTE_ORDER_MARK, Kind, Token};
use std::ops::Range;

/// The most characters of a program that an error shows.
const LONGEST_SHOWN: usize = 60;

/// The tokens of a file. Methods take a token's index, called `at`.
#[derive(Clone, Copy)]
pub(crate) struct Code<'a> {
    pub(crate) tokens: &'a [Token],
    pub(crate) source: &'a str,
    /// The index of the first token of the line that contains the error.
    pub(crate) line: usize,
}

/// Some of the tokens in a row, such as an operand.
#[derive(Clone, Copy)]
pub(crate) struct Part<'a> {
    code: Code<'a>,
    pub(crate) first: usize,
    /// The index after the last token.
    pub(crate) end: usize,
}

impl<'a> Code<'a> {
    pub(crate) fn kind_at(&self, at: usize) -> Kind {
        self.tokens.get(at).map_or(Kind::Eof, |token| token.kind)
    }

    pub(crate) fn text_at(&self, at: usize) -> &'a str {
        self.tokens
            .get(at)
            .map_or("", |token| token.text(self.source))
    }

    pub(crate) const fn part(&self, tokens: Range<usize>) -> Part<'a> {
        Part {
            code: *self,
            first: tokens.start,
            end: tokens.end,
        }
    }

    pub(crate) fn begins_row(&self, at: usize) -> bool {
        self.tokens
            .get(at)
            .is_some_and(|token| token.begins_line(self.source))
    }

    /// Returns the tokens from `first` to the end of its row.
    pub(crate) fn row_from(&self, first: usize) -> Part<'a> {
        let end = (first + 1..self.tokens.len())
            .find(|&at| self.kind_at(at) == Kind::Eof || self.begins_row(at))
            .unwrap_or(self.tokens.len() - 1);
        self.part(first..end)
    }

    /// Returns the number of bytes before the token on its row.
    pub(crate) fn column(&self, at: usize) -> usize {
        self.source[..index(self.tokens[at].start)]
            .trim_start_matches(BYTE_ORDER_MARK)
            .bytes()
            .rev()
            .take_while(|&byte| byte != b'\n')
            .count()
    }

    pub(crate) fn touches_next(&self, at: usize) -> bool {
        self.tokens
            .get(at)
            .zip(self.tokens.get(at + 1))
            .is_some_and(|(token, next)| token.end == next.start)
    }

    /// Returns the bracket or quote that closes the one at `open`.
    pub(crate) fn closing_of(&self, open: usize) -> Option<usize> {
        self.partner_of(open..self.tokens.len(), opens, closes)
    }

    /// Returns the bracket or quote that the one at `close` closes.
    pub(crate) fn opening_of(&self, close: usize) -> Option<usize> {
        self.partner_of((self.line..=close).rev(), closes, opens)
    }

    /// Returns the bracket that matches the first one in `tokens`. They are in
    /// reverse order when looking for an opening bracket.
    fn partner_of(
        &self,
        tokens: impl IntoIterator<Item = usize>,
        begins: fn(Kind) -> bool,
        ends: fn(Kind) -> bool,
    ) -> Option<usize> {
        let mut depth = 0_usize;
        tokens.into_iter().find(|&at| {
            depth += usize::from(begins(self.kind_at(at)));
            if ends(self.kind_at(at)) {
                depth = depth.saturating_sub(1);
                return depth == 0;
            }
            false
        })
    }

    /// Returns `(a, b)`, where `open` is the index of its `(`, or a string,
    /// where `open` is its first quote.
    pub(crate) fn group(&self, open: usize) -> Option<Part<'a>> {
        Some(self.part(open..self.closing_of(open)? + 1))
    }

    /// Returns `a, b`, where `open` is the index of the `(` of `(a, b)`.
    pub(crate) fn inside(&self, open: usize) -> Option<Part<'a>> {
        Some(self.part(open + 1..self.closing_of(open)?))
    }

    /// Returns `a` and `b`, where `open` is the index of the `(` of `(a, b,)`.
    pub(crate) fn members(&self, open: usize) -> Option<Vec<Part<'a>>> {
        self.inside(open).map(Part::members)
    }

    /// Returns `g(x) + 1`, where `first` is the index of the `g` of
    /// `y = g(x) + 1`. It stops at the end of the row, but brackets in it can
    /// contain more rows.
    pub(crate) fn expression_from(&self, first: usize) -> Option<Part<'a>> {
        let mut end = first;
        while self.continues_expression(end, first) {
            end = 1 + if opens(self.kind_at(end)) {
                self.closing_of(end)?
            } else {
                end
            };
        }
        (end > first).then(|| self.part(first..end))
    }

    /// Returns `x + 1`, where `first` is the index of its `x`, in `f(x + 1, y)`.
    /// Returns `None` if the expression continues in a way that Faun's don't, as
    /// for the `b` of `b if a else c`.
    pub(crate) fn whole_expression(&self, first: usize) -> Option<Part<'a>> {
        let value = self.expression_from(first)?;
        let next = self.kind_at(value.end);
        let is_whole = matches!(next, Kind::Eof | Kind::Comma)
            || next.is_closing()
            || self.text_at(value.end) == ";"
            || self.begins_row(value.end);
        (is_whole && self.kind_at(value.end - 1).ends_operand()).then_some(value)
    }

    /// Returns `x > 1`, where `first` is the index of its `x`, in
    /// `x > 1 & y > 2`.
    pub(crate) fn test_from(&self, first: usize) -> Option<Part<'a>> {
        let mut test = self.expression_from(first)?;
        let end = test.outside_brackets().find(|&at| self.joins_tests(at));
        test.end = end.unwrap_or(test.end);
        (!test.is_empty()).then_some(test)
    }

    /// Returns `y > 2`, where `end` is the index of the `then` of
    /// `if x > 1 & y > 2 then z`.
    pub(crate) fn test_before(&self, end: usize) -> Option<Part<'a>> {
        let mut test = self.expression_before(end)?;
        let joint = test
            .outside_brackets()
            .filter(|&at| self.joins_tests(at))
            .last();
        test.first = joint.map_or(test.first, |at| at + 1);
        (!test.is_empty()).then_some(test)
    }

    fn joins_tests(&self, at: usize) -> bool {
        matches!(self.kind_at(at), Kind::Amp | Kind::Bar)
            || matches!(self.text_at(at), "and" | "or")
    }

    fn continues_expression(&self, at: usize, first: usize) -> bool {
        let is_new_row = at > first && self.begins_row(at);
        let begins_body =
            self.kind_at(at) == Kind::LBrace && at > first && self.kind_at(at - 1).ends_operand();
        !is_new_row && !begins_body && !self.ends_expression(at) && !self.is_lambda_bar(at)
    }

    /// Returns `x + 1`, where `end` is the index of the `then` of
    /// `if x + 1 then y`.
    pub(crate) fn expression_before(&self, end: usize) -> Option<Part<'a>> {
        let mut first = end;
        while first > self.line && (first == end || !self.begins_row(first)) {
            let last = first - 1;
            let kind = self.kind_at(last);
            if closes(kind) {
                first = self.opening_of(last)?;
            } else if kind.is_opening() || self.ends_expression(last) || self.is_lambda_bar(last) {
                break;
            } else {
                first = last;
            }
        }
        (first < end).then(|| self.part(first..end))
    }

    /// Whether an expression stops at the token, as at a `then` or a comma.
    fn ends_expression(&self, at: usize) -> bool {
        // The last `=` of `===` and `!==` is part of an operator of another
        // language, so the expression continues.
        let is_in_operator = self.kind_at(at) == Kind::Eq
            && at > 0
            && self.touches_next(at - 1)
            && matches!(self.kind_at(at - 1), Kind::EqEq | Kind::Ne | Kind::Slash);
        (ends_expression(self.kind_at(at)) || self.text_at(at) == ";") && !is_in_operator
    }

    /// Returns `-xs.first()?`, where `first` is the index of the `-` of
    /// `-xs.first()? + 1`.
    pub(crate) fn operand_from(&self, first: usize) -> Option<Part<'a>> {
        let mut at = first;
        while matches!(self.kind_at(at), Kind::Minus | Kind::Bang) {
            at += 1;
        }
        let mut last = match self.kind_at(at) {
            kind if opens(kind) => self.closing_of(at)?,
            kind if kind.ends_operand() => at,
            _ => return None,
        };
        loop {
            last = match self.kind_at(last + 1) {
                Kind::CallParen => self.closing_of(last + 1)?,
                Kind::Question => last + 1,
                Kind::Dot if self.kind_at(last + 2).ends_operand() => last + 2,
                _ => return Some(self.part(first..last + 1)),
            };
        }
    }

    /// Returns `xs.first()?`, where `end` is the index of the `+` of
    /// `-xs.first()? + 1`. It doesn't include a `-` or a `!`.
    pub(crate) fn operand_before(&self, end: usize) -> Option<Part<'a>> {
        let mut at = end.checked_sub(1)?;
        loop {
            let first = match self.kind_at(at) {
                Kind::Question => at,
                kind if closes(kind) => self.opening_of(at)?,
                kind if kind.ends_operand() => at,
                _ => return None,
            };
            let before = first.checked_sub(1).filter(|&at| at >= self.line);
            at = match (self.kind_at(first), before) {
                (Kind::CallParen | Kind::Question, Some(before)) => before,
                (_, Some(dot)) if self.kind_at(dot) == Kind::Dot && dot > self.line => dot - 1,
                _ => return Some(self.part(first..end)),
            };
        }
    }

    /// Returns `return x + 1`, where `at` is the index of the `->` or the
    /// `then` before it.
    pub(crate) fn return_after(&self, at: usize) -> Option<&'a str> {
        if self.kind_at(at + 1) != Kind::KwReturn {
            return None;
        }
        let value = self.expression_from(at + 2)?;
        self.part(at + 1..value.end).shown()
    }

    /// Returns `x + 1`, where `at` is the index of the `=` of `y = x + 1`.
    /// Returns `None` if other code follows, as in `y = x + 1, 2`.
    pub(crate) fn value_after(&self, at: usize) -> Option<String> {
        let value = self.whole_expression(at + 1)?;
        (self.kind_at(value.end) != Kind::Comma)
            .then(|| value.translated())
            .flatten()
    }

    /// Returns `a & b & c`, where `operator` is the index of either `&&` of
    /// `x = a && b && c`.
    pub(crate) fn expression_around(&self, operator: usize) -> Option<String> {
        let left = self.expression_before(operator)?;
        let right = self.expression_from(operator)?;
        self.kind_at(right.end - 1)
            .ends_operand()
            .then(|| self.part(left.first..right.end).translated())
            .flatten()
    }

    /// Returns the code from `first` to the end of its row, without a `;`.
    pub(crate) fn rest_of_row(&self, first: usize) -> Option<&'a str> {
        let mut rest = self.row_from(first);
        rest.end -= usize::from(self.text_at(rest.end - 1) == ";");
        (!rest.contains(Kind::Error))
            .then(|| rest.shown())
            .flatten()
    }

    /// Whether the token at `at` is a bar around a lambda's parameters.
    pub(crate) fn is_lambda_bar(&self, at: usize) -> bool {
        self.kind_at(at) == Kind::Bar
            && (self.begins_lambda(at)
                || (self.line..at)
                    .rev()
                    .take_while(|&before| !self.begins_row(before + 1))
                    .find(|&before| self.kind_at(before) == Kind::Bar)
                    .is_some_and(|open| self.begins_lambda(open)))
    }

    /// Whether the bar at `bar` is the first of `|x| x + 1`.
    pub(crate) fn begins_lambda(&self, bar: usize) -> bool {
        self.kind_at(bar) == Kind::Bar && self.begins_argument(bar)
    }

    /// Whether the token at `at` follows the `(` of a call or a comma.
    pub(crate) fn begins_argument(&self, at: usize) -> bool {
        at.checked_sub(1)
            .is_some_and(|before| matches!(self.kind_at(before), Kind::CallParen | Kind::Comma))
    }

    /// Whether the token at `at` begins an item, or a line of a block.
    pub(crate) fn begins_line(&self, at: usize) -> bool {
        at == self.line
            || at > self.line && (self.kind_at(at - 1) == Kind::LParen || self.begins_row(at))
    }

    /// Whether the file defines `name`, or imports a module of that name.
    pub(crate) fn defines(&self, name: &str) -> bool {
        (0..self.tokens.len()).any(|at| {
            self.text_at(at) == name
                && self.begins_row(at)
                && matches!(
                    self.kind_at(at + 1),
                    Kind::CallParen | Kind::Colon | Kind::Eq | Kind::KwIf
                )
        })
    }

    /// Whether the token at `at` is the `not` of `not a` or the `in` of
    /// `a in b`.
    fn is_word_test(&self, at: usize) -> bool {
        let follows_operand = at > 0 && self.kind_at(at - 1).ends_operand();
        self.kind_at(at + 1).begins_expression()
            && self.kind_at(at + 1) != Kind::CallParen
            && match self.text_at(at) {
                "not" => !follows_operand,
                "in" => follows_operand,
                _ => false,
            }
    }

    /// Returns the Faun operator for the one that begins at `at`, and how many
    /// tokens that one has: `&` and 2 for `&&`, `&` and 1 for `and`.
    fn operator_at(&self, at: usize) -> Option<(&'static str, usize)> {
        let follows_operand = at > 0 && self.kind_at(at - 1).ends_operand();
        let word = match self.text_at(at) {
            "and" => Some("&"),
            "or" => Some("|"),
            _ => None,
        };
        if let Some(operator) = word {
            let joins = follows_operand && self.kind_at(at + 1).begins_expression();
            return joins.then_some((operator, 1));
        }
        let operator = match self.part(at..at + 2).span()?.text(self.source) {
            "&&" => "&",
            "||" if follows_operand => "|",
            "===" => "==",
            "!==" | "<>" | "/=" => "!=",
            _ => return None,
        };
        Some((operator, 2))
    }
}

impl<'a> Part<'a> {
    pub(crate) const fn is_empty(self) -> bool {
        self.first >= self.end
    }

    pub(crate) fn contains(self, kind: Kind) -> bool {
        self.find(kind).is_some()
    }

    pub(crate) fn find(self, kind: Kind) -> Option<usize> {
        (self.first..self.end).find(|&at| self.code.kind_at(at) == kind)
    }

    pub(crate) fn span(self) -> Option<Span> {
        if self.is_empty() {
            return None;
        }
        let first = self.code.tokens.get(self.first)?;
        let last = self.code.tokens.get(self.end - 1)?;
        Some(first.span().through(last.span()))
    }

    pub(crate) fn shown(self) -> Option<&'a str> {
        short(self.span()?, self.code.source)
    }

    /// Returns the code with Faun's operators for those of other languages:
    /// `a & b` for `a && b`. Returns `None` for `not a` and `a in b`, which need
    /// more than another operator.
    pub(crate) fn translated(self) -> Option<String> {
        self.shown()?;
        if self.code.text_at(self.first) == "not"
            || (self.first..self.end).any(|at| self.code.is_word_test(at))
        {
            return None;
        }
        let Code { tokens, source, .. } = self.code;
        let mut written = String::new();
        let mut end = tokens[self.first].start;
        let mut at = self.first;
        while at < self.end {
            written.push_str(source.get(index(end)..index(tokens[at].start))?);
            let (text, length) = self
                .code
                .operator_at(at)
                .unwrap_or_else(|| (self.code.text_at(at), 1));
            written.push_str(text);
            at += length;
            end = tokens[at - 1].end;
        }
        Some(written)
    }

    /// Returns the translated code, if all of it is one expression.
    pub(crate) fn value(self) -> Option<String> {
        let value = self.code.expression_from(self.first)?;
        (value.end == self.end)
            .then(|| value.translated())
            .flatten()
    }

    /// Returns `a, b` if the part contains only names and the commas between
    /// them.
    pub(crate) fn names(self) -> Option<&'a str> {
        let are_names = (self.first..self.end).all(|at| {
            let kind = self.code.kind_at(at);
            kind.is_name() != (kind == Kind::Comma)
        });
        are_names.then(|| self.shown()).flatten()
    }

    /// Returns what is between the tokens of `kind`, ignoring those in
    /// brackets. `a, b(c, d),` is `a`, `b(c, d)` and an empty part.
    pub(crate) fn split(self, kind: Kind) -> Vec<Self> {
        let mut parts = Vec::new();
        let mut first = self.first;
        for at in self.outside_brackets() {
            if self.code.kind_at(at) == kind {
                parts.push(self.code.part(first..at));
                first = at + 1;
            }
        }
        parts.push(self.code.part(first..self.end));
        parts
    }

    /// Returns `a` and `b` for `a, b,`.
    pub(crate) fn members(self) -> Vec<Self> {
        let mut members = self.split(Kind::Comma);
        members.retain(|member| !member.is_empty());
        members
    }

    /// Returns the operators that join operands outside brackets. The `-` of
    /// `-1` and the bars of `|x|` aren't among them.
    pub(crate) fn operators(self) -> impl Iterator<Item = Kind> {
        self.outside_brackets().filter_map(move |at| {
            let kind = self.code.kind_at(at);
            let joins = at > self.first && self.code.kind_at(at - 1).ends_operand();
            let is_word = matches!(self.code.text_at(at), "and" | "or") && at + 1 < self.end;
            (joins && (is_operator(kind) || is_word)).then_some(kind)
        })
    }

    /// Returns the tokens outside brackets and strings: `a`, `+` and `f` for
    /// `a + f(b)`.
    pub(crate) fn outside_brackets(self) -> impl Iterator<Item = usize> {
        let mut depth = 0_usize;
        (self.first..self.end).filter(move |&at| {
            let kind = self.code.kind_at(at);
            if closes(kind) {
                depth = depth.saturating_sub(1);
            } else if opens(kind) {
                depth += 1;
            } else {
                return depth == 0;
            }
            false
        })
    }
}

pub(crate) fn short(span: Span, source: &str) -> Option<&str> {
    Some(span.text(source)).filter(|code| is_short(code))
}

pub(crate) fn is_short(code: &str) -> bool {
    !code.contains('\n') && code.chars().count() <= LONGEST_SHOWN
}

/// Returns the index of the first token on the row of the token at `at`.
pub(crate) fn row_start(tokens: &[Token], source: &str, at: usize) -> usize {
    (0..=at)
        .rev()
        .find(|&at| tokens[at].begins_line(source))
        .unwrap_or(0)
}

/// Returns `max_size` for `MAX_SIZE` and for `MaxSize`.
pub(crate) fn snake_case(name: &str) -> String {
    let mut written = String::with_capacity(name.len() + 2);
    let mut follows_lowercase = false;
    for character in name.chars() {
        if character.is_ascii_uppercase() && follows_lowercase {
            written.push('_');
        }
        follows_lowercase = character.is_ascii_lowercase();
        written.push(character.to_ascii_lowercase());
    }
    written
}

/// Converts a token's position to an index into the source.
pub(crate) fn index(offset: u32) -> usize {
    usize::try_from(offset).expect("spans fit in usize")
}

const fn opens(kind: Kind) -> bool {
    kind.is_opening() || matches!(kind, Kind::StrStart)
}

const fn closes(kind: Kind) -> bool {
    kind.is_closing() || matches!(kind, Kind::StrEnd)
}

const fn is_operator(kind: Kind) -> bool {
    matches!(
        kind,
        Kind::Plus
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
    )
}

/// Whether an expression stops at a token of `kind`. It stops at an `if` too,
/// so that the expression before the `if` of `b if a` is `b`.
const fn ends_expression(kind: Kind) -> bool {
    kind.is_closing()
        || matches!(
            kind,
            Kind::Eof
                | Kind::Comma
                | Kind::Colon
                | Kind::Eq
                | Kind::Arrow
                | Kind::FatArrow
                | Kind::InterpolationStart
                | Kind::InterpolationEnd
                | Kind::KwIf
                | Kind::KwThen
                | Kind::KwElse
                | Kind::KwReturn
                | Kind::KwPackage
                | Kind::KwImport
                | Kind::KwExport
                | Kind::KwWhere
                | Kind::KwExpect
        )
}
