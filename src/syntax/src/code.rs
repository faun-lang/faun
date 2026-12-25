use crate::ast::Span;
use crate::lex::{BYTE_ORDER_MARK, Kind, Token};

/// A help shows no more of a program than this.
pub(crate) const LONGEST_SHOWN: usize = 60;

#[derive(Clone, Copy)]
pub(crate) struct Code<'a> {
    pub(crate) tokens: &'a [Token],
    pub(crate) source: &'a str,
    /// The index of the first token of the line of items the parser is in.
    pub(crate) line: usize,
}

impl<'a> Code<'a> {
    /// Whether a token of `kind` is on the row, after the token at `first`.
    pub(crate) fn expression_like(&self, first: usize, kind: Kind) -> bool {
        (first..self.row_end(first)).any(|at| self.kind_at(at) == kind)
    }

    /// The names from `first` to before `end`, where only commas are between
    /// them.
    pub(crate) fn names_from(&self, first: usize, end: usize) -> Option<String> {
        let is_list = first < end
            && (first..end)
                .all(|at| self.kind_at(at).is_name() != (self.kind_at(at) == Kind::Comma));
        is_list
            .then(|| self.shown(first, end - 1))
            .flatten()
            .map(str::to_owned)
    }

    pub(crate) fn begins_argument(&self, first: usize) -> bool {
        first
            .checked_sub(1)
            .is_some_and(|before| matches!(self.kind_at(before), Kind::CallParen | Kind::Comma))
    }

    pub(crate) fn column(&self, token: usize) -> usize {
        self.source[..index(self.tokens[token].start)]
            .trim_start_matches(BYTE_ORDER_MARK)
            .bytes()
            .rev()
            .take_while(|&byte| byte != b'\n')
            .count()
    }

    pub(crate) fn is_first_on_line(&self, token: Token) -> bool {
        token.begins_line(self.source)
    }

    pub(crate) fn shown(&self, first: usize, last: usize) -> Option<&'a str> {
        let text = self.span_of(first, last)?.text(self.source);
        is_short(text).then_some(text)
    }

    pub(crate) fn span_of(&self, first: usize, last: usize) -> Option<Span> {
        if first > last {
            return None;
        }
        Some(
            self.tokens
                .get(first)?
                .span()
                .through(self.tokens.get(last)?.span()),
        )
    }

    pub(crate) fn kind_at(&self, at: usize) -> Kind {
        self.tokens.get(at).map_or(Kind::Eof, |token| token.kind)
    }

    pub(crate) fn text_at(&self, at: usize) -> &'a str {
        self.tokens
            .get(at)
            .map_or("", |token| token.text(self.source))
    }

    /// The last token of the expression that begins at `first`, on its row but
    /// for the lines inside its brackets.
    pub(crate) fn expression_end(&self, first: usize) -> Option<usize> {
        let mut at = first;
        let mut last = None;
        while self.continues_expression(at, first) {
            let end = if self.kind_at(at).is_opening() || self.kind_at(at) == Kind::StrStart {
                self.closing_of(at)?
            } else {
                at
            };
            last = Some(end);
            at = end + 1;
        }
        last
    }

    fn continues_expression(&self, at: usize, first: usize) -> bool {
        let kind = self.kind_at(at);
        let begins_row = at > first && self.is_first_on_line(self.tokens[at]);
        let begins_body = kind == Kind::LBrace && at > first && self.kind_at(at - 1).ends_operand();
        !begins_row && !begins_body && !self.ends_expression(at) && !self.is_lambda_bar(at)
    }

    /// Whether the token at `at` is outside any expression beside it. The `=`
    /// of another language's `===` is not.
    fn ends_expression(&self, at: usize) -> bool {
        let is_part = self.kind_at(at) == Kind::Eq
            && at > 0
            && self.tokens[at - 1].end == self.tokens[at].start
            && matches!(self.kind_at(at - 1), Kind::EqEq | Kind::Ne | Kind::Slash);
        (ends_expression(self.kind_at(at)) || self.text_at(at) == ";") && !is_part
    }

    /// The first token of the expression that ends at `last`, on its row but
    /// for the lines inside its brackets.
    pub(crate) fn expression_start(&self, last: usize) -> Option<usize> {
        let mut at = last;
        let mut first = None;
        while at >= self.line {
            let kind = self.kind_at(at);
            let start = if kind.is_closing() || kind == Kind::StrEnd {
                self.opening_of(at)?
            } else if kind.is_opening() || self.ends_expression(at) || self.is_lambda_bar(at) {
                break;
            } else {
                at
            };
            first = Some(start);
            if self.is_first_on_line(self.tokens[start]) || start == 0 {
                break;
            }
            at = start - 1;
        }
        first
    }

    /// The last token of the operand that begins at `first`, with its calls
    /// and members.
    pub(crate) fn operand_end(&self, first: usize) -> Option<usize> {
        let mut at = first;
        while matches!(self.kind_at(at), Kind::Minus | Kind::Bang) {
            at += 1;
        }
        let mut last = match self.kind_at(at) {
            kind if kind.is_opening() || kind == Kind::StrStart => self.closing_of(at)?,
            kind if kind.ends_operand() => at,
            _ => return None,
        };
        loop {
            last = match self.kind_at(last + 1) {
                Kind::CallParen => self.closing_of(last + 1)?,
                Kind::Question => last + 1,
                Kind::Dot if self.kind_at(last + 2).ends_operand() => last + 2,
                _ => return Some(last),
            };
        }
    }

    /// The first token of the operand that ends at `last`, without a `-` or a
    /// `!` before it.
    pub(crate) fn operand_start(&self, last: usize) -> Option<usize> {
        let mut at = last;
        loop {
            let kind = self.kind_at(at);
            let start = match kind {
                Kind::Question => at,
                _ if kind.is_closing() || kind == Kind::StrEnd => self.opening_of(at)?,
                _ if kind.ends_operand() => at,
                _ => return None,
            };
            let before = start.checked_sub(1).filter(|&at| at >= self.line);
            at = match (self.kind_at(start), before) {
                (Kind::CallParen | Kind::Question, Some(before)) => before,
                (_, Some(dot)) if self.kind_at(dot) == Kind::Dot && dot > self.line => dot - 1,
                _ => return Some(start),
            };
        }
    }

    /// The operand after the token at `at`.
    pub(crate) fn operand_after(&self, at: usize) -> Option<&'a str> {
        self.shown(at + 1, self.operand_end(at + 1)?)
    }

    /// `return x` after the token at `at`.
    pub(crate) fn return_after(&self, at: usize) -> Option<&'a str> {
        (self.kind_at(at + 1) == Kind::KwReturn)
            .then(|| self.shown(at + 1, self.expression_end(at + 2)?))
            .flatten()
    }

    /// The bracket or quote that ends the one at `open`.
    pub(crate) fn closing_of(&self, open: usize) -> Option<usize> {
        let mut depth = 0_usize;
        (open..self.tokens.len()).find(|&at| {
            depth += usize::from(opens(self.kind_at(at)));
            if closes(self.kind_at(at)) {
                depth = depth.saturating_sub(1);
                return depth == 0;
            }
            false
        })
    }

    /// The bracket or quote that the one at `close` ends.
    pub(crate) fn opening_of(&self, close: usize) -> Option<usize> {
        let mut depth = 0_usize;
        (self.line..=close).rev().find(|&at| {
            depth += usize::from(closes(self.kind_at(at)));
            if opens(self.kind_at(at)) {
                depth = depth.saturating_sub(1);
                return depth == 0;
            }
            false
        })
    }

    /// Whether the token at `at` is a bar around a lambda's parameters.
    pub(crate) fn is_lambda_bar(&self, at: usize) -> bool {
        self.kind_at(at) == Kind::Bar
            && (self.begins_lambda(at)
                || (self.line..at)
                    .rev()
                    .take_while(|&before| !self.is_first_on_line(self.tokens[before + 1]))
                    .find(|&before| self.kind_at(before) == Kind::Bar)
                    .is_some_and(|open| self.begins_lambda(open)))
    }

    fn begins_lambda(&self, bar: usize) -> bool {
        bar.checked_sub(1)
            .is_some_and(|before| matches!(self.kind_at(before), Kind::CallParen | Kind::Comma))
    }

    /// Whether a lambda in `body` has a parameter `name`.
    pub(crate) fn is_parameter_within(&self, name: &str, body: Span) -> bool {
        self.tokens_in(body)
            .filter(|&at| self.kind_at(at) == Kind::Bar && self.begins_lambda(at))
            .any(|open| {
                (open + 1..self.tokens.len())
                    .take_while(|&at| self.kind_at(at) != Kind::Bar)
                    .any(|at| self.text_at(at) == name)
            })
    }

    /// Whether the token at `at` is a name, and not a member or a field.
    pub(crate) fn is_value_name(&self, at: usize) -> bool {
        matches!(self.kind_at(at), Kind::Ident | Kind::EffectIdent)
            && self.kind_at(at - 1) != Kind::Dot
            && self.kind_at(at + 1) != Kind::Colon
    }

    pub(crate) fn tokens_in(&self, span: Span) -> impl Iterator<Item = usize> + '_ {
        (self.line..self.tokens.len())
            .skip_while(move |&at| self.tokens[at].start < span.start)
            .take_while(move |&at| self.tokens[at].start < span.end)
    }

    /// The bars of the innermost lambda with a parameter `name` whose body has
    /// the token at `at`.
    pub(crate) fn lambda_with(&self, name: &str, at: usize) -> Option<(usize, usize)> {
        (self.line..at).rev().find_map(|close| {
            let is_close = self.is_lambda_bar(close) && !self.begins_lambda(close);
            let open = (self.line..close)
                .rev()
                .find(|&open| self.kind_at(open) == Kind::Bar)
                .filter(|_| is_close)?;
            let has_name = (open + 1..close)
                .any(|at| self.kind_at(at) == Kind::Ident && self.text_at(at) == name);
            let has_token = self
                .expression_end(close + 1)
                .is_some_and(|last| at <= last);
            (has_name && has_token).then_some((open, close))
        })
    }

    /// The expression around the token at `at`, with other languages'
    /// operators in it written as Faun's.
    pub(crate) fn expression_around(&self, at: usize) -> Option<String> {
        let before = at.checked_sub(1).filter(|&before| before >= self.line)?;
        let first = self.expression_start(before)?;
        let last = self.expression_end(at)?;
        if !self.kind_at(last).ends_operand() {
            return None;
        }
        self.translated(first, last)
    }

    /// The tokens from `first` to `last`, with other languages' operators
    /// written as Faun's.
    pub(crate) fn translated(&self, first: usize, last: usize) -> Option<String> {
        self.shown(first, last)?;
        let mut written = String::new();
        let mut end = self.tokens[first].start;
        let mut at = first;
        while at <= last {
            let Token { start, .. } = self.tokens[at];
            written.push_str(self.source.get(range(end, start))?);
            let (text, length) = self
                .operator_at(at)
                .unwrap_or_else(|| (self.text_at(at), 1));
            written.push_str(text);
            at += length;
            end = self.tokens[at - 1].end;
        }
        Some(written)
    }

    /// Faun's operator for the one at `at`, and how many tokens that one is.
    fn operator_at(&self, at: usize) -> Option<(&'static str, usize)> {
        let after_operand = at > 0 && self.kind_at(at - 1).ends_operand();
        let word = match self.text_at(at) {
            "and" => Some("&"),
            "or" => Some("|"),
            _ => None,
        };
        if let Some(operator) = word {
            let joins = after_operand && self.kind_at(at + 1).begins_expression();
            return joins.then_some((operator, 1));
        }
        let span = self.span_of(at, at + 1)?;
        let touches = self.tokens[at].end == self.tokens[at + 1].start;
        let operator = match span.text(self.source) {
            "&&" => "&",
            "||" if after_operand => "|",
            "===" => "==",
            "!==" | "<>" | "/=" => "!=",
            _ => return None,
        };
        touches.then_some((operator, 2))
    }

    /// Whether an operator joins two parts of the tokens from `first` to
    /// `last`, outside their brackets.
    pub(crate) fn has_operator(&self, first: usize, last: usize) -> bool {
        self.operators(first, last).next().is_some()
    }

    /// The operators outside brackets, from `first` to `last`. A lambda's bars
    /// and a sign are none.
    pub(crate) fn operators(&self, first: usize, last: usize) -> impl Iterator<Item = Kind> {
        let mut depth = 0_usize;
        (first..=last).filter_map(move |at| {
            let kind = self.kind_at(at);
            if closes(kind) {
                depth = depth.saturating_sub(1);
            }
            let is_outside = depth == 0;
            if opens(kind) {
                depth += 1;
            }
            let joins = at > first && self.kind_at(at - 1).ends_operand();
            let is_word = matches!(self.text_at(at), "and" | "or") && at < last;
            (is_outside && joins && (is_operator(kind) || is_word)).then_some(kind)
        })
    }

    /// The parts of the tokens from `first` to before `end` that a token of
    /// `kind` separates, outside their brackets.
    pub(crate) fn split(&self, first: usize, end: usize, kind: Kind) -> Vec<(usize, usize)> {
        let mut parts = Vec::new();
        let mut depth = 0_usize;
        let mut start = first;
        for at in first..end {
            let here = self.kind_at(at);
            if closes(here) {
                depth = depth.saturating_sub(1);
            } else if opens(here) {
                depth += 1;
            } else if depth == 0 && here == kind {
                parts.push((start, at));
                start = at + 1;
            }
        }
        parts.push((start, end));
        parts
    }

    /// The first token after `at` that begins a row, or the end of the file.
    pub(crate) fn row_end(&self, at: usize) -> usize {
        (at + 1..self.tokens.len())
            .find(|&next| {
                self.kind_at(next) == Kind::Eof || self.is_first_on_line(self.tokens[next])
            })
            .unwrap_or(self.tokens.len() - 1)
    }

    /// Whether the file defines or imports `name`.
    pub(crate) fn defines(&self, name: &str) -> bool {
        self.tokens.windows(2).any(|pair| {
            pair[0].text(self.source) == name
                && self.is_first_on_line(pair[0])
                && matches!(
                    pair[1].kind,
                    Kind::CallParen | Kind::Colon | Kind::Eq | Kind::KwIf
                )
        })
    }

    /// The code between the bracket at `open` and its partner, on one row.
    pub(crate) fn inside(&self, open: usize) -> Option<String> {
        let close = self.closing_of(open)?;
        self.translated(open + 1, close.checked_sub(1)?)
    }

    /// The code from `first` to the end of its row.
    pub(crate) fn rest_of_row(&self, first: usize) -> Option<&str> {
        let last = self.row_end(first).checked_sub(1)?;
        let last = last.checked_sub(usize::from(self.text_at(last) == ";"))?;
        if (first..=last).any(|at| self.kind_at(at) == Kind::Error) {
            return None;
        }
        self.shown(first, last)
    }

    /// The expression after the token at `at`, which ends its row or its
    /// brackets.
    pub(crate) fn value_after(&self, at: usize) -> Option<String> {
        let first = at + 1;
        let last = self.expression_end(first)?;
        let next = self.kind_at(last + 1);
        let ends = next == Kind::Eof
            || next.is_closing()
            || self.text_at(last + 1) == ";"
            || self.is_first_on_line(self.tokens[last + 1]);
        if !ends || !self.kind_at(last).ends_operand() {
            return None;
        }
        self.translated(first, last)
    }

    /// The expression that is all of what is between two tokens.
    pub(crate) fn value_between(&self, open: usize, close: usize) -> Option<String> {
        let last = self.expression_end(open + 1)?;
        (last + 1 == close)
            .then(|| self.translated(open + 1, last))
            .flatten()
    }

    /// The operand before the operator at `at`.
    pub(crate) fn operand_before(&self, at: usize) -> Option<&str> {
        let last = at.checked_sub(1)?;
        self.shown(self.operand_start(last)?, last)
    }

    pub(crate) fn operand_from(&self, first: usize) -> Option<&str> {
        self.shown(first, self.operand_end(first)?)
    }
}

pub(crate) fn index(offset: u32) -> usize {
    usize::try_from(offset).expect("spans fit in usize")
}

/// `max_size` for `MAX_SIZE` and for `MaxSize`.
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

/// Returns the index of the first token on the row of the token at `at`.
pub(crate) fn row_start(tokens: &[Token], source: &str, at: usize) -> usize {
    (0..=at)
        .rev()
        .find(|&at| tokens[at].begins_line(source))
        .unwrap_or(0)
}

/// Returns the code at `span` if it's short enough to show in an error.
pub(crate) fn short(span: Span, source: &str) -> Option<&str> {
    Some(span.text(source)).filter(|code| is_short(code))
}

/// Whether a help can show `code` in a sentence.
pub(crate) fn is_short(code: &str) -> bool {
    !code.contains('\n') && code.chars().count() <= LONGEST_SHOWN
}

pub(crate) fn range(start: u32, end: u32) -> std::ops::Range<usize> {
    let [start, end] = [start, end].map(|at| usize::try_from(at).expect("u32 fits usize"));
    start..end
}

pub(crate) const fn opens(kind: Kind) -> bool {
    kind.is_opening() || matches!(kind, Kind::StrStart)
}

pub(crate) const fn closes(kind: Kind) -> bool {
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

/// Whether no expression contains a token of `kind` outside brackets, but for
/// an `if`.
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
