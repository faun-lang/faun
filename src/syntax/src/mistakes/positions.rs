use crate::ast::Span;
use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use crate::mistakes::records::{field_name, is_field_name};
use faun_diagnostics::syntax::foreign::{self, Index};

/// What a help names the members of a tuple that has no names for them.
const MEMBERS: [&str; 3] = ["first", "second", "third"];

impl Unexpected<'_> {
    /// `xs[0]`, `xs[-1]`, `xs[1:3]` or `value["key"]`, and each as what a line
    /// changes, whose `[` is the token.
    pub(super) fn index_in_brackets(&self) -> SyntaxError {
        let last = self.at.checked_sub(1);
        let start = last
            .and_then(|last| self.code.operand_start(last))
            .unwrap_or(self.at);
        let value = last.and_then(|last| self.list_from(start, last));
        let value = value.as_deref();
        if self.kind(1) == Some(Kind::Nested) {
            return self.key_in_interpolation(value);
        }
        let Some(close) = self.code.closing_of(self.at) else {
            return SyntaxError::new(
                self.span(0, 0),
                foreign::index_in_brackets(None, value, Index::Unknown),
            );
        };
        let inside = self.code.inside(self.at);
        let new = self.value_bound_to(start, close);
        let is_key = matches!(self.kind(1), Some(Kind::StrStart | Kind::Char));
        let slice = self.slice(close);
        let index = match (inside.as_deref(), new.as_deref()) {
            _ if slice.is_some() => slice.as_ref().map_or(Index::Unknown, Slice::shown),
            (None, _) => Index::Unknown,
            (Some(key), Some(new)) if is_key => Index::AssignedKey { key, new },
            (Some(index), Some(new)) => Index::Assigned { index, new },
            (Some(key), None) if is_key => Index::Key {
                key,
                field: field_name(key),
            },
            (Some("-1"), None) => Index::Last,
            (Some(index), None) => Index::Position(index),
        };
        SyntaxError::new(
            self.code.tokens[self.at]
                .span()
                .through(self.code.tokens[close].span()),
            foreign::index_in_brackets(self.code.shown(start, close), value, index),
        )
    }

    /// The value from `start` to `last`, or the bytes of a string, which has
    /// no positions of its own.
    fn list_from(&self, start: usize, last: usize) -> Option<String> {
        let value = self.code.shown(start, last)?;
        Some(if self.code.kind_at(start) == Kind::StrStart {
            format!("{value}.to_utf8()")
        } else {
            value.to_owned()
        })
    }

    /// `1` in a line `xs[0] = 1`, where `xs[0]` is from `start` to `close`.
    fn value_bound_to(&self, start: usize, close: usize) -> Option<String> {
        let is_bound = self.code.kind_at(close + 1) == Kind::Eq
            && start + 1 == self.at
            && self.code.is_first_on_line(self.code.tokens[start]);
        is_bound.then(|| {
            self.code
                .value_after(close + 1)
                .unwrap_or_else(|| "…".to_owned())
        })
    }

    /// `"${value["key"]}"`: a string's `${…}` ends at its first quote, so the
    /// key is read from the text.
    fn key_in_interpolation(&self, value: Option<&str>) -> SyntaxError {
        let key = self.interpolated_key();
        let written = value
            .zip(key)
            .map(|(value, key)| format!("{value}[\"{key}\"]"));
        let field = key.filter(|key| is_field_name(key));
        SyntaxError::new(
            self.span(0, 0),
            foreign::index_in_brackets(written.as_deref(), value, Index::InterpolatedKey { field }),
        )
    }

    /// The text of a string that begins after the token, in a string's `${…}`.
    fn interpolated_key(&self) -> Option<&str> {
        let quote = self.token(1)?;
        let after = self.code.source.get(usize::try_from(quote.end).ok()?..)?;
        let (key, _) = after.split_once('"')?;
        (is_short(key) && after[key.len() + 1..].starts_with(']')).then_some(key)
    }

    /// `[from:to]` that ends at `close`.
    fn slice(&self, close: usize) -> Option<Slice> {
        let parts = self.code.split(self.at + 1, close, Kind::Colon);
        let [(from, colon), (to, end)] = parts[..] else {
            return None;
        };
        let part = |first: usize, end: usize| {
            (first < end)
                .then(|| self.code.shown(first, end - 1))
                .flatten()
                .map(str::to_owned)
        };
        let is_operand = |first: usize, end: usize| {
            first == end
                || self.code.operand_end(first) == Some(end - 1)
                    && self.code.kind_at(first) != Kind::Minus
        };
        if !is_operand(from, colon) || !is_operand(to, end) {
            return None;
        }
        let (from, to) = (part(from, colon), part(to, end));
        let count = from.as_ref().zip(to.as_ref()).map(|(from, to)| {
            match (from.parse::<usize>(), to.parse::<usize>()) {
                (Ok(from), Ok(to)) => to.saturating_sub(from).to_string(),
                _ => format!("{to} - {from}"),
            }
        });
        Some(Slice { from, to, count })
    }

    /// `pair.0`, whose number is the token.
    pub(super) fn tuple_position(&self) -> Option<SyntaxError> {
        let last = self.at.checked_sub(2)?;
        if self.code.kind_at(last) == Kind::Ident
            && self.code.operand_start(last) == Some(last)
            && let Some(bars) = self.code.lambda_with(self.code.text_at(last), last)
            && let Some(lambda) = self.lambda_with_members(self.code.text_at(last), bars)
        {
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::tuple_position_in_lambda(self.code.shown(last, self.at)?, &lambda),
            ));
        }
        if self.code.kind_at(last) == Kind::Ident
            && let Some(clause) = self.clause_with_members(self.code.text_at(last))
        {
            let written = self.code.shown(last, self.at)?;
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::tuple_position_in_clause(written, &clause),
            ));
        }
        if let Some((written, test)) = self.expectation_of_member(last) {
            return Some(SyntaxError::new(
                self.span(0, 0),
                foreign::tuple_position_in_expectation(written, test.as_deref()),
            ));
        }
        let tuple = self
            .code
            .operand_start(last)
            .and_then(|first| self.code.shown(first, last));
        let written = self
            .code
            .operand_start(last)
            .and_then(|first| self.code.shown(first, self.at));
        Some(SyntaxError::new(
            self.span(0, 0),
            foreign::tuple_position(written, tuple, self.text(0)),
        ))
    }

    /// `|(_, second)| second` for `|p| p.1`, whose bars are at `bars` and
    /// where `tuple` is read only by position.
    fn lambda_with_members(&self, tuple: &str, bars: (usize, usize)) -> Option<String> {
        let (_, close) = bars;
        let (parameters, body) = self.parameters_with_members(tuple, bars, close + 1)?;
        let written = format!("|{parameters}| {body}");
        is_short(&written).then_some(written)
    }

    /// `f((_, second)) -> second` for `f(p) -> p.1`, where the clause is on
    /// one row and `tuple` is read only by position.
    fn clause_with_members(&self, tuple: &str) -> Option<String> {
        let name = self.code.line;
        let open = name + 1;
        let is_clause =
            self.code.kind_at(name) == Kind::Ident && self.code.kind_at(open) == Kind::CallParen;
        let close = is_clause.then(|| self.code.closing_of(open)).flatten()?;
        if self.code.kind_at(close + 1) != Kind::Arrow
            || self.code.kind_at(close + 2) == Kind::LParen
        {
            return None;
        }
        let (parameters, body) = self.parameters_with_members(tuple, (open, close), close + 2)?;
        let written = format!("{}({parameters}) -> {body}", self.code.text_at(name));
        is_short(&written).then_some(written)
    }

    /// The code between `brackets` and the code from `first`, with each
    /// member of `tuple` named in the brackets.
    fn parameters_with_members(
        &self,
        tuple: &str,
        brackets: (usize, usize),
        first: usize,
    ) -> Option<(String, String)> {
        let (open, close) = brackets;
        let last = self.code.expression_end(first)?;
        if (open..=last).any(|at| MEMBERS.contains(&self.code.text_at(at)))
            || !(open + 1..close).any(|at| self.code.text_at(at) == tuple)
        {
            return None;
        }
        let (pattern, body) = self.named_members(tuple, first, last)?;
        let parameters: Vec<&str> = (open + 1..close)
            .filter(|&at| self.code.kind_at(at) != Kind::Comma)
            .map(|at| match self.code.text_at(at) {
                name if name == tuple => pattern.as_str(),
                other => other,
            })
            .collect();
        Some((parameters.join(", "), body))
    }

    /// The pattern `(first, second)` and the code from `first` to `last` with
    /// those names for `tuple.0` and `tuple.1`.
    fn named_members(&self, tuple: &str, first: usize, last: usize) -> Option<(String, String)> {
        let mut names = ["_"; MEMBERS.len()];
        let mut body = String::new();
        let mut end = self.code.tokens[first].span().start;
        let mut at = first;
        while at <= last {
            let start = self.code.tokens[at].span().start;
            body.push_str(
                Span {
                    start: end,
                    end: start,
                }
                .text(self.code.source),
            );
            if self.code.text_at(at) == tuple && self.code.kind_at(at - 1) != Kind::Dot {
                let position: usize = self.code.text_at(at + 2).parse().ok()?;
                let is_member = self.code.kind_at(at + 1) == Kind::Dot;
                let name = MEMBERS.get(position).filter(|_| is_member)?;
                names[position] = name;
                body.push_str(name);
                at += 2;
            } else {
                body.push_str(self.code.text_at(at));
            }
            end = self.code.tokens[at].span().end;
            at += 1;
        }
        let count = names.iter().rposition(|name| *name != "_")? + 1;
        let pattern = format!("({})", names[..count.max(2)].join(", "));
        Some((pattern, body))
    }
}

struct Slice {
    from: Option<String>,
    to: Option<String>,
    count: Option<String>,
}

impl Slice {
    fn shown(&self) -> Index<'_> {
        Index::Slice {
            from: self.from.as_deref(),
            to: self.to.as_deref(),
            count: self.count.as_deref(),
        }
    }
}
