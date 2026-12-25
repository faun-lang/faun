//! Explains reading by position, such as `xs[0]` and `pair.0`.

use super::Unexpected;
use super::records::{field_name, is_field_name};
use crate::ast::Span;
use crate::code::{Part, index, is_short};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::foreign::{self, Index};

/// The names that an error suggests for the members of a tuple.
const MEMBERS: [&str; 3] = ["first", "second", "third"];

/// The parameters `(_, second)` and the body `second` of
/// `|(_, second)| second`, which replaces `|p| p.1`.
struct WithPattern {
    parameters: String,
    body: String,
}

impl<'a> Unexpected<'a> {
    /// Explains `xs[0]`, `xs[-1]`, `xs[1:3]`, `value["key"]` and `xs[0] = 1`,
    /// whose `[` is the token.
    pub(super) fn index_in_brackets(&self) -> SyntaxError {
        let list = self.code.operand_before(self.at);
        let value = list.and_then(|list| {
            let value = list.shown()?;
            // A string has no positions, but its bytes do.
            Some(if self.code.kind_at(list.first) == Kind::StrStart {
                format!("{value}.to_utf8()")
            } else {
                value.to_owned()
            })
        });
        let value = value.as_deref();
        if self.kind(1) == Kind::Nested {
            return self.key_in_interpolation(value);
        }
        let Some(brackets) = self.code.group(self.at) else {
            return self.here(foreign::index_in_brackets(None, value, Index::Unknown));
        };
        let first = list.map_or(self.at, |list| list.first);
        let whole = self.code.part(first..brackets.end);
        let new = self.value_bound_to(whole);
        let inside = self.code.part(self.at + 1..brackets.end - 1);
        let written = self.single_index(inside);
        let index = self
            .slice(inside)
            .unwrap_or_else(|| self.index(written.as_deref(), new.as_deref()));
        let message = foreign::index_in_brackets(whole.shown(), value, index);
        let span = brackets.span().unwrap_or_else(|| self.span(0, 0));
        SyntaxError::new(span, message)
    }

    /// Returns `n + 1` for `n + 1`, and `None` for what isn't the index of one
    /// element, such as `1..3`, `-2` or `1, 2`.
    fn single_index(&self, inside: Part<'_>) -> Option<String> {
        let index = self.code.whole_expression(inside.first)?;
        let is_range = (index.first..index.end)
            .any(|at| self.code.kind_at(at) == Kind::Dot && self.code.kind_at(at + 1) == Kind::Dot);
        let written = index.translated()?;
        let is_negative = self.code.kind_at(index.first) == Kind::Minus && written != "-1";
        (index.end == inside.end && !is_range && !is_negative).then_some(written)
    }

    /// Returns the kind of index. `written` is what is in the brackets, and
    /// `new` is `1` for `xs[0] = 1`.
    fn index<'b>(&self, written: Option<&'b str>, new: Option<&'b str>) -> Index<'b> {
        let is_key = matches!(self.kind(1), Kind::StrStart | Kind::Char);
        match (written, new) {
            (None, _) => Index::Unknown,
            (Some(key), Some(new)) if is_key => Index::AssignedKey { key, new },
            (Some(index), Some(new)) => Index::Assigned { index, new },
            (Some(key), None) if is_key => Index::Key {
                key,
                field: field_name(key),
            },
            (Some("-1"), None) => Index::Last,
            (Some(index), None) => Index::Position(index),
        }
    }

    /// Returns the index for `1:3`, `1:` or `:3`, unless an end is negative.
    fn slice(&self, inside: Part<'a>) -> Option<Index<'a>> {
        let [from, to] = inside.split(Kind::Colon)[..] else {
            return None;
        };
        let is_position = |part: Part<'_>| {
            let operand = self.code.operand_from(part.first);
            part.is_empty()
                || self.code.kind_at(part.first) != Kind::Minus
                    && operand.is_some_and(|operand| operand.end == part.end)
        };
        (is_position(from) && is_position(to)).then(|| Index::Slice {
            from: from.shown(),
            to: to.shown(),
        })
    }

    /// Returns `1` for a line `xs[0] = 1`, whose `xs[0]` is `element`.
    fn value_bound_to(&self, element: Part<'_>) -> Option<String> {
        let is_bound = self.code.kind_at(element.end) == Kind::Eq
            && element.first + 1 == self.at
            && self.code.begins_row(element.first);
        is_bound.then(|| {
            self.code
                .value_after(element.end)
                .unwrap_or_else(|| "…".to_owned())
        })
    }

    /// Explains `"${value["key"]}"`, whose first `[` is the token. The lexer
    /// ends the string at the quote before `key`, so this finds the key in the
    /// source.
    fn key_in_interpolation(&self, value: Option<&str>) -> SyntaxError {
        let key = self.interpolated_key();
        let written = value
            .zip(key)
            .map(|(value, key)| format!("{value}[\"{key}\"]"));
        let field = key.filter(|key| is_field_name(key));
        let index = Index::InterpolatedKey { field };
        self.here(foreign::index_in_brackets(written.as_deref(), value, index))
    }

    fn interpolated_key(&self) -> Option<&str> {
        let quote = self.code.tokens.get(self.at + 1)?;
        let after = self.code.source.get(index(quote.end)..)?;
        let (key, rest) = after.split_once('"')?;
        (is_short(key) && rest.starts_with(']')).then_some(key)
    }

    /// Explains `pair.0`, whose `0` is the token.
    pub(super) fn tuple_position(&self) -> Option<Message> {
        let last = self.at.checked_sub(2)?;
        let tuple = self.code.operand_before(self.at - 1);
        let is_variable = self.code.kind_at(last) == Kind::Ident
            && tuple.is_some_and(|tuple| tuple.first == last);
        if is_variable {
            let name = self.code.text_at(last);
            let member = self.code.part(last..self.at + 1).shown();
            if let Some(lambda) = self.lambda_with_pattern(name) {
                return Some(foreign::tuple_position_in_lambda(member?, &lambda));
            }
            if let Some(clause) = self.clause_with_pattern(name) {
                return Some(foreign::tuple_position_in_clause(member?, &clause));
            }
        }
        if let Some(message) = self.position_in_expectation() {
            return Some(message);
        }
        let written = tuple.and_then(|tuple| self.code.part(tuple.first..self.at + 1).shown());
        let tuple = tuple.and_then(Part::shown);
        Some(foreign::tuple_position(written, tuple, self.text(0)))
    }

    /// Returns `|(_, second)| second` for the lambda `|p| p.1` around the
    /// token. `tuple` is `p`.
    fn lambda_with_pattern(&self, tuple: &str) -> Option<String> {
        let parameters = self.lambda_with(tuple)?;
        let WithPattern { parameters, body } =
            self.with_pattern(tuple, parameters, parameters.end + 1)?;
        let written = format!("|{parameters}| {body}");
        is_short(&written).then_some(written)
    }

    /// Returns the parameters `p, q` of the lambda `|p, q| …` around the token.
    /// If there are several, it is the innermost with a parameter `name`.
    fn lambda_with(&self, name: &str) -> Option<Part<'a>> {
        (self.code.line..self.at).rev().find_map(|close| {
            if !self.code.is_lambda_bar(close) || self.code.begins_lambda(close) {
                return None;
            }
            let open = (self.code.line..close)
                .rev()
                .find(|&open| self.code.kind_at(open) == Kind::Bar)?;
            let has_name = (open + 1..close)
                .any(|at| self.code.kind_at(at) == Kind::Ident && self.code.text_at(at) == name);
            let body = self.code.expression_from(close + 1)?;
            (has_name && self.at - 2 < body.end).then(|| self.code.part(open + 1..close))
        })
    }

    /// Returns `f((_, second)) -> second` for the clause `f(p) -> p.1`, if it's
    /// on one row. `tuple` is `p`.
    fn clause_with_pattern(&self, tuple: &str) -> Option<String> {
        let name = self.code.line;
        let open = name + 1;
        if self.code.kind_at(name) != Kind::Ident || self.code.kind_at(open) != Kind::CallParen {
            return None;
        }
        let parameters = self.code.inside(open)?;
        let arrow = parameters.end + 1;
        if self.code.kind_at(arrow) != Kind::Arrow || self.code.kind_at(arrow + 1) == Kind::LParen {
            return None;
        }
        let WithPattern { parameters, body } = self.with_pattern(tuple, parameters, arrow + 1)?;
        let written = format!("{}({parameters}) -> {body}", self.code.text_at(name));
        is_short(&written).then_some(written)
    }

    /// Replaces the parameter `p` with `(_, second)`, and `p.1` in the body
    /// with `second`. `body` is the body's first token. Returns `None` if the
    /// code already uses one of the [`MEMBERS`].
    fn with_pattern(&self, tuple: &str, parameters: Part<'_>, body: usize) -> Option<WithPattern> {
        let body = self.code.expression_from(body)?;
        // `(p, q)` or `{x: p}` would need its brackets as well.
        let are_names = (parameters.first..parameters.end).all(|at| {
            matches!(
                self.code.kind_at(at),
                Kind::Ident | Kind::Wild | Kind::Comma
            )
        });
        if !are_names {
            return None;
        }
        let is_used =
            (parameters.first..body.end).any(|at| MEMBERS.contains(&self.code.text_at(at)));
        let mut names = ["_"; MEMBERS.len()];
        let body = self.name_members(tuple, body, &mut names)?;
        let count = names.iter().rposition(|name| *name != "_")? + 1;
        let pattern = format!("({})", names[..count.max(2)].join(", "));
        let written: Vec<&str> = (parameters.first..parameters.end)
            .filter(|&at| self.code.kind_at(at) != Kind::Comma)
            .map(|at| match self.code.text_at(at) {
                name if name == tuple => pattern.as_str(),
                other => other,
            })
            .collect();
        (!is_used && written.contains(&pattern.as_str())).then(|| WithPattern {
            parameters: written.join(", "),
            body,
        })
    }

    /// Returns `body` with `first` for `tuple.0`, and puts `first` in
    /// `names[0]`. Returns `None` if `body` uses `tuple` in another way.
    fn name_members(
        &self,
        tuple: &str,
        body: Part<'_>,
        names: &mut [&str; MEMBERS.len()],
    ) -> Option<String> {
        let mut written = String::new();
        let mut end = self.code.tokens[body.first].start;
        let mut at = body.first;
        while at < body.end {
            let start = self.code.tokens[at].start;
            written.push_str(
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
                written.push_str(name);
                at += 2;
            } else {
                written.push_str(self.code.text_at(at));
            }
            end = self.code.tokens[at].end;
            at += 1;
        }
        Some(written)
    }
}
