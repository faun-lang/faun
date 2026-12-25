use crate::lex::Kind;
use crate::mistakes::Unexpected;
use crate::mistakes::definitions::C_TYPES;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    pub(super) fn binding_mistake(&self, kind: Kind) -> Option<Message> {
        let has_type = match self.kind(-1) {
            Some(Kind::TypeIdent) => true,
            Some(Kind::Ident) => C_TYPES.contains(&self.text(-1)),
            _ => false,
        };
        // `Maybe a = Just a | Nothing`
        let is_type = self.kind(-1) == Some(Kind::TypeIdent)
            && self.at == self.code.line + 1
            && self.kind(2) == Some(Kind::TypeIdent)
            && matches!(
                self.kind(3),
                Some(Kind::Bar | Kind::Ident | Kind::TypeIdent)
            );
        if kind == Kind::Ident && is_type && self.kind(1) == Some(Kind::Eq) {
            return Some(foreign::type_arguments_without_parentheses(
                self.text(-1),
                Some(&format!("{}({})", self.text(-1), self.text(0))),
            ));
        }
        match kind {
            Kind::Ident if has_type && self.begins_line(-1) && self.kind(1) == Some(Kind::Eq) => {
                Some(foreign::type_before_name(
                    self.text(-1),
                    self.text(0),
                    self.code.value_after(self.at + 1).as_deref(),
                ))
            }
            Kind::Eq | Kind::Comma => self.bare_tuple(self.at).map(|grouped| {
                let equals = (self.at..self.code.row_end(self.at))
                    .find(|&at| self.code.kind_at(at) == Kind::Eq);
                let value = equals.and_then(|equals| self.grouped_value(equals));
                foreign::names_without_parentheses(&grouped, value.as_deref())
            }),
            _ => None,
        }
    }

    /// `(1, 2)` for `1, 2` after the `=` at `equals`.
    fn grouped_value(&self, equals: usize) -> Option<String> {
        if let Some(value) = self.code.value_after(equals) {
            return Some(value);
        }
        let end = self.code.row_end(equals);
        let last = end.checked_sub(1)?;
        let end = if self.code.kind_at(last) == Kind::RParen && self.code.opening_of(last)? < equals
        {
            last
        } else {
            end
        };
        let values = self.code.split(equals + 1, end, Kind::Comma);
        let are_values = values.iter().all(|&(first, end)| {
            self.code
                .expression_end(first)
                .is_some_and(|last| last + 1 == end)
        });
        let written = self.code.shown(equals + 1, end.checked_sub(1)?)?;
        (are_values && values.len() > 1).then(|| format!("({written})"))
    }

    /// `(a, b)` for a block's line that binds `a, b = …`, whose names end by
    /// `end`.
    pub(super) fn bare_tuple(&self, end: usize) -> Option<String> {
        let is_part = |kind| matches!(kind, Kind::Ident | Kind::Wild | Kind::Comma);
        let is_first = |at: usize| self.code.is_first_on_line(self.code.tokens[at]);
        let first = (self.code.line..=end)
            .rev()
            .find(|&at| is_first(at) || !is_part(self.code.tokens[at - 1].kind))?;
        let written = self.code.tokens[first..]
            .iter()
            .take_while(|token| is_part(token.kind))
            .count();
        let after = [first + written, first + written + 1].map(|at| {
            self.code
                .tokens
                .get(at)
                .map_or(Kind::Eof, |token| token.kind)
        });
        let binds = matches!(after, [Kind::Eq, _] | [Kind::Colon, Kind::Eq]);
        if self.opener().is_none() || !is_first(first) || written < 3 || !binds {
            return None;
        }
        let names = self.code.tokens[first]
            .span()
            .through(self.code.tokens[first + written - 1].span());
        Some(format!("({})", names.text(self.code.source)))
    }

    /// `/=` is another language's `!=` where it does not begin by naming what
    /// it assigns.
    pub(super) fn assignment(&self, operator: &str, at: usize) -> Option<Fix> {
        let changed = self.bound_again(at, |name| {
            self.changed_value(operator, at, name)
                .unwrap_or_else(|| "…".to_owned())
        });
        changed.or_else(|| {
            let whole = self.code.expression_around(at);
            (operator == "/=").then(|| fixes::compare_unequal(whole.as_deref()))
        })
    }

    /// `n * (a + b)` for `n *= a + b`, whose operator is at `at`.
    pub(super) fn changed_value(&self, operator: &str, at: usize, name: &str) -> Option<String> {
        let operator = match operator {
            "+=" | "-=" | "*=" | "/=" | "%=" => &operator[..1],
            _ => return None,
        };
        let value = self
            .code
            .value_after(at + 1)
            .unwrap_or_else(|| "…".to_owned());
        let last = self.code.expression_end(at + 2);
        let needs_group = last.is_some_and(|last| {
            self.code
                .operators(at + 2, last)
                .any(|inner| !binds_tighter(inner, operator))
        });
        Some(if needs_group {
            format!("{name} {operator} ({value})")
        } else {
            format!("{name} {operator} {value}")
        })
    }

    /// Binds what is before the operator at `at`, a name or a record's field
    /// at a line's start, to its new value.
    pub(super) fn bound_again(&self, at: usize, value: impl Fn(&str) -> String) -> Option<Fix> {
        let last = at.checked_sub(1).filter(|&last| last >= self.code.line)?;
        let first = self.code.operand_start(last)?;
        let is_path = (first..=last).all(|at| {
            matches!(
                (self.code.kind_at(at), (at - first) % 2),
                (Kind::Ident, 0) | (Kind::Dot, 1)
            )
        });
        let begins_line = first == self.code.line
            || self.code.kind_at(first - 1) == Kind::LParen
            || self.code.is_first_on_line(self.code.tokens[first]);
        if !is_path || !begins_line {
            return None;
        }
        let written = self.code.shown(first, last)?;
        let value = value(written);
        Some(match written.split_once('.') {
            Some((record, path)) => fixes::bind_changed_copy(record, path, &value),
            None => fixes::bind_again(written, &value),
        })
    }
}

/// Whether `inner` needs no parentheses on the right of `outer`.
fn binds_tighter(inner: Kind, outer: &str) -> bool {
    let is_product = matches!(inner, Kind::Star | Kind::Slash | Kind::Percent);
    match outer {
        "+" => is_product || matches!(inner, Kind::Plus | Kind::Minus),
        "-" => is_product,
        _ => false,
    }
}
