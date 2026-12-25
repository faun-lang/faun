//! Explains assignments of other languages, such as `n += 1` and
//! `int x = 1`.

use super::Unexpected;
use super::definitions::C_TYPES;
use crate::code::Part;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::fixes::{self, Fix};
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    pub(super) fn binding_mistake(&self, kind: Kind) -> Option<Message> {
        match kind {
            Kind::Ident if self.kind(1) == Kind::Eq => self
                .type_with_variable()
                .or_else(|| self.type_before_name()),
            Kind::Eq | Kind::Comma => {
                let names = self.bare_tuple(self.at)?;
                let value = (self.code.row_from(self.at).find(Kind::Eq))
                    .and_then(|equals| self.grouped_value(equals));
                let message = foreign::names_without_parentheses(&names, value.as_deref());
                Some(message)
            }
            _ => None,
        }
    }

    /// Explains `Maybe a = Just a | Nothing`.
    fn type_with_variable(&self) -> Option<Message> {
        let is_type = self.kind(-1) == Kind::TypeIdent
            && self.at == self.code.line + 1
            && self.kind(2) == Kind::TypeIdent
            && matches!(self.kind(3), Kind::Bar | Kind::Ident | Kind::TypeIdent);
        is_type.then(|| {
            let (name, variable) = (self.text(-1), self.text(0));
            let written = format!("{name}({variable})");
            foreign::type_arguments_without_parentheses(name, Some(&written))
        })
    }

    /// Explains `int x = 1` and `Nat x = 1`.
    fn type_before_name(&self) -> Option<Message> {
        let is_type = match self.kind(-1) {
            Kind::TypeIdent => true,
            Kind::Ident => C_TYPES.contains(&self.text(-1)),
            _ => false,
        };
        (is_type && self.code.begins_line(self.at - 1)).then(|| {
            let value = self.code.value_after(self.at + 1);
            foreign::type_before_name(self.text(-1), self.text(0), value.as_deref())
        })
    }

    /// Returns `(1, 2)` for the `=` of `a, b = 1, 2`.
    fn grouped_value(&self, equals: usize) -> Option<String> {
        if let Some(value) = self.code.value_after(equals) {
            return Some(value);
        }
        let row = self.code.row_from(equals);
        let mut value = self.code.part(equals + 1..row.end);
        let last = value.end - 1;
        // The last `)` can be the block's.
        if self.code.kind_at(last) == Kind::RParen && self.code.opening_of(last)? < equals {
            value.end = last;
        }
        let members = value.split(Kind::Comma);
        let are_values = members.iter().all(|member| {
            self.code
                .expression_from(member.first)
                .is_some_and(|value| value.end == member.end)
        });
        let written = value.shown()?;
        (are_values && members.len() > 1).then(|| format!("({written})"))
    }

    /// Returns `(a, b)` for a line `a, b = …` of a block, or for `a, b := …`.
    /// `at` is the index of a comma between the names, or of the operator.
    pub(super) fn bare_tuple(&self, at: usize) -> Option<String> {
        let is_part = |at| {
            matches!(
                self.code.kind_at(at),
                Kind::Ident | Kind::Wild | Kind::Comma
            )
        };
        let first = (self.code.line..=at)
            .rev()
            .find(|&at| self.code.begins_row(at) || !is_part(at - 1))?;
        let end = (first..self.code.tokens.len()).find(|&at| !is_part(at))?;
        let binds = self.code.kind_at(end) == Kind::Eq
            || self.code.kind_at(end) == Kind::Colon && self.code.kind_at(end + 1) == Kind::Eq;
        if self.opener().is_none() || !self.code.begins_row(first) || end < first + 3 || !binds {
            return None;
        }
        let names = self.code.part(first..end).span()?;
        Some(format!("({})", names.text(self.code.source)))
    }

    /// Returns the fix for `n += 1`. A `/=` inside an expression, as in
    /// `f(x) -> x /= 1`, is how some languages write `!=`.
    pub(super) fn assignment(&self, operator: Part<'_>) -> Option<Fix> {
        let changed = self.bound_again(operator, |name| {
            self.changed_value(operator, name)
                .unwrap_or_else(|| "…".to_owned())
        });
        changed.or_else(|| {
            let compared = self.code.expression_before(operator.first)?;
            let is_compared =
                operator.shown() == Some("/=") && !self.code.begins_line(compared.first);
            let whole = self.code.expression_around(operator.first);
            is_compared.then(|| fixes::compare_unequal(whole.as_deref()))
        })
    }

    /// Returns `n * (a + b)` for the `*=` of `n *= a + b`.
    pub(super) fn changed_value(&self, operator: Part<'_>, name: &str) -> Option<String> {
        let sign = operator
            .shown()?
            .strip_suffix('=')
            .filter(|sign| matches!(*sign, "+" | "-" | "*" | "/" | "%"))?;
        let value = self
            .code
            .value_after(operator.end - 1)
            .unwrap_or_else(|| "…".to_owned());
        let needs_group = self
            .code
            .expression_from(operator.end)
            .is_some_and(|value| value.operators().any(|inner| !binds_tighter(inner, sign)));
        Some(if needs_group {
            format!("{name} {sign} ({value})")
        } else {
            format!("{name} {sign} {value}")
        })
    }

    /// Returns the fix `n = n + 1` for the `+=` of `n += 1`, and
    /// `r = {x: r.x + 1, *r}` for `r.x += 1`. `value` returns the new value for
    /// `n` or for `r.x`.
    pub(super) fn bound_again(
        &self,
        operator: Part<'_>,
        value: impl Fn(&str) -> String,
    ) -> Option<Fix> {
        if operator.first <= self.code.line {
            return None;
        }
        let changed = self.code.operand_before(operator.first)?;
        // Outside a block, `n = n + 1` would define `n` with itself. In a block
        // that a lambda returns, it wouldn't change the `n` outside.
        let block = self.opener()?;
        let is_local = (block..changed.first).any(|at| {
            self.code.begins_line(at) && self.code.text_at(at) == self.code.text_at(changed.first)
        });
        if self.code.is_lambda_bar(block.saturating_sub(1)) && !is_local {
            return None;
        }
        let is_path = (changed.first..changed.end).enumerate().all(|(place, at)| {
            let expected = if place % 2 == 0 {
                Kind::Ident
            } else {
                Kind::Dot
            };
            self.code.kind_at(at) == expected
        });
        if !is_path || !self.code.begins_line(changed.first) {
            return None;
        }
        let written = changed.shown()?;
        let value = value(written);
        Some(match written.split_once('.') {
            Some((record, path)) => fixes::bind_changed_copy(record, path, &value),
            None => fixes::bind_again(written, &value),
        })
    }
}

/// Whether `n outer a inner b` needs no parentheses. `n + a * b` doesn't, but
/// `n * (a + b)` does.
fn binds_tighter(inner: Kind, outer: &str) -> bool {
    let is_product = matches!(inner, Kind::Star | Kind::Slash | Kind::Percent);
    match outer {
        "+" => is_product || matches!(inner, Kind::Plus | Kind::Minus),
        "-" => is_product,
        _ => false,
    }
}
