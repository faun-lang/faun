//! Explains tests of other languages, such as `assert a == b`. In Faun an
//! `expect a == b` is an item of the file.

use super::Unexpected;
use crate::code::is_short;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::foreign;

impl Unexpected<'_> {
    /// Explains a line `assert(a == b)`, `assert_eq!(a, b)` or
    /// `test("name", a == b)`.
    pub(crate) fn asserted(&self) -> Option<Message> {
        let open = self.code.line + 1;
        if self.code.kind_at(open) != Kind::CallParen {
            return None;
        }
        let members = self.code.inside(open)?.split(Kind::Comma);
        let written = match self.code.text_at(self.code.line) {
            "assert" | "assert!" => self.comparison_in(open),
            "assert_eq" | "assert_eq!" | "assertEqual" | "assertEquals" => match members[..] {
                [left, right] => Some(format!("{} == {}", left.shown()?, right.shown()?)),
                _ => None,
            },
            "test" => None,
            _ => return None,
        };
        Some(foreign::assertion_outside_function(written.as_deref()))
    }

    /// Whether `test …` or `assert …` is a test, as in `test a == b`.
    /// `test a = …` defines a function.
    pub(super) fn begins_test(&self) -> bool {
        self.begins_operand(0) && !self.code.row_from(self.at).contains(Kind::Eq)
    }

    /// Returns `a == b` for `assert a == b`, `test name a == b` and
    /// `test "name" (a == b)`.
    pub(super) fn tested_condition(&self) -> Option<String> {
        if self.kind(0) == Kind::StrStart {
            let open = self.code.closing_of(self.at)? + 1;
            let is_grouped = matches!(
                self.code.kind_at(open),
                Kind::LParen | Kind::CallParen | Kind::LBrace
            );
            return is_grouped.then(|| self.comparison_in(open)).flatten();
        }
        let is_named = self.text(-1) != "assert"
            && self.kind(0) == Kind::Ident
            && matches!(self.kind(1), Kind::Ident | Kind::Number);
        let before = self.at.checked_sub(1)?;
        self.code.value_after(before + usize::from(is_named))
    }

    /// Returns `a == b` for the bracket of `(a == b)`, `{ assert a == b }` or
    /// `{ expect a == b }`.
    fn comparison_in(&self, open: usize) -> Option<String> {
        let mut inside = self.code.inside(open)?;
        let has_keyword = self.code.text_at(inside.first) == "assert"
            || self.code.kind_at(inside.first) == Kind::KwExpect;
        inside.first += usize::from(has_keyword);
        let compares = (self.code.expression_from(inside.first)?)
            .operators()
            .any(|kind| matches!(kind, Kind::EqEq | Kind::Ne));
        compares.then(|| inside.value()).flatten()
    }

    /// Returns the error for `expect f(x).1 == 3`, whose `1` is the token. It
    /// suggests `expect f(x) is (_, 3)`.
    pub(super) fn position_in_expectation(&self) -> Option<Message> {
        let tuple = self.code.operand_before(self.at - 1)?;
        if self.code.kind_at(tuple.first.checked_sub(1)?) != Kind::KwExpect {
            return None;
        }
        let member = self.code.part(tuple.first..self.at + 1).shown()?;
        let written = || {
            let tuple = tuple.shown()?;
            let rest = self.code.expression_from(self.at + 1)?;
            let compares_number = self.kind(1) == Kind::EqEq
                && rest.end == rest.first + 2
                && matches!(self.kind(2), Kind::Number | Kind::Decimal);
            let written = match (compares_number, self.text(0)) {
                (true, "0") => format!("expect {tuple} is ({}, _)", self.text(2)),
                (true, "1") => format!("expect {tuple} is (_, {})", self.text(2)),
                (_, position) => {
                    let (pattern, name) = foreign::position_pattern(position);
                    let rest = rest.shown()?;
                    format!("expect {tuple} is {pattern} & {name} {rest}")
                }
            };
            is_short(&written).then_some(written)
        };
        let message = foreign::tuple_position_in_expectation(member, written().as_deref());
        Some(message)
    }
}
