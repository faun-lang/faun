//! Explains conditions that are written as in other languages, such as
//! `a ? b : c`, and early returns in the wrong place.

use super::Unexpected;
use crate::code::{Part, is_short};
use crate::error::SyntaxError;
use crate::lex::Kind;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::foreign::{self, ArmComma, Chosen};
use faun_diagnostics::syntax::{conditions, patterns};

impl<'a> Unexpected<'a> {
    pub(super) fn branch_mistake(&self, kind: Kind, open: Option<usize>) -> Option<SyntaxError> {
        let is_match = open
            .and_then(|open| open.checked_sub(1))
            .is_some_and(|before| self.code.kind_at(before) == Kind::KwIs);
        let message = match kind {
            Kind::LBrace | Kind::Colon
                if self.expects("`return`") || self.expected == ["`then`"] =>
            {
                self.condition_without_then()
            }
            Kind::Colon if is_match && self.expects("`then`") => {
                return Some(self.arm_without_then());
            }
            _ if !is_match && self.is_after_condition() => self.condition_before_value(),
            Kind::KwElse
                if self.kind(1) == Kind::KwReturn
                    && open.is_none()
                    && self.expects("a new line") =>
            {
                conditions::early_return_outside_block()
            }
            Kind::Eq if self.expects("`then`") && !self.expects("`)`") => {
                self.condition_with_equals()?
            }
            Kind::KwThen if self.expects("a new line") => self.arms_without_parentheses()?,
            Kind::Comma if is_match && self.expects("a new line") => {
                foreign::arm_with_comma(if self.ends_row(0) {
                    ArmComma::EndsLine
                } else {
                    ArmComma::BeforeArm
                })
            }
            _ => return None,
        };
        Some(self.here(message))
    }

    /// Whether the token is the `b` of `if a b`.
    fn is_after_condition(&self) -> bool {
        self.expects("`then`")
            && self.follows_operand()
            && self.begins_operand(0)
            && self.last_if().is_some()
            && !self.code.row_from(self.at).contains(Kind::KwThen)
    }

    /// Explains `if a b`, whose `b` is the token.
    fn condition_before_value(&self) -> Message {
        let written = || {
            let condition = self.condition_before()?;
            let written = format!("if {condition} then {}", self.code.rest_of_row(self.at)?);
            is_short(&written).then_some(written)
        };
        foreign::condition_before_value(written().as_deref())
    }

    /// Explains `if a = b` and `if Ok(a) = b`.
    fn condition_with_equals(&self) -> Option<Message> {
        let condition = self.code.expression_before(self.at)?;
        // In `f(x) if x > 1 = 2`, the `=` is for a `then`.
        let head = self.code.line + 1;
        let is_guard = self.code.closing_of(head).map(|close| close + 2) == Some(condition.first);
        if is_guard && !self.code.row_from(self.at).contains(Kind::KwThen) {
            return None;
        }
        let is_pattern = self.code.kind_at(condition.first) == Kind::TypeIdent
            && self.code.kind_at(condition.first + 1) == Kind::CallParen;
        let operands = || {
            let left = self.code.test_before(self.at)?.shown()?;
            Some((left, self.code.test_from(self.at + 1)?.shown()?))
        };
        Some(if is_pattern {
            let tested = operands().map(|(pattern, value)| format!("{value} is {pattern}"));
            foreign::condition_with_pattern(tested.as_deref())
        } else {
            let compared = operands().map(|(left, right)| format!("{left} == {right}"));
            foreign::condition_with_equals(compared.as_deref())
        })
    }

    /// Explains `x is A then b`, whose `then` is the token.
    fn arms_without_parentheses(&self) -> Option<Message> {
        let value = self.code.expression_before(self.matching_is()?);
        Some(foreign::arms_without_parentheses(
            value.and_then(Part::shown),
        ))
    }

    /// Returns the `is` of `x is A then b`, whose `then` is the token. Returns
    /// `None` for `if x is A then b`, where the `then` belongs to the `if`.
    fn matching_is(&self) -> Option<usize> {
        let mut at = self.at;
        while at > self.code.line {
            at -= 1;
            match self.code.kind_at(at) {
                Kind::KwIs => return Some(at),
                Kind::KwIf | Kind::KwThen | Kind::Arrow | Kind::Eq => return None,
                kind if kind.is_opening() => return None,
                kind if kind.is_closing() => at = self.code.opening_of(at)?,
                _ => {}
            }
        }
        None
    }

    /// Returns `a` for the token after `if a`.
    fn condition_before(&self) -> Option<String> {
        let condition = self.code.expression_before(self.at)?;
        (self.code.kind_at(condition.first.checked_sub(1)?) == Kind::KwIf)
            .then(|| condition.translated())
            .flatten()
    }

    /// Explains `if a { b } else { c }` and `if a: b`, whose `{` or `:` is the
    /// token.
    fn condition_without_then(&self) -> Message {
        let mark = self.text(0);
        if self.kind(1) == Kind::KwReturn {
            let written = self.braced_return();
            return foreign::condition_without_then(mark, Chosen::Return(written.as_deref()));
        }
        let written = self.braced_choice();
        let chosen = if written.is_none() && self.expects("`return`") {
            Chosen::Either
        } else {
            Chosen::Value(written.as_deref())
        };
        foreign::condition_without_then(mark, chosen)
    }

    /// Returns `if a return b` for `if a { return b }` and `if a: return b`.
    fn braced_return(&self) -> Option<String> {
        let result = if self.kind(0) == Kind::LBrace {
            let mut inside = self.code.inside(self.at)?;
            inside.first += 1;
            inside.value()?
        } else {
            self.code.expression_from(self.at + 2)?.translated()?
        };
        Some(format!("if {} return {result}", self.condition_before()?))
    }

    /// Returns `if a then b else c` for `if a { b } else { c }`.
    fn braced_choice(&self) -> Option<String> {
        if self.kind(0) != Kind::LBrace {
            return None;
        }
        let value = self.code.group(self.at)?;
        let otherwise = value.end + 1;
        if self.code.kind_at(value.end) != Kind::KwElse
            || self.code.kind_at(otherwise) != Kind::LBrace
        {
            return None;
        }
        let written = format!(
            "if {} then {} else {}",
            self.condition_before()?,
            self.code.inside(self.at)?.value()?,
            self.code.inside(otherwise)?.value()?
        );
        is_short(&written).then_some(written)
    }

    /// Explains `b if a else c`, whose `if` is the token.
    pub(super) fn condition_after_its_value(&self) -> Option<SyntaxError> {
        if self.kind(0) != Kind::KwIf || !self.follows_operand() || self.code.begins_row(self.at) {
            return None;
        }
        let row = self.code.row_from(self.at);
        let next = (row.first + 1..row.end)
            .find(|&at| matches!(self.code.kind_at(at), Kind::KwThen | Kind::KwElse))?;
        if self.code.kind_at(next) != Kind::KwElse {
            return None;
        }
        let written = || {
            let value = self.code.expression_before(self.at)?.shown()?;
            let condition = self.code.part(self.at + 1..next).value()?;
            let otherwise = self.code.value_after(next)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::condition_after_value(written().as_deref());
        Some(self.here(message))
    }

    /// Explains `[a ? b : c]`, whose `b` is the token. The parser reads `a?`,
    /// which is valid.
    pub(super) fn ternary(&self) -> Option<SyntaxError> {
        if self.kind(-1) != Kind::Question || !self.begins_operand(0) {
            return None;
        }
        let colon = self.code.row_from(self.at).find(Kind::Colon)?;
        if self.code.part(self.at..colon).contains(Kind::Arrow) {
            return None;
        }
        let written = || {
            let condition = self.code.expression_before(self.at - 1)?.translated()?;
            let value = self.code.part(self.at..colon).value()?;
            let otherwise = self.code.value_after(colon)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::ternary(written().as_deref());
        Some(SyntaxError::new(self.span(-1, -1), message))
    }

    /// Explains `A => 1` and `A: 1` in `x is (…)`, whose `=>` or `:` is the
    /// token.
    pub(crate) fn arm_without_then(&self) -> SyntaxError {
        let written = || {
            let pattern = self.code.expression_before(self.at)?.shown()?;
            let result = self.body_from(self.at + 1)?;
            Some(format!("{pattern} then {result}"))
        };
        let message = conditions::arm_without_then(self.text(0), written().as_deref());
        self.here(message)
    }

    /// Explains a row `-1 then b` or `==a then b` in `x is (…)`, whose `then`
    /// is the token. The parser reads the `-` or `==` as an operator that
    /// continues the row above.
    pub(super) fn continued_arm(&self) -> Option<SyntaxError> {
        if self.kind(0) != Kind::KwThen || !self.expects("a new line") {
            return None;
        }
        let first = (self.code.line + 1..self.at)
            .rev()
            .find(|&at| self.code.begins_row(at))?;
        let pattern = self.code.part(first..self.at).span()?;
        let message = match self.code.kind_at(first) {
            Kind::Minus => patterns::negative_begins_line(pattern.text(self.code.source)),
            Kind::EqEq => {
                let value = self.code.part(first + 1..self.at).span()?;
                patterns::comparison_begins_line(value.text(self.code.source))
            }
            _ => return None,
        };
        Some(SyntaxError::new(pattern, message))
    }

    /// Returns the last `if` before the token.
    fn last_if(&self) -> Option<usize> {
        (self.code.line..self.at)
            .rev()
            .find(|&at| self.code.kind_at(at) == Kind::KwIf)
    }

    /// Returns `if a return b` for its `return`.
    pub(crate) fn early_return_here(&self) -> Option<&'a str> {
        self.code
            .part(self.last_if()?..self.returned()?.end)
            .shown()
    }

    /// Returns `b` for `return b`, whose `return` is the token. Returns `None`
    /// if a `then` follows, because `b` is the pattern of the next arm.
    fn returned(&self) -> Option<Part<'a>> {
        self.code
            .expression_from(self.at + 1)
            .filter(|value| self.code.kind_at(value.end) != Kind::KwThen)
    }

    /// Explains `if a then return b`, whose `return` is the token.
    pub(crate) fn return_after_then(&self) -> Option<Message> {
        let keyword = self.last_if()?;
        let condition = self.code.part(keyword + 1..self.at - 1).shown()?;
        let returned = self.code.expression_from(self.at + 1)?;
        let value = returned.shown()?;
        let has_else = self.code.kind_at(returned.end) == Kind::KwElse;
        if has_else && self.code.kind_at(returned.end + 1) == Kind::KwReturn {
            let written = self
                .code
                .expression_from(returned.end + 2)
                .and_then(Part::shown)
                .map(|other| format!("if {condition} then {value} else {other}"));
            return Some(conditions::returns_in_both(written.as_deref()));
        }
        // `f(a) -> if a then return b else c` has no line to return early from.
        if has_else && self.code.kind_at(keyword.checked_sub(1)?) == Kind::Arrow {
            return None;
        }
        let written = format!("if {condition} return {value}");
        let written = is_short(&written).then_some(written);
        Some(conditions::return_after_then(written.as_deref()))
    }

    /// Returns `if a then b` for the `->` of `if a -> b`.
    pub(crate) fn condition_with_then(&self) -> Option<String> {
        let condition = self.code.part(self.last_if()?..self.at).shown()?;
        let result = self.code.expression_from(self.at + 1)?.shown()?;
        Some(format!("{condition} then {result}"))
    }

    /// Returns the early return `a else return c` for
    /// `if a then b else return c`, whose `return` is the token.
    pub(crate) fn early_return_of_else(&self) -> Option<String> {
        let condition = self.code.expression_from(self.last_if()? + 1)?.shown()?;
        let returned = self.code.part(self.at..self.returned()?.end).shown()?;
        Some(format!("{condition} else {returned}"))
    }
}
