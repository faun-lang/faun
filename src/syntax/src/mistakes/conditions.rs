//! Explains conditions that are written as in other languages, such as
//! `a ? b : c`, and early returns in the wrong place.

use super::{Kind, Message, Part, SyntaxError, Unexpected, require, suggestion};
use crate::lex::Kind::{
    Arrow, CallParen, Colon, Comma, Eq, EqEq, KwElse, KwIf, KwIs, KwReturn, KwThen, LBrace, Minus,
    Question, TypeIdent,
};
use faun_diagnostics::syntax::foreign::{self, ArmComma, Chosen};
use faun_diagnostics::syntax::{conditions, patterns};

impl<'a> Unexpected<'a> {
    pub(super) fn branch_mistake(&self, kind: Kind, open: Option<usize>) -> Option<SyntaxError> {
        let is_match = open
            .and_then(|open| open.checked_sub(1))
            .is_some_and(|before| self.kind_at(before) == KwIs);
        let message = match kind {
            LBrace | Colon if self.expects("`return`") || self.expected == ["`then`"] => {
                self.condition_without_then()
            }
            Colon if is_match && self.expects("`then`") => {
                return Some(self.arm_without_then());
            }
            _ if !is_match && self.is_after_condition() => self.condition_before_value(),
            KwElse if self.kind(1) == KwReturn && open.is_none() && self.expects("a new line") => {
                conditions::early_return_outside_block()
            }
            Eq if self.expects("`then`") && !self.expects("`)`") => self.condition_with_equals()?,
            KwThen if self.expects("a new line") => self.arms_without_parentheses()?,
            Comma if is_match && self.expects("a new line") => {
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
            && self.previous(self.at, KwIf).is_some()
            && !self.row().contains(KwThen)
    }

    /// Explains `if a b`, whose `b` is the token.
    fn condition_before_value(&self) -> Message {
        let written = self
            .condition_before()
            .zip(self.rest_of_row(self.at))
            .and_then(|(test, value)| suggestion(format!("if {test} then {value}")));
        foreign::condition_before_value(written.as_deref())
    }

    /// Explains `if a = b` and `if Ok(a) = b`.
    fn condition_with_equals(&self) -> Option<Message> {
        let condition = self.expression_before(self.at)?;
        // In `f(x) if x > 1 = 2`, the `=` is for a `then`.
        let head = self.line + 1;
        let is_guard = self.closing_of(head).map(|close| close + 2) == Some(condition.first);
        require(!is_guard || self.row().contains(KwThen))?;
        let is_pattern = self.kinds(condition.first) == [TypeIdent, CallParen];
        let operands = || {
            let left = self.test_before(self.at)?.shown()?;
            Some((left, self.test_from(self.at + 1)?.shown()?))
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
        let value = self.expression_before(self.matching_is()?);
        Some(foreign::arms_without_parentheses(
            value.and_then(Part::shown),
        ))
    }

    /// Returns the `is` of `x is A then b`, whose `then` is the token. Returns
    /// `None` for `if x is A then b`, where the `then` belongs to the `if`.
    fn matching_is(&self) -> Option<usize> {
        let mut at = self.at;
        while at > self.line {
            at -= 1;
            match self.kind_at(at) {
                KwIs => return Some(at),
                KwIf | KwThen | Arrow | Eq => return None,
                kind if kind.is_opening() => return None,
                kind if kind.is_closing() => at = self.opening_of(at)?,
                _ => {}
            }
        }
        None
    }

    /// Returns `a` for the token after `if a`.
    fn condition_before(&self) -> Option<String> {
        let condition = self.expression_before(self.at)?;
        require(self.kind_at(condition.first.checked_sub(1)?) == KwIf)?;
        condition.translated()
    }

    /// Explains `if a { b } else { c }` and `if a: b`, whose `{` or `:` is the
    /// token.
    fn condition_without_then(&self) -> Message {
        let mark = self.text(0);
        if self.kind(1) == KwReturn {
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
        let result = if self.kind(0) == LBrace {
            let mut inside = self.inside(self.at)?;
            inside.first += 1;
            inside.value()?
        } else {
            self.expression_from(self.at + 2)?.translated()?
        };
        Some(format!("if {} return {result}", self.condition_before()?))
    }

    /// Returns `if a then b else c` for `if a { b } else { c }`.
    fn braced_choice(&self) -> Option<String> {
        require(self.kind(0) == LBrace)?;
        let value = self.group(self.at)?;
        let otherwise = value.end + 1;
        require(self.kinds(value.end) == [KwElse, LBrace])?;
        suggestion(format!(
            "if {} then {} else {}",
            self.condition_before()?,
            self.inside(self.at)?.value()?,
            self.inside(otherwise)?.value()?
        ))
    }

    /// Explains `b if a else c`, whose `if` is the token.
    pub(super) fn condition_after_its_value(&self) -> Option<SyntaxError> {
        require(self.kind(0) == KwIf && self.follows_operand() && !self.begins_row(self.at))?;
        let row = self.row();
        let next =
            (row.first + 1..row.end).find(|&at| matches!(self.kind_at(at), KwThen | KwElse))?;
        require(self.kind_at(next) == KwElse)?;
        let written = || {
            let value = self.expression_before(self.at)?.shown()?;
            let condition = self.part(self.at + 1..next).value()?;
            let otherwise = self.value_after(next)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::condition_after_value(written().as_deref());
        Some(self.here(message))
    }

    /// Explains `[a ? b : c]`, whose `b` is the token. The parser reads `a?`,
    /// which is valid.
    pub(super) fn ternary(&self) -> Option<SyntaxError> {
        require(self.kind(-1) == Question && self.begins_operand(0))?;
        let colon = self.row().find(Colon)?;
        require(!self.part(self.at..colon).contains(Arrow))?;
        let written = || {
            let condition = self.expression_before(self.at - 1)?.translated()?;
            let value = self.part(self.at..colon).value()?;
            let otherwise = self.value_after(colon)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::ternary(written().as_deref());
        Some(self.error_at(-1, -1, message))
    }

    /// Explains `A => 1` and `A: 1` in `x is (…)`, whose `=>` or `:` is the
    /// token.
    pub(crate) fn arm_without_then(&self) -> SyntaxError {
        let written = self
            .expression_before(self.at)
            .and_then(Part::shown)
            .and_then(|pattern| Some(format!("{pattern} then {}", self.body_from(self.at + 1)?)));
        self.here(conditions::arm_without_then(
            self.text(0),
            written.as_deref(),
        ))
    }

    /// Explains a row `-1 then b` or `==a then b` in `x is (…)`, whose `then`
    /// is the token. The parser reads the `-` or `==` as an operator that
    /// continues the row above.
    pub(super) fn continued_arm(&self) -> Option<SyntaxError> {
        require(self.kind(0) == KwThen && self.expects("a new line"))?;
        let first = (self.line + 1..self.at).rfind(|&at| self.begins_row(at))?;
        let pattern = self.part(first..self.at).span()?;
        let message = match self.kind_at(first) {
            Minus => patterns::negative_begins_line(pattern.text(self.source)),
            EqEq => {
                let value = self.part(first + 1..self.at).span()?;
                patterns::comparison_begins_line(value.text(self.source))
            }
            _ => return None,
        };
        Some(SyntaxError::new(pattern, message))
    }

    /// Returns `if a return b` for its `return`.
    pub(crate) fn early_return_here(&self) -> Option<&'a str> {
        self.part(self.previous(self.at, KwIf)?..self.returned()?.end)
            .shown()
    }

    /// Returns `b` for `return b`, whose `return` is the token. Returns `None`
    /// if a `then` follows, because `b` is the pattern of the next arm.
    fn returned(&self) -> Option<Part<'a>> {
        self.expression_from(self.at + 1)
            .filter(|value| self.kind_at(value.end) != KwThen)
    }

    /// Explains `if a then return b`, whose `return` is the token.
    pub(crate) fn return_after_then(&self) -> Option<Message> {
        let keyword = self.previous(self.at, KwIf)?;
        let condition = self.part(keyword + 1..self.at - 1).shown()?;
        let returned = self.expression_from(self.at + 1)?;
        let value = returned.shown()?;
        let has_else = self.kind_at(returned.end) == KwElse;
        if has_else && self.kind_at(returned.end + 1) == KwReturn {
            let written = self
                .expression_from(returned.end + 2)
                .and_then(Part::shown)
                .map(|other| format!("if {condition} then {value} else {other}"));
            return Some(conditions::returns_in_both(written.as_deref()));
        }
        // `f(a) -> if a then return b else c` has no line to return early from.
        require(!has_else || self.kind_at(keyword.checked_sub(1)?) != Arrow)?;
        let written = suggestion(format!("if {condition} return {value}"));
        Some(conditions::return_after_then(written.as_deref()))
    }

    /// Returns `if a then b` for the `->` of `if a -> b`.
    pub(crate) fn condition_with_then(&self) -> Option<String> {
        let condition = self.part(self.previous(self.at, KwIf)?..self.at).shown()?;
        let result = self.expression_from(self.at + 1)?.shown()?;
        Some(format!("{condition} then {result}"))
    }

    /// Returns the early return `a else return c` for
    /// `if a then b else return c`, whose `return` is the token.
    pub(crate) fn early_return_of_else(&self) -> Option<String> {
        let condition = self
            .expression_from(self.previous(self.at, KwIf)? + 1)?
            .shown()?;
        let returned = self.part(self.at..self.returned()?.end).shown()?;
        Some(format!("{condition} else {returned}"))
    }
}
