use crate::code::is_short;
use crate::error::SyntaxError;
use crate::lex::Kind;
use crate::mistakes::Unexpected;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::conditions;
use faun_diagnostics::syntax::foreign::{self, ArmComma, Chosen};
use faun_diagnostics::syntax::patterns;

impl<'a> Unexpected<'a> {
    pub(super) fn branch_mistake(&self, kind: Kind, open: Option<usize>) -> Option<SyntaxError> {
        let is_match = open
            .and_then(|open| open.checked_sub(1))
            .is_some_and(|before| self.code.kind_at(before) == Kind::KwIs);
        let here = |message| SyntaxError::new(self.span(0, 0), message);
        Some(match kind {
            Kind::LBrace | Kind::Colon
                if self.expects("`return`") || self.expected == ["`then`"] =>
            {
                let chosen = self.chosen(self.expects("`return`"));
                here(foreign::condition_without_then(
                    self.text(0),
                    chosen.shown(),
                ))
            }
            Kind::Colon if is_match && self.expects("`then`") => self.arm_without_then(),
            _ if self.expects("`then`")
                && !is_match
                && self.follows_operand()
                && self.begins_operand(0)
                && self.keyword_if().is_some()
                && !self.code.expression_like(self.at, Kind::KwThen) =>
            {
                here(self.condition_before_value())
            }
            Kind::KwElse
                if self.kind(1) == Some(Kind::KwReturn)
                    && open.is_none()
                    && self.expects("a new line") =>
            {
                here(conditions::early_return_outside_block())
            }
            Kind::Eq if self.expects("`then`") && !self.expects("`)`") => {
                here(self.condition_with_equals()?)
            }
            Kind::KwThen if self.expects("a new line") => here(self.arms_without_parentheses()?),
            Kind::Comma if is_match && self.expects("a new line") => here(self.arm_with_comma()),
            _ => return None,
        })
    }

    fn arm_with_comma(&self) -> Message {
        foreign::arm_with_comma(if self.ends_line_after(0) {
            ArmComma::EndsLine
        } else {
            ArmComma::BeforeArm
        })
    }

    /// `if a b`, whose `b` is the token.
    fn condition_before_value(&self) -> Message {
        let written = || {
            let condition = self.condition_before()?;
            let written = format!("if {condition} then {}", self.code.rest_of_row(self.at)?);
            is_short(&written).then_some(written)
        };
        foreign::condition_before_value(written().as_deref())
    }

    /// `if a = b` or `if Ok(a) = b`, whose `=` is the token.
    fn condition_with_equals(&self) -> Option<Message> {
        let left = self.code.operand_before(self.at);
        let sides = left.zip(self.code.operand_from(self.at + 1));
        let first = self.code.expression_start(self.at.checked_sub(1)?)?;
        let is_pattern = self.code.kind_at(first) == Kind::TypeIdent
            && self.code.kind_at(first + 1) == Kind::CallParen;
        Some(if is_pattern {
            let tested = sides.map(|(pattern, value)| format!("{value} is {pattern}"));
            foreign::condition_with_pattern(tested.as_deref())
        } else {
            let compared = sides.map(|(left, right)| format!("{left} == {right}"));
            foreign::condition_with_equals(compared.as_deref())
        })
    }

    /// `x is A then b`, whose `then` is the token.
    fn arms_without_parentheses(&self) -> Option<Message> {
        let is = self.bare_is()?;
        let value = self
            .code
            .expression_start(is.checked_sub(1)?)
            .and_then(|first| self.code.shown(first, is - 1));
        Some(foreign::arms_without_parentheses(value))
    }

    /// The condition of an `if` that ends before the token.
    fn condition_before(&self) -> Option<String> {
        let last = self.at.checked_sub(1)?;
        let first = self.code.expression_start(last)?;
        (self.code.kind_at(first.checked_sub(1)?) == Kind::KwIf)
            .then(|| self.code.translated(first, last))
            .flatten()
    }

    /// What a condition before the token, a `{` or a `:`, chooses.
    /// `can_return` where the `if` begins a block's line.
    fn chosen(&self, can_return: bool) -> WrittenChoice {
        let is_braced = self.kind(0) == Some(Kind::LBrace);
        let returns = self.kind(1) == Some(Kind::KwReturn);
        let close = if is_braced {
            self.code.closing_of(self.at)
        } else {
            Some(self.code.row_end(self.at))
        };
        if returns {
            let written = || {
                let result = if is_braced {
                    self.code.value_between(self.at + 1, close?)?
                } else {
                    let first = self.at + 2;
                    self.code
                        .translated(first, self.code.expression_end(first)?)?
                };
                Some(format!("if {} return {result}", self.condition_before()?))
            };
            return WrittenChoice::Return(written());
        }
        let written = || {
            let close = close?;
            if !is_braced || self.code.kind_at(close + 1) != Kind::KwElse {
                return None;
            }
            let value = self.code.value_between(self.at, close)?;
            let open = close + 2;
            if self.code.kind_at(open) != Kind::LBrace {
                return None;
            }
            let otherwise = self.code.value_between(open, self.code.closing_of(open)?)?;
            let written = format!(
                "if {} then {value} else {otherwise}",
                self.condition_before()?
            );
            is_short(&written).then_some(written)
        };
        match written() {
            None if can_return => WrittenChoice::Either,
            written => WrittenChoice::Value(written),
        }
    }

    /// The `is` before the token that is no condition of an `if`.
    fn bare_is(&self) -> Option<usize> {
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

    /// `a if condition else b`.
    pub(super) fn condition_after_its_value(&self) -> Option<SyntaxError> {
        let is_after = self.kind(0) == Some(Kind::KwIf)
            && self.follows_operand()
            && !self.code.is_first_on_line(self.code.tokens[self.at]);
        let next = (self.at + usize::from(is_after)..self.code.row_end(self.at))
            .find(|&at| matches!(self.code.kind_at(at), Kind::KwThen | Kind::KwElse))?;
        if !is_after || self.code.kind_at(next) != Kind::KwElse {
            return None;
        }
        let written = || {
            let value = self
                .code
                .shown(self.code.expression_start(self.at - 1)?, self.at - 1)?;
            let condition = self.code.value_between(self.at, next)?;
            let otherwise = self.code.value_after(next)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::condition_after_value(written().as_deref());
        Some(SyntaxError::new(self.span(0, 0), message))
    }

    pub(super) fn ternary(&self) -> Option<SyntaxError> {
        if self.kind(-1) != Some(Kind::Question) || !self.begins_operand(0) {
            return None;
        }
        let colon = (self.at..self.code.row_end(self.at))
            .take_while(|&at| self.code.kind_at(at) != Kind::Arrow)
            .find(|&at| self.code.kind_at(at) == Kind::Colon)?;
        let written = || {
            let question = self.at - 1;
            let before = question.checked_sub(1)?;
            let condition = self
                .code
                .translated(self.code.expression_start(before)?, before)?;
            let value = self.code.value_between(question, colon)?;
            let otherwise = self.code.value_after(colon)?;
            Some(format!("if {condition} then {value} else {otherwise}"))
        };
        let message = foreign::ternary(written().as_deref());
        Some(SyntaxError::new(self.span(-1, -1), message))
    }

    /// An arm whose pattern is before another token than `then`.
    pub(crate) fn arm_without_then(&self) -> SyntaxError {
        let written = || {
            let last = self.at.checked_sub(1)?;
            let pattern = self.code.shown(self.code.expression_start(last)?, last)?;
            let result = self
                .code
                .shown(self.at + 1, self.code.expression_end(self.at + 1)?)?;
            Some(format!("{pattern} then {result}"))
        };
        SyntaxError::new(
            self.span(0, 0),
            conditions::arm_without_then(self.text(0), written().as_deref()),
        )
    }

    /// An arm whose pattern begins `-1` or `==name`, which the result above
    /// takes as an operator and its operand.
    pub(super) fn continued_arm(&self) -> Option<SyntaxError> {
        if self.kind(0) != Some(Kind::KwThen) || !self.expects("a new line") {
            return None;
        }
        let first = (self.code.line..self.at)
            .rev()
            .find(|&at| self.code.is_first_on_line(self.code.tokens[at]))?;
        let operator = self.code.tokens[first];
        if first == self.code.line || !matches!(operator.kind, Kind::Minus | Kind::EqEq) {
            return None;
        }
        let first = isize::try_from(first).ok()? - isize::try_from(self.at).ok()?;
        let pattern = self.span(first, -1);
        let message = if operator.kind == Kind::Minus {
            patterns::negative_begins_line(pattern.text(self.code.source))
        } else {
            patterns::comparison_begins_line(self.span(first + 1, -1).text(self.code.source))
        };
        Some(SyntaxError::new(pattern, message))
    }

    /// The last `if` before the token.
    fn keyword_if(&self) -> Option<usize> {
        (self.code.line..self.at)
            .rev()
            .find(|&at| self.code.kind_at(at) == Kind::KwIf)
    }

    /// `if a return b`, whose `return` is the token.
    pub(crate) fn early_return_here(&self) -> Option<&'a str> {
        self.code.shown(self.keyword_if()?, self.returned_end()?)
    }

    /// The end of what the `return` that is the token returns, unless another
    /// arm follows it on its row.
    fn returned_end(&self) -> Option<usize> {
        self.code
            .expression_end(self.at + 1)
            .filter(|last| self.code.kind_at(last + 1) != Kind::KwThen)
    }

    /// What says that the `return` that is the token follows a `then`.
    pub(crate) fn return_after_then(&self) -> Option<Message> {
        let keyword = self.keyword_if()?;
        let then = self.at.checked_sub(1)?;
        let condition = self.code.shown(keyword + 1, then.checked_sub(1)?)?;
        let last = self.code.expression_end(self.at + 1)?;
        let value = self.code.shown(self.at + 1, last)?;
        let has_else = self.code.kind_at(last + 1) == Kind::KwElse;
        if has_else && self.code.kind_at(last + 2) == Kind::KwReturn {
            let other = last + 3;
            let written = self
                .code
                .expression_end(other)
                .and_then(|end| self.code.shown(other, end))
                .map(|other| format!("if {condition} then {value} else {other}"));
            return Some(conditions::returns_in_both(written.as_deref()));
        }
        // The value of a body's own `if` is the body's.
        if has_else && self.code.kind_at(keyword.checked_sub(1)?) == Kind::Arrow {
            return None;
        }
        let written = format!("if {condition} return {value}");
        let written = is_short(&written).then_some(written);
        Some(conditions::return_after_then(written.as_deref()))
    }

    /// `if a then b` for `if a -> b`, whose `->` is the token.
    pub(crate) fn condition_with_then(&self) -> Option<String> {
        let condition = self
            .code
            .shown(self.keyword_if()?, self.at.checked_sub(1)?)?;
        let result = self
            .code
            .shown(self.at + 1, self.code.expression_end(self.at + 1)?)?;
        Some(format!("{condition} then {result}"))
    }

    /// `a else return c` for `if a then b else return c`, whose `return` is
    /// the token.
    pub(crate) fn early_return_of_else(&self) -> Option<String> {
        let keyword = self.keyword_if()?;
        let last = self.code.expression_end(keyword + 1)?;
        let condition = self.code.shown(keyword + 1, last)?;
        let result = self.code.shown(self.at, self.returned_end()?)?;
        Some(format!("{condition} else {result}"))
    }
}

/// [`Chosen`] with the text it shows.
enum WrittenChoice {
    Value(Option<String>),
    Return(Option<String>),
    Either,
}

impl WrittenChoice {
    fn shown(&self) -> Chosen<'_> {
        match self {
            Self::Value(written) => Chosen::Value(written.as_deref()),
            Self::Return(written) => Chosen::Return(written.as_deref()),
            Self::Either => Chosen::Either,
        }
    }
}
