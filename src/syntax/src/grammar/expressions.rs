//! Parses expressions. Patterns are parsed here too, since the parser doesn't
//! know that `Some(n)` is a pattern until it reaches the `=` in `Some(n) = x`.

use super::operators::{Level, infix, level, unordered};
use super::{Empty, Parsed, Parser, finish, name};
use crate::ast::{
    BinaryOp, Bound, Expr, ExprId, ExprKind, Name, Numeral, NumeralKind, Run, Span, StringPart,
    UnaryOp,
};
use crate::code::Part;
use crate::error::{LateCheck, SyntaxError};
use crate::lex::{Kind, Token};
use crate::patterns::Taker;
use faun_diagnostics::syntax::conditions::{self, NestedIf};
use faun_diagnostics::syntax::expressions::{self, RangeEnd, SectionLambda};
use faun_diagnostics::syntax::literals::{self, Padding};

/// Builds a value as each part of an expression is read.
pub trait ExpressionParser: Sized {
    type Value;
    type Error;
    fn look(&self) -> Kind;
    /// # Errors
    /// Returns an error for an invalid operand, including its suffixes.
    fn operand(&mut self) -> Result<Self::Value, Self::Error>;
    /// # Errors
    /// Returns an error for an invalid `if` expression.
    fn conditional(&mut self) -> Result<Self::Value, Self::Error>;
    /// # Errors
    /// Returns an error for an invalid pattern or match.
    fn is_pattern(&mut self, left: Self::Value) -> Result<Self::Value, Self::Error>;
    /// Consume the operator and call [`Infix::right`] to read its right operand.
    /// This lets a short-circuit operator start a block before reading that operand.
    ///
    /// # Errors
    /// Returns an error for an invalid operation or operand.
    fn combine(&mut self, left: Self::Value, infix: Infix) -> Result<Self::Value, Self::Error>;
}

/// An operator and the precedence needed to parse its right operand.
#[derive(Debug)]
pub struct Infix {
    pub op: BinaryOp,
    precedence: Level,
}

impl Infix {
    /// # Errors
    /// Propagates any errors encountered while reading the right operand.
    #[inline]
    pub fn right<P: ExpressionParser>(self, p: &mut P) -> Result<P::Value, P::Error> {
        let value = p.operand()?;
        // Leave an adjacent & or + for the diagnostic about missing parentheses.
        match self.op {
            BinaryOp::Xor => operators(p, value, Some(Level::And)),
            BinaryOp::ShiftLeft | BinaryOp::ShiftRight => Ok(value),
            _ => operators(p, value, Some(self.precedence)),
        }
    }
}

/// Parse one expression. A condition or a branch needs parentheses around a nested `if`.
///
/// # Errors
/// Propagates any errors from the consumer.
#[inline]
pub fn expression<P: ExpressionParser>(p: &mut P, allow_if: bool) -> Result<P::Value, P::Error> {
    if allow_if && p.look() == Kind::KwIf {
        return p.conditional();
    }
    let left = p.operand()?;
    operators(p, left, None)
}

/// Reads the operators that follow a value. Most values have none.
#[inline]
fn operators<P: ExpressionParser>(
    p: &mut P,
    left: P::Value,
    looser: Option<Level>,
) -> Result<P::Value, P::Error> {
    match level(p.look()) {
        Some(_) => binary_from(p, left, looser),
        None => Ok(left),
    }
}

#[inline]
fn binary_from<P: ExpressionParser>(
    p: &mut P,
    mut left: P::Value,
    looser: Option<Level>,
) -> Result<P::Value, P::Error> {
    loop {
        if p.look() == Kind::KwIs && Some(Level::Is) > looser {
            left = p.is_pattern(left)?;
            continue;
        }
        let Some((op, precedence)) = infix(p.look()).filter(|&(_, level)| Some(level) > looser)
        else {
            return Ok(left);
        };
        left = p.combine(left, Infix { op, precedence })?;
    }
}

impl ExpressionParser for Parser<'_> {
    type Value = ExprId;
    type Error = SyntaxError;
    fn look(&self) -> Kind {
        self.peek()
    }
    fn operand(&mut self) -> Parsed<ExprId> {
        self.operand()
    }
    fn conditional(&mut self) -> Parsed<ExprId> {
        self.if_()
    }
    fn is_pattern(&mut self, left: ExprId) -> Parsed<ExprId> {
        self.is(left)
    }

    fn combine(&mut self, left: ExprId, infix: Infix) -> Parsed<ExprId> {
        let op = infix.op;
        self.wrap()?;
        self.bump();
        let right = self.nested(|p| infix.right(p))?;
        self.ordered(left, op, right)?;
        let span = self.tree[left].span.through(self.tree[right].span);
        Ok(self.add(span, ExprKind::Binary { op, left, right }))
    }
}

impl Parser<'_> {
    pub(super) fn expr(&mut self) -> Parsed<ExprId> {
        self.nested(|parser| match parser.peek() {
            Kind::KwReturn => Err(parser.unconditional_return()),
            _ => expression(parser, true),
        })
    }

    #[cold]
    fn unconditional_return(&self) -> SyntaxError {
        let before = self
            .at
            .checked_sub(1)
            .map(|before| self.tokens[before].kind);
        if before == Some(Kind::KwThen)
            && let Some(message) = self.unexpected().return_after_then()
        {
            return self.here(message);
        }
        // `f(x) -> return 1` needs no `return`, because a body's last value is its
        // result.
        let begins_body = matches!(before, Some(Kind::Arrow | Kind::LParen))
            || self.code().is_lambda_bar(self.at.saturating_sub(1))
            || matches!(before, Some(Kind::KwThen | Kind::KwElse)) && self.is_in_body_if();
        self.here(if self.breaks_line() || begins_body {
            conditions::return_of_last_value()
        } else {
            conditions::return_needs_condition()
        })
    }

    /// Whether the parser is inside the `if` of a line such as
    /// `f(x) -> if x then return 1`.
    fn is_in_body_if(&self) -> bool {
        self.unexpected().opener().is_none()
            && self.tokens[self.line..self.at]
                .windows(2)
                .any(|pair| pair[0].kind == Kind::Arrow && pair[1].kind == Kind::KwIf)
    }

    /// Rejects `left op right` if it needs parentheses, as `a ^ b & c` does.
    fn ordered(&self, left: ExprId, op: BinaryOp, right: ExprId) -> Parsed<()> {
        let Some(unordered) = unordered(&self.tree, left, op, right) else {
            return Ok(());
        };
        let second = self.token_after(self.tree[unordered.between()].span.end);
        Err(SyntaxError::late(
            LateCheck::Unordered,
            second.span(),
            unordered.message(&self.tree, self.source),
        ))
    }

    /// Parses `is` and its pattern or arms. A tighter operator after the pattern,
    /// as in `x is A + 1`, needs parentheses around the `is`.
    fn is(&mut self, value: ExprId) -> Parsed<ExprId> {
        self.wrap()?;
        self.bump();
        let written = self.nested(Self::operand)?;
        let start = self.tree[value].span;
        if let ExprKind::Arms(arms) = self.tree[written].kind {
            let span = start.through(self.tree[written].span);
            self.ends_test(span, ["x is (…)", "y"])?;
            return Ok(self.add(span, ExprKind::Match(value, arms)));
        }
        if let Some(arms) = self.arms_within(written) {
            let next = self.token_after(self.tree[arms].span.end);
            let after = Span {
                start: self.tree[arms].span.end,
                end: self.tree[written].span.end,
            };
            let message = conditions::arms_need_parentheses(
                next.text(self.source),
                self.short(start),
                self.short(after),
            );
            return Err(SyntaxError::late(
                LateCheck::ValueAsPattern,
                next.span(),
                message,
            ));
        }
        let next = self.current;
        let pattern = self.patterns().pattern(written)?;
        if next.kind == Kind::KwIs {
            return Err(SyntaxError::late(
                LateCheck::Unordered,
                next.span(),
                conditions::test_of_test(),
            ));
        }
        let span = start.through(self.tree[pattern].span());
        self.ends_test(span, ["x is pattern", "y"])?;
        Ok(self.add(span, ExprKind::Is(value, pattern)))
    }

    /// Returns the arms in `x is (A then 1).show()`, which needs parentheses
    /// around `x is (…)`.
    fn arms_within(&self, mut value: ExprId) -> Option<ExprId> {
        loop {
            value = match self.tree[value].kind {
                ExprKind::Arms(_) => return Some(value),
                ExprKind::Try(value)
                | ExprKind::Call(value, _)
                | ExprKind::Member(value, _)
                | ExprKind::Method {
                    receiver: value, ..
                } => value,
                _ => return None,
            }
        }
    }

    /// Rejects another `is` or a tighter operator after `x is A`. The error shows
    /// the code at `span`, or `placeholders`, such as `x is pattern`, if it is too
    /// long.
    fn ends_test(&self, span: Span, placeholders: [&str; 2]) -> Parsed<()> {
        let next = self.current;
        if level(next.kind) < Some(Level::Is) {
            return Ok(());
        }
        let operand = self.code().operand_from(self.at + 1).and_then(Part::shown);
        let sides = self.short(span).zip(operand).map(<[&str; 2]>::from);
        Err(SyntaxError::late(
            LateCheck::Unordered,
            next.span(),
            conditions::test_needs_parentheses(
                next.text(self.source),
                sides.unwrap_or(placeholders),
            ),
        ))
    }

    fn operand(&mut self) -> Parsed<ExprId> {
        match self.peek() {
            Kind::Minus => {
                let token = self.bump();
                let value = self.nested(Self::operand)?;
                Ok(self.negated(token, value))
            }
            Kind::Bang => {
                let token = self.bump();
                let value = self.nested(Self::operand)?;
                Ok(self.unary(UnaryOp::Not, token, value))
            }
            Kind::EqEq => self.equal(),
            _ => {
                let value = self.primary()?;
                self.postfix(value)
            }
        }
    }

    /// Applies the `-` in `-3..5` to the 3. The range was parsed first.
    fn negated(&mut self, token: Token, value: ExprId) -> ExprId {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Range {
                start: Some(start),
                end,
            } if !start.negative => self.add(
                token.span().through(span),
                ExprKind::Range {
                    start: Some(Bound {
                        negative: true,
                        ..start
                    }),
                    end,
                },
            ),
            _ => self.unary(UnaryOp::Negate, token, value),
        }
    }

    fn unary(&mut self, op: UnaryOp, token: Token, value: ExprId) -> ExprId {
        let span = token.span().through(self.tree[value].span);
        self.add(span, ExprKind::Unary(op, value))
    }

    fn postfix(&mut self, mut value: ExprId) -> Parsed<ExprId> {
        loop {
            if matches!(self.peek(), Kind::CallParen | Kind::Question | Kind::Dot) {
                self.wrap()?;
            }
            value = match self.peek() {
                Kind::CallParen => {
                    let arguments = self.arguments()?;
                    let span = self.tree[value].span.through(self.last_span());
                    self.add(span, ExprKind::Call(value, arguments))
                }
                Kind::Question => {
                    let question = self.bump();
                    let span = self.tree[value].span.through(question.span());
                    self.add(span, ExprKind::Try(value))
                }
                Kind::Dot => self.member(value)?,
                _ => return Ok(value),
            };
        }
    }

    fn equal(&mut self) -> Parsed<ExprId> {
        let equals = self.bump();
        let name = self.expect(Kind::Ident, "a name to compare with")?;
        Ok(self.add(
            equals.span().through(name.span()),
            ExprKind::Equal(Name(name.span())),
        ))
    }

    /// Parses what follows a `.`: `name`, `name(x)`, the record in
    /// `f.{a: 1, b: 2}`, or the second dot of `1..3`.
    fn member(&mut self, value: ExprId) -> Parsed<ExprId> {
        let before = self.tokens[self.at - 1].kind;
        self.bump();
        match self.peek() {
            Kind::LBrace => return self.build(value),
            Kind::Dot => return self.range(before, value),
            _ => {}
        }
        let member = self.any_name()?;
        if before == Kind::Number {
            self.not_an_exponent(value, member)?;
        }
        let name = name(member);
        let kind = if self.peek() == Kind::CallParen {
            ExprKind::Method {
                receiver: value,
                name,
                arguments: self.arguments()?,
            }
        } else {
            ExprKind::Member(value, name)
        };
        Ok(self.add(self.tree[value].span.through(self.last_span()), kind))
    }

    /// Rejects `1.e5`, which is read as the member `e5` of `1`.
    fn not_an_exponent(&self, value: ExprId, member: Token) -> Parsed<()> {
        let digits = member.text(self.source).strip_prefix(['e', 'E']);
        let is_exponent = digits
            .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()));
        let Expr { span, kind } = self.tree[value];
        if !is_exponent || !matches!(kind, ExprKind::Number(_)) || span.end + 1 != member.start {
            return Ok(());
        }
        let whole = span.text(self.source);
        let exponent = member.text(self.source);
        Err(SyntaxError::late(
            LateCheck::Literal,
            span.through(member.span()),
            literals::decimal_needs_fraction(whole, exponent),
        ))
    }

    fn build(&mut self, function: ExprId) -> Parsed<ExprId> {
        let record = self.record()?;
        let span = self.tree[function].span.through(self.tree[record].span);
        Ok(self.add(span, ExprKind::Build { function, record }))
    }

    /// Parses the rest of `1..3` after the first dot. The start can only be a
    /// whole number, a character or `_`.
    fn range(&mut self, before: Kind, value: ExprId) -> Parsed<ExprId> {
        let Expr { span, kind } = self.tree[value];
        let start = match (before, kind) {
            (Kind::Wild, ExprKind::Wild) => None,
            (Kind::Number | Kind::Char, ExprKind::Number(numeral)) => Some(Bound {
                numeral,
                negative: false,
            }),
            _ => {
                let first = span.text(self.source);
                let last = self.code().operand_from(self.at + 1).and_then(Part::shown);
                return Err(SyntaxError::new(
                    span,
                    expressions::range_of_values(RangeEnd::First { first, last }, false),
                ));
            }
        };
        self.bump();
        self.no_name_as_range_end(span)?;
        let end = self.range_end()?;
        Ok(self.add(
            span.through(self.last_span()),
            ExprKind::Range { start, end },
        ))
    }

    /// Rejects `0..n`, because a range is a pattern and its ends are fixed.
    /// `start` is the span of the `0`.
    fn no_name_as_range_end(&self, start: Span) -> Parsed<()> {
        if self.peek() != Kind::Ident {
            return Ok(());
        }
        let code = self.code();
        let Some(end) = code.operand_from(self.at) else {
            return Ok(());
        };
        // The token before the `0`. The list `[0..n]` gets its own suggestion.
        let before = self.at.saturating_sub(4);
        let is_listed =
            self.tokens[before].kind == Kind::LBracket && code.closing_of(before) == Some(end.end);
        // The arguments in `f(0..n) -> …` or `Some(0..n)` could be patterns.
        let is_value = match self.tokens[before].kind {
            Kind::Arrow | Kind::Eq => true,
            Kind::CallParen => {
                before > self.line + 1 && self.tokens[before - 1].kind != Kind::TypeIdent
            }
            _ => false,
        };
        let span = self.current.span();
        let span = if is_listed {
            let close = code.closing_of(before).unwrap_or(before);
            self.tokens[before]
                .span()
                .through(self.tokens[close].span())
        } else {
            span
        };
        let first = start.text(self.source);
        let Some(last) = end.shown() else {
            return Ok(());
        };
        Err(SyntaxError::new(
            span,
            expressions::range_of_values(RangeEnd::Last { first, last }, is_listed || is_value),
        ))
    }

    fn range_end(&mut self) -> Parsed<Option<Bound>> {
        if self.eat(Kind::Wild).is_some() {
            return Ok(None);
        }
        let negative = self.eat(Kind::Minus).is_some();
        if !matches!(self.peek(), Kind::Number | Kind::Char) {
            if !negative {
                self.note("`_`");
            }
            self.note("the range's last number");
            return Err(self.fail());
        }
        Ok(Some(Bound {
            numeral: numeral(self.bump()),
            negative,
        }))
    }

    pub(super) fn arguments(&mut self) -> Parsed<Run<ExprId>> {
        self.bump();
        let arguments = self
            .stacked(
                |s| &mut s.exprs,
                Empty::Allowed,
                |kind| matches!(kind, Kind::Bar | Kind::Dot) || kind.begins_expression(),
                "an expression",
                |parser| match parser.peek() {
                    Kind::Bar => parser.nested(Self::lambda),
                    Kind::Dot => parser.nested(Self::section),
                    _ => parser.expr(),
                },
            )?
            .0;
        self.expect(Kind::RParen, "`)`")?;
        Ok(arguments)
    }

    /// Parses `.trim().len()`, which is short for `|x| x.trim().len()`. The
    /// parameter's name in the tree is the dot, so it can't clash with another.
    fn section(&mut self) -> Parsed<ExprId> {
        let dot = self.current;
        if !self.begins_section() {
            return Err(SyntaxError::new(
                dot.span().through(self.tokens[self.at + 1].span()),
                expressions::section_by_position(self.tokens[self.at + 1].text(self.source)),
            ));
        }
        let body = self.members_of_dot()?;
        if level(self.peek()).is_some() {
            let operator = self.current;
            let whole = binary_from(self, body, None).ok();
            return Err(self.operator_after_section(operator, whole));
        }
        let span = dot.span().through(self.tree[body].span);
        Ok(self.add(span, ExprKind::Section(body)))
    }

    /// Whether the token is the dot of `.name` and not of a number such as `.5`.
    pub(super) fn begins_section(&self) -> bool {
        self.peek() == Kind::Dot
            && !matches!(self.tokens[self.at + 1].kind, Kind::Number | Kind::Decimal)
    }

    /// Parses the `.add(1)` of `{count: .add(1), *r}`.
    pub(super) fn section_of_field(&mut self) -> Parsed<ExprId> {
        let body = self.members_of_dot()?;
        if level(self.peek()).is_some() {
            let operator = self.current;
            let whole = binary_from(self, body, None).ok();
            let whole = whole.and_then(|whole| self.short(self.tree[whole].span));
            return Err(SyntaxError::new(
                operator.span(),
                expressions::field_section_with_operator(operator.text(self.source), whole),
            ));
        }
        Ok(body)
    }

    /// Parses `.trim().size()`, where a name whose text is the first dot stands
    /// for the value before it.
    fn members_of_dot(&mut self) -> Parsed<ExprId> {
        let dot = self.current.span();
        let receiver = self.add(dot, ExprKind::Name(Name(dot)));
        self.wrap()?;
        let member = self.member(receiver)?;
        self.postfix(member)
    }

    fn operator_after_section(&self, operator: Token, whole: Option<ExprId>) -> SyntaxError {
        let lambda = whole.and_then(|whole| self.section_lambda(whole));
        SyntaxError::new(
            operator.span(),
            expressions::section_with_operator(operator.text(self.source), lambda),
        )
    }

    fn section_lambda(&self, whole: ExprId) -> Option<SectionLambda<'_>> {
        let section = self.short(self.tree[whole].span)?;
        let used = |name: &&str| {
            section
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|word| word == *name)
        };
        let parameter = ["x", "it", "value"]
            .into_iter()
            .find(|name| !used(name))
            .unwrap_or("parameter");
        Some(SectionLambda { parameter, section })
    }

    /// Parses `|a, b| a + b`. A parameter can't contain `|` without parentheses,
    /// since a `|` ends the parameters.
    pub(super) fn lambda(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let parameters = self
            .stacked(
                |s| &mut s.exprs,
                Empty::Rejected,
                Kind::begins_expression,
                "a pattern",
                Self::lambda_parameter,
            )?
            .0;
        self.expect(Kind::Bar, "`|`")?;
        let body = self.expr()?;
        let patterns = self.patterns().parameters(Taker::Lambda, parameters)?;
        let span = open.span().through(self.tree[body].span);
        Ok(self.add(span, ExprKind::Lambda(patterns, body)))
    }

    /// Parses `x`, or `all is Some(n)`, which names the whole argument too.
    fn lambda_parameter(&mut self) -> Parsed<ExprId> {
        let parameter = self.operand()?;
        if self.peek() == Kind::KwIs {
            return self.is(parameter);
        }
        Ok(parameter)
    }

    fn primary(&mut self) -> Parsed<ExprId> {
        match self.peek() {
            Kind::Wild => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Wild))
            }
            Kind::Ident | Kind::TypeIdent | Kind::EffectIdent => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Name(name(token))))
            }
            Kind::Number | Kind::Char | Kind::Decimal => {
                let token = self.bump();
                Ok(self.atom(token, ExprKind::Number(numeral(token))))
            }
            Kind::StrStart => self.string(),
            Kind::KwIf => Err(self.misplaced_if(NestedIf::Operand)),
            Kind::LParen => self.parenthesized(),
            Kind::LBracket => self.list(),
            Kind::LBrace => self.record(),
            _ => {
                self.note("an expression");
                Err(self.fail())
            }
        }
    }

    fn string(&mut self) -> Parsed<ExprId> {
        let open = self.bump();
        let mark = self.stacks.parts.len();
        loop {
            match self.peek() {
                Kind::StrText => {
                    let text = self.bump().span();
                    self.stacks.parts.push(StringPart::Text(text));
                }
                Kind::InterpolationStart => {
                    self.bump();
                    let value = self.expr()?;
                    self.stacks.parts.push(StringPart::Interpolation(value));
                    if self.peek() == Kind::Colon {
                        return Err(self.interpolation_width(value));
                    }
                    self.expect(Kind::InterpolationEnd, "`}`")?;
                }
                _ => break,
            }
        }
        let close = self.expect(Kind::StrEnd, "the string's closing quote")?;
        let parts = finish(&mut self.tree, &mut self.stacks.parts, mark);
        Ok(self.add(open.span().through(close.span()), ExprKind::String(parts)))
    }

    /// Returns the error for `${value:>7}`, which pads the text in other
    /// languages. It suggests `"${value}".pad_start(7)`.
    fn interpolation_width(&self, value: ExprId) -> SyntaxError {
        let [align, width] =
            [1, 2].map(|ahead| self.tokens[(self.at + ahead).min(self.tokens.len() - 1)]);
        let method = match align.kind {
            Kind::Lt => Some("pad_end"),
            Kind::Gt => Some("pad_start"),
            _ => None,
        };
        let padding = method.map(|method| Padding {
            value: self.tree[value].span.text(self.source),
            method,
            width: (width.kind == Kind::Number).then(|| width.text(self.source)),
        });
        self.here(literals::interpolation_with_width(padding))
    }

    fn token_after(&self, offset: u32) -> Token {
        let at = self.tokens.partition_point(|token| token.end <= offset);
        self.tokens[at.min(self.tokens.len() - 1)]
    }
}

const fn numeral(token: Token) -> Numeral {
    Numeral {
        span: token.span(),
        kind: match token.kind {
            Kind::Char => NumeralKind::Character,
            Kind::Decimal => NumeralKind::Decimal,
            _ => NumeralKind::Number,
        },
    }
}
