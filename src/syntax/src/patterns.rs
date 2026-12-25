//! Reads an expression as the pattern it spells.
//!
//! A pattern is written as the expression that would build what it matches,
//! and `Some(n)` in `Some(n) = x` is read before the `=` that makes it a
//! pattern. So the parser reads every pattern as an expression, and once it
//! knows the expression's role, asks here for the pattern. `Some(n)` gives a
//! constructor's pattern that binds `n`, and `n + 1` an error, since it
//! matches nothing.
//!
//! The expression stays in the tree, where nothing refers to it.

use super::ast::{
    BinaryOp, Bound, Expr, ExprId, ExprKind, Field, Name, NumeralKind, Pattern, PatternField,
    PatternId, Run, Span, Statement, StringPart, Tree, UnaryOp,
};
use super::error::{LateCheck, SyntaxError};
use super::lines::Written;
use super::literal;
use super::nearby::short;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::definitions;
use faun_diagnostics::syntax::patterns as errors;
use num_bigint::BigInt;

type Converted<T> = Result<T, SyntaxError>;

/// Adds to `tree` the patterns that its expressions spell.
pub(crate) struct Patterns<'a> {
    pub(crate) tree: &'a mut Tree,
    pub(crate) source: &'a str,
}

impl Patterns<'_> {
    /// The parameters of the clause `clause`, or of a lambda where it is
    /// `None`.
    ///
    /// Only an effect or a lambda may take a callback named with `!`, since
    /// calling the callback is an effect. Such a parameter is a whole
    /// parameter, never part of a pattern.
    pub(crate) fn parameters(
        &mut self,
        clause: Option<Name>,
        exprs: Run<ExprId>,
    ) -> Converted<Run<PatternId>> {
        self.each(exprs, |patterns, expr| {
            let Expr { span, kind } = patterns.tree[expr];
            let source = patterns.source;
            let ExprKind::Name(name) = kind else {
                return patterns.pattern(expr);
            };
            if !name.is_effect(source) {
                return patterns.pattern(expr);
            }
            if let Some(clause) = clause.filter(|clause| !clause.is_effect(source)) {
                return Err(SyntaxError::late(
                    LateCheck::ClauseHead,
                    span,
                    definitions::effect_passed_to_pure(clause.text(source), name.text(source)),
                ));
            }
            Ok(patterns.tree.add_pattern(Pattern::Bind(name)))
        })
    }

    /// A block's lines, with what each binds as a pattern.
    pub(crate) fn statements(&mut self, lines: &[Written]) -> Converted<Run<Statement>> {
        let statements = self.tree.reserve(lines.len());
        for (at, &line) in lines.iter().enumerate() {
            let statement = self.statement(line)?;
            self.tree.set(statements, at, statement);
        }
        Ok(statements)
    }

    fn statement(&mut self, line: Written) -> Converted<Statement> {
        Ok(match line {
            Written::Value(value) => Statement::Value(value),
            Written::Binding { pattern, value } => {
                self.no_field_bound(pattern, value)?;
                Statement::Binding {
                    pattern: self.pattern(pattern)?,
                    value,
                }
            }
            Written::Else {
                span,
                condition,
                early_return,
            } => Statement::Else {
                span,
                condition,
                early_return,
            },
            Written::If {
                span,
                condition,
                early_return,
            } => Statement::If {
                span,
                condition,
                early_return,
            },
        })
    }

    /// Rejects `record.field = value`, which changes a field in other
    /// languages.
    fn no_field_bound(&self, bound: ExprId, value: ExprId) -> Converted<()> {
        let mut record = bound;
        while let ExprKind::Member(inner, field) = self.tree[record].kind
            && !field.is_capitalised(self.source)
        {
            record = inner;
        }
        let is_changed = record != bound
            && matches!(self.tree[record].kind, ExprKind::Name(name) if !name.is_capitalised(self.source));
        if !is_changed {
            return Ok(());
        }
        let [record, span, value] = [record, bound, value].map(|expr| self.tree[expr].span);
        let path = Span {
            start: record.end + 1,
            end: span.end,
        };
        Err(SyntaxError::late(
            LateCheck::ValueAsPattern,
            span,
            blocks::field_bound_again(
                record.text(self.source),
                path.text(self.source),
                short(value, self.source),
            ),
        ))
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each expression that spells a pattern"
    )]
    pub(crate) fn pattern(&mut self, expr: ExprId) -> Converted<PatternId> {
        let Expr { span, kind } = self.tree[expr];
        let pattern = match kind {
            ExprKind::Wild => Pattern::Wild(span),
            ExprKind::Equal(name) => Pattern::Equal { span, name },
            ExprKind::Name(name) if name.is_capitalised(self.source) => {
                self.constructor(expr, None, name, Run::empty())?
            }
            ExprKind::Name(name) if !name.is_effect(self.source) => Pattern::Bind(name),
            ExprKind::Number(numeral) if numeral.kind != NumeralKind::Decimal => Pattern::Number {
                span,
                numeral,
                negative: false,
            },
            ExprKind::Unary(UnaryOp::Negate, value) => match self.tree[value].kind {
                ExprKind::Number(numeral) if numeral.kind != NumeralKind::Decimal => {
                    Pattern::Number {
                        span,
                        numeral,
                        negative: true,
                    }
                }
                _ => return Err(self.not_a_pattern(expr)),
            },
            ExprKind::Range { start, end } => self.range(span, start, end)?,
            ExprKind::String(parts) => Pattern::String {
                span,
                parts: self.texts(parts)?,
            },
            ExprKind::List(elements, rest) => Pattern::List {
                span,
                elements: self.patterns(elements)?,
                rest: rest.map(|rest| self.pattern(rest)).transpose()?,
            },
            ExprKind::Ending(front, last) => {
                self.no_second_star(last)?;
                Pattern::Ending {
                    span,
                    front: self.pattern(front)?,
                    last: self.patterns(last)?,
                }
            }
            ExprKind::Record(fields) => Pattern::Record {
                span,
                fields: self.fields(fields)?,
                open: false,
            },
            ExprKind::Update(fields, rest) => {
                self.no_named_rest(span, rest)?;
                Pattern::Record {
                    span,
                    fields: self.fields(fields)?,
                    open: true,
                }
            }
            ExprKind::Paren(inner) => Pattern::Paren {
                span,
                pattern: self.pattern(inner)?,
            },
            ExprKind::Tuple(members) => Pattern::Tuple {
                span,
                members: self.patterns(members)?,
            },
            ExprKind::Call(callee, fields) if !fields.is_empty() => match self.tree[callee].kind {
                ExprKind::Name(name) => self.constructor(expr, None, name, fields)?,
                _ => return Err(self.not_a_pattern(expr)),
            },
            ExprKind::Member(ty, name) => self.constructor(expr, Some(ty), name, Run::empty())?,
            ExprKind::Method {
                receiver: ty,
                name,
                arguments: fields,
            } if !fields.is_empty() => self.constructor(expr, Some(ty), name, fields)?,
            ExprKind::Is(value, pattern) => Pattern::As {
                span,
                name: self.whole_name(value)?,
                pattern,
            },
            ExprKind::Binary {
                op: BinaryOp::Or,
                left,
                right,
            } => Pattern::Or {
                span,
                alternatives: self.alternatives([left, right])?,
            },
            _ => return Err(self.not_a_pattern(expr)),
        };
        Ok(self.tree.add_pattern(pattern))
    }

    fn patterns(&mut self, exprs: Run<ExprId>) -> Converted<Run<PatternId>> {
        self.each(exprs, Self::pattern)
    }

    fn each(
        &mut self,
        exprs: Run<ExprId>,
        mut convert: impl FnMut(&mut Self, ExprId) -> Converted<PatternId>,
    ) -> Converted<Run<PatternId>> {
        let patterns = self.tree.reserve(exprs.len());
        for at in 0..exprs.len() {
            let pattern = convert(self, self.tree.get(exprs, at))?;
            self.tree.set(patterns, at, pattern);
        }
        Ok(patterns)
    }

    /// The pattern `expr`, which is `name(fields)` or `ty.name(fields)`, or
    /// either with no parentheses.
    fn constructor(
        &mut self,
        expr: ExprId,
        ty: Option<ExprId>,
        name: Name,
        fields: Run<ExprId>,
    ) -> Converted<Pattern> {
        let qualifier = match ty.map(|ty| self.tree[ty].kind) {
            None => None,
            Some(ExprKind::Name(ty)) if ty.is_capitalised(self.source) => Some(ty),
            Some(_) => return Err(self.not_a_pattern(expr)),
        };
        if !name.is_capitalised(self.source) {
            return Err(self.not_a_pattern(expr));
        }
        Ok(Pattern::Constructor {
            span: self.tree[expr].span,
            qualifier,
            name,
            fields: self.patterns(fields)?,
        })
    }

    fn range(&self, span: Span, start: Option<Bound>, end: Option<Bound>) -> Converted<Pattern> {
        let useless = |message| Err(SyntaxError::late(LateCheck::UselessRange, span, message));
        match (start, end) {
            (None, None) => return useless(errors::range_without_ends()),
            (Some(low), Some(high)) if self.is_reversed(low, high) => {
                let [low, high] = [low, high].map(|bound| {
                    let sign = if bound.negative { "-" } else { "" };
                    format!("{sign}{}", bound.numeral.text(self.source))
                });
                return useless(errors::reversed_range(&low, &high));
            }
            _ => {}
        }
        Ok(Pattern::Range { span, start, end })
    }

    /// A malformed end is reported when literals are validated.
    fn is_reversed(&self, low: Bound, high: Bound) -> bool {
        let value = |bound: Bound| {
            let magnitude = BigInt::from(literal::magnitude(bound.numeral, self.source).ok()?);
            Some(if bound.negative {
                -magnitude
            } else {
                magnitude
            })
        };
        value(low)
            .zip(value(high))
            .is_some_and(|(low, high)| low > high)
    }

    fn texts(&mut self, parts: Run<StringPart>) -> Converted<Run<Span>> {
        let texts = self.tree.reserve(parts.len());
        for at in 0..parts.len() {
            match self.tree.get(parts, at) {
                StringPart::Text(text) => self.tree.set(texts, at, text),
                StringPart::Interpolation(value) => {
                    return Err(value_in_pattern(
                        self.tree[value].span,
                        errors::interpolation_in_pattern(),
                    ));
                }
            }
        }
        Ok(texts)
    }

    fn no_second_star(&self, last: Run<ExprId>) -> Converted<()> {
        let second = self.tree[last]
            .iter()
            .map(|&element| self.tree[element])
            .find(|element| matches!(element.kind, ExprKind::Spread(_)));
        second.map_or(Ok(()), |second| {
            Err(value_in_pattern(
                second.span,
                errors::second_star_in_pattern(),
            ))
        })
    }

    /// Rejects `{x, *r}`: only a `*` alone stands for a record's other fields.
    fn no_named_rest(&self, record: Span, rest: ExprId) -> Converted<()> {
        let Expr { span: rest, kind } = self.tree[rest];
        if matches!(kind, ExprKind::Wild) {
            return Ok(());
        }
        let unnamed = short(record, self.source).map(|_| {
            let before = Span {
                end: rest.start,
                ..record
            };
            let after = Span {
                start: rest.end,
                ..record
            };
            [before, after].map(|part| part.text(self.source)).concat()
        });
        Err(value_in_pattern(
            rest,
            errors::named_record_rest(unnamed.as_deref()),
        ))
    }

    fn fields(&mut self, fields: Run<Field>) -> Converted<Run<PatternField>> {
        self.no_nested_field(fields)?;
        self.no_wild_field(fields)?;
        let patterns = self.tree.reserve(fields.len());
        for at in 0..fields.len() {
            let Field { path, value } = self.tree.get(fields, at);
            let name = self.tree.get(path, 0);
            let pattern = self.pattern(value)?;
            self.tree.set(patterns, at, PatternField { name, pattern });
        }
        Ok(patterns)
    }

    /// Rejects `{a.b: x}`, whose path only an update has.
    fn no_nested_field(&self, fields: Run<Field>) -> Converted<()> {
        let nested = self.tree[fields].iter().find(|field| field.path.len() != 1);
        let Some(&Field { path, value }) = nested else {
            return Ok(());
        };
        let path = &self.tree[path];
        let names: Vec<&str> = path.iter().map(|name| name.text(self.source)).collect();
        let value = short(self.tree[value].span, self.source);
        let last = path.last().expect("a field has a name");
        Err(value_in_pattern(
            path[0].0.through(last.0),
            errors::nested_field_in_pattern(&names, value),
        ))
    }

    /// Rejects `{_: x}`, which only a builder's record has.
    fn no_wild_field(&self, fields: Run<Field>) -> Converted<()> {
        let wild = self.tree[fields]
            .iter()
            .map(|field| self.tree.get(field.path, 0))
            .find(|name| name.text(self.source) == "_");
        wild.map_or(Ok(()), |wild| {
            Err(value_in_pattern(wild.0, errors::wild_field_in_pattern()))
        })
    }

    /// The name before an `is` in a pattern, which binds the whole value.
    fn whole_name(&self, value: ExprId) -> Converted<Name> {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Name(name) if !name.is_capitalised(self.source) => Ok(name),
            _ => Err(value_in_pattern(span, errors::is_needs_name())),
        }
    }

    /// `A | B | C` is `A | B` or `C`, and one pattern of three alternatives.
    fn alternatives(&mut self, sides: [ExprId; 2]) -> Converted<Run<PatternId>> {
        let mut alternatives = Vec::new();
        for side in sides {
            let side = self.pattern(side)?;
            match self.tree[side] {
                Pattern::Or {
                    alternatives: more, ..
                } => alternatives.extend_from_slice(&self.tree[more]),
                _ => alternatives.push(side),
            }
        }
        Ok(self.tree.run(&alternatives))
    }

    fn not_a_pattern(&self, expr: ExprId) -> SyntaxError {
        let Expr { span, kind } = self.tree[expr];
        let text = span.text(self.source);
        let message = match kind {
            ExprKind::Number(_) => errors::decimal_as_pattern(text),
            ExprKind::Call(_, arguments)
                if arguments.is_empty() && text.starts_with(char::is_uppercase) =>
            {
                errors::empty_call_as_pattern(text)
            }
            _ => errors::value_as_pattern(text),
        };
        value_in_pattern(span, message)
    }
}

fn value_in_pattern(span: Span, message: Message) -> SyntaxError {
    SyntaxError::late(LateCheck::ValueAsPattern, span, message)
}
