//! Reads an expression as the pattern it spells.
//!
//! Most patterns are written as the expression that would build what they
//! match, and `Some(n)` in `Some(n) = x` is read before the `=` that makes it
//! a pattern. So the parser reads every pattern as an expression, with a few
//! forms that only a pattern may have (`_`, `==name`, `1..9`), and asks here
//! for the pattern once it knows the expression's role. `Some(n)` gives a
//! constructor's pattern that binds `n`. `n + 1` is an error: a pattern takes
//! a value apart or compares it, and never computes.
//!
//! The expression stays in the tree, where nothing refers to it.

use super::ast::{
    BinaryOp, Bound, Expr, ExprId, ExprKind, Field, Name, NumeralKind, Pattern, PatternField,
    PatternId, Pooled, Run, Span, Statement, StringPart, Tree, UnaryOp,
};
use super::error::{LateCheck, SyntaxError};
use super::literal;
use super::nearby::short;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::blocks;
use faun_diagnostics::syntax::definitions;
use faun_diagnostics::syntax::foreign;
use faun_diagnostics::syntax::patterns as errors;
use num_bigint::BigInt;

type Converted<T> = Result<T, SyntaxError>;

/// A block's line as read. What a binding binds stays an expression until the
/// whole block is read.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Written {
    Value(ExprId),
    Binding {
        pattern: ExprId,
        value: ExprId,
    },
    Else {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
    If {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
}

impl Written {
    pub(crate) fn span(self, tree: &Tree) -> Span {
        match self {
            Self::Value(value) => tree[value].span,
            Self::Binding { pattern, value } => tree[pattern].span.through(tree[value].span),
            Self::Else { span, .. } | Self::If { span, .. } => span,
        }
    }
}

/// What takes parameters.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Taker {
    Clause(Name),
    Lambda,
}

/// Adds to `tree` the patterns that its expressions spell.
pub(crate) struct Patterns<'a> {
    pub(crate) tree: &'a mut Tree,
    pub(crate) source: &'a str,
}

impl Patterns<'_> {
    /// Only an effect or a lambda may take a callback named with `!`, since
    /// calling the callback is an effect. Such a parameter is a whole
    /// parameter, never part of a pattern.
    pub(crate) fn parameters(
        &mut self,
        taker: Taker,
        exprs: Run<ExprId>,
    ) -> Converted<Run<PatternId>> {
        self.each(exprs, |patterns, expr| {
            let Expr { span, kind } = patterns.tree[expr];
            let source = patterns.source;
            match (kind, taker) {
                (ExprKind::Name(name), Taker::Clause(clause))
                    if name.is_effect(source) && !clause.is_effect(source) =>
                {
                    let [clause, name] = [clause, name].map(|name| name.text(source));
                    Err(SyntaxError::late(
                        LateCheck::ClauseHead,
                        span,
                        definitions::effect_passed_to_pure(clause, name),
                    ))
                }
                (ExprKind::Name(name), _) if name.is_effect(source) => {
                    Ok(patterns.tree.add_pattern(Pattern::Bind(name)))
                }
                _ => patterns.pattern(expr),
            }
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
        let mut first_field = None;
        while let ExprKind::Member(inner, field) = self.tree[record].kind
            && !field.is_capitalised(self.source)
        {
            record = inner;
            first_field = Some(field);
        }
        let (Some(first), ExprKind::Name(record)) = (first_field, self.tree[record].kind) else {
            return Ok(());
        };
        if record.is_capitalised(self.source) {
            return Ok(());
        }
        let span = self.tree[bound].span;
        let path = first.0.through(span);
        let value = self.tree[value].span;
        Err(value_in_pattern(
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
            ExprKind::Name(name) if self.is_bindable(name) => Pattern::Bind(name),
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
            ExprKind::List(elements, rest) => {
                if rest.is_none() {
                    self.no_bar_before_rest(span, elements)?;
                }
                Pattern::List {
                    span,
                    elements: self.patterns(elements)?,
                    rest: rest.map(|rest| self.pattern(rest)).transpose()?,
                }
            }
            ExprKind::Ending(front, last) => Pattern::Ending {
                span,
                front: self.pattern(front)?,
                last: self.each(last, Self::ending_element)?,
            },
            ExprKind::Record(fields) => Pattern::Record {
                span,
                fields: self.fields(fields)?,
                open: false,
            },
            ExprKind::Update(fields, rest) => {
                let fields = self.fields(fields)?;
                self.no_named_rest(span, rest)?;
                Pattern::Record {
                    span,
                    fields,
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
                op: BinaryOp::Or, ..
            } => Pattern::Or {
                span,
                alternatives: self.alternatives(expr)?,
            },
            _ => return Err(self.not_a_pattern(expr)),
        };
        Ok(self.tree.add_pattern(pattern))
    }

    fn patterns(&mut self, exprs: Run<ExprId>) -> Converted<Run<PatternId>> {
        self.each(exprs, Self::pattern)
    }

    /// Converts each of `written`, in order, into a run of its own.
    fn each<T: Pooled, U: Pooled + Default>(
        &mut self,
        written: Run<T>,
        mut convert: impl FnMut(&mut Self, T) -> Converted<U>,
    ) -> Converted<Run<U>> {
        let converted = self.tree.reserve(written.len());
        for at in 0..written.len() {
            let one = convert(self, self.tree.get(written, at))?;
            self.tree.set(converted, at, one);
        }
        Ok(converted)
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
        self.each(parts, |patterns, part| match part {
            StringPart::Text(text) => Ok(text),
            StringPart::Interpolation(value) => Err(value_in_pattern(
                patterns.tree[value].span,
                errors::interpolation_in_pattern(),
            )),
        })
    }

    /// Rejects `[x | rest]`, whose `rest` its left side does not bind.
    fn no_bar_before_rest(&self, list: Span, elements: Run<ExprId>) -> Converted<()> {
        let Some(&ending) = self.tree[elements].last() else {
            return Ok(());
        };
        let Expr { span, kind } = self.tree[ending];
        let ExprKind::Binary {
            op: BinaryOp::Or,
            left,
            right,
        } = kind
        else {
            return Ok(());
        };
        let sides = [left, right].map(|side| self.tree[side].kind);
        let [ExprKind::Name(first), ExprKind::Name(rest)] = sides else {
            return Ok(());
        };
        if [first, rest].map(|name| name.is_capitalised(self.source)) != [false; 2]
            || first.text(self.source) == rest.text(self.source)
        {
            return Ok(());
        }
        let before = Span {
            end: first.0.end,
            ..list
        };
        let [before, rest] = [before, rest.0].map(|part| part.text(self.source));
        Err(value_in_pattern(
            span,
            foreign::list_rest_with_bar(&format!("{before}, *{rest}]")),
        ))
    }

    /// An element after a list's `*front`, which copies no list of its own.
    fn ending_element(&mut self, element: ExprId) -> Converted<PatternId> {
        let Expr { span, kind } = self.tree[element];
        if matches!(kind, ExprKind::Spread(_)) {
            return Err(value_in_pattern(span, errors::second_star_in_pattern()));
        }
        self.pattern(element)
    }

    /// Rejects `{x, *r}`: nothing binds a record's other fields. `*` and `*_`
    /// ignore them.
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
        self.each(fields, |patterns, field| {
            Ok(PatternField {
                name: patterns.field_name(field)?,
                pattern: patterns.pattern(field.value)?,
            })
        })
    }

    /// The name of a pattern's field. A path, `a.b`, is only an update's, and
    /// `_` only a builder's.
    fn field_name(&self, Field { path, value }: Field) -> Converted<Name> {
        let path = &self.tree[path];
        let &[name] = path else {
            let names: Vec<&str> = path.iter().map(|name| name.text(self.source)).collect();
            let value = short(self.tree[value].span, self.source);
            let last = path.last().expect("a field has a name");
            return Err(value_in_pattern(
                path[0].0.through(last.0),
                errors::nested_field_in_pattern(&names, value),
            ));
        };
        if name.text(self.source) == "_" {
            return Err(value_in_pattern(name.0, errors::wild_field_in_pattern()));
        }
        Ok(name)
    }

    /// The name before an `is` in a pattern, which binds the whole value.
    fn whole_name(&self, value: ExprId) -> Converted<Name> {
        let Expr { span, kind } = self.tree[value];
        match kind {
            ExprKind::Name(name) if self.is_bindable(name) => Ok(name),
            ExprKind::Name(name) if name.is_effect(self.source) => Err(self.not_a_pattern(value)),
            _ => Err(value_in_pattern(span, errors::is_needs_name())),
        }
    }

    /// Whether a pattern may bind `name`, which is no constructor's and no
    /// effect's.
    fn is_bindable(&self, name: Name) -> bool {
        !name.is_capitalised(self.source) && !name.is_effect(self.source)
    }

    /// `A | B | C` is read as `(A | B) | C`, and is one pattern of three
    /// alternatives. Those in parentheses stay a pattern of their own.
    fn alternatives(&mut self, expr: ExprId) -> Converted<Run<PatternId>> {
        let mut alternatives = Vec::new();
        for side in self.tree.alternatives(expr) {
            alternatives.push(self.pattern(side)?);
        }
        Ok(self.tree.run(&alternatives))
    }

    fn not_a_pattern(&self, expr: ExprId) -> SyntaxError {
        let Expr { span, kind } = self.tree[expr];
        let text = span.text(self.source);
        let is_empty_call = match kind {
            ExprKind::Call(_, arguments) | ExprKind::Method { arguments, .. } => {
                arguments.is_empty() && self.tree.constructor(expr, self.source).is_some()
            }
            _ => false,
        };
        value_in_pattern(
            span,
            if is_empty_call {
                errors::empty_call_as_pattern(text)
            } else if self.is_decimal(expr) {
                errors::decimal_as_pattern(text)
            } else {
                errors::value_as_pattern(text)
            },
        )
    }

    fn is_decimal(&self, expr: ExprId) -> bool {
        match self.tree[expr].kind {
            ExprKind::Number(numeral) => numeral.kind == NumeralKind::Decimal,
            ExprKind::Unary(UnaryOp::Negate, value) => self.is_decimal(value),
            _ => false,
        }
    }
}

fn value_in_pattern(span: Span, message: Message) -> SyntaxError {
    SyntaxError::late(LateCheck::ValueAsPattern, span, message)
}
