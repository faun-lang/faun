//! Rejects an expression that the grammar reads where it cannot stand.
//!
//! What an expression is for shows only after it, or around it, so the
//! grammar reads more than the language has. Once a tree is whole, one walk
//! over it holds these rules:
//!
//! - **A pattern's form is no value.** `_`, `==name`, `1..3` and a `*` alone
//!   are in the tree only because a pattern is read as an expression.
//! - **A step is not skipped unseen.** `f(x)?`, `f!(x)` and a `return` may not
//!   be on the right of `&` or `|`, or in a guard. A branch of an `if` or an
//!   arm may have one, since a reader sees there that it is chosen.
//! - **A `return` leaves a line,** never an expression inside one: a block may
//!   return early only where it is itself the whole value of a line or a body.
//! - **Arms belong to an `is`.** `(A then 1)` alone has no value to match.
//! - **Alternatives are grouped.** `x is A | B` reads `B` as a condition, and
//!   `|A(n) | B(n, _)| n` reads it as the lambda's body.
//!
//! One error is reported, the first the walk meets: what is wrong with a form
//! comes before what is wrong inside it, and then the order is the one
//! written, but for a type's examples, which come after its methods. A line
//! whose value nothing reads is reported apart, by [`discarded_values`], since
//! most follow from an error in a name or a type.

use super::ast::{
    BinaryOp, Bound, Clause, Expr, ExprId, ExprKind, Item, MethodItem, Name, NumeralKind, Results,
    Run, Span, Statement, Tree,
};
use super::discarded::{Discard, discarded};
use super::error::{LateCheck, SyntaxError};
use super::literal;
use super::nearby::short;
use super::ungrouped::Ungrouped;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::conditions::{self, Skipped, Test};
use faun_diagnostics::syntax::patterns as pattern_errors;

/// Whether an expression is the whole value of a line or a body, as the
/// branches of one that is are too. Only there may a block return early.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Extent {
    Whole,
    Inner,
}

/// Where an expression stands, which decides what it may be.
#[derive(Clone, Copy, Debug)]
struct Place {
    extent: Extent,
    /// The outermost reason that a step here might be skipped.
    skipped: Option<Skipped>,
}

impl Place {
    /// The body of a clause or a lambda, whose steps are its own: they are
    /// taken where it is called.
    const BODY: Self = Self {
        extent: Extent::Whole,
        skipped: None,
    };

    const fn whole(self) -> Self {
        Self {
            extent: Extent::Whole,
            ..self
        }
    }

    const fn inner(self) -> Self {
        Self {
            extent: Extent::Inner,
            ..self
        }
    }

    fn skippable(self, reason: Skipped) -> Self {
        Self {
            extent: Extent::Inner,
            skipped: self.skipped.or(Some(reason)),
        }
    }

    /// The error for a `return` here, `inside` where it is inside another
    /// expression.
    fn refuses_return(self, inside: fn() -> Message) -> Option<Message> {
        match (self.skipped, self.extent) {
            (Some(Skipped::ClauseGuard | Skipped::ArmGuard), _) => {
                Some(conditions::guard_returns())
            }
            (Some(Skipped::RightSide), _) | (None, Extent::Inner) => Some(inside()),
            (None, Extent::Whole) => None,
        }
    }
}

type Checked = Result<(), SyntaxError>;

/// Checks the expressions of every clause and example in `items`.
pub(crate) fn validate(items: &[Item], tree: &Tree, source: &str) -> Checked {
    let walk = Walk { tree, source };
    items.iter().try_for_each(|item| match item {
        Item::Clause(clause) | Item::Expect(clause) => walk.clause(clause),
        Item::Data(data) => walk.methods(&tree[data.methods]),
        Item::Header(_)
        | Item::Import(_)
        | Item::Exports(_)
        | Item::Alias(_)
        | Item::Constraints(_)
        | Item::Signature(_)
        | Item::Error(_) => Ok(()),
    })
}

/// Whether `expr` takes a step, which no guard may. A lambda's steps are its
/// own, taken where it is called.
pub(crate) fn takes_step(tree: &Tree, expr: ExprId, source: &str) -> bool {
    if matches!(tree[expr].kind, ExprKind::Lambda(..) | ExprKind::Section(_)) {
        return false;
    }
    let within = |inner| {
        if takes_step(tree, inner, source) {
            Err(())
        } else {
            Ok(())
        }
    };
    Walk { tree, source }.step(expr).is_some() || tree.try_for_each_child(expr, within).is_err()
}

/// The lines of the tree's blocks whose values nothing reads, in source order.
pub(crate) fn discarded_values(tree: &Tree, source: &str) -> Vec<Discard> {
    let mut discards: Vec<_> = tree
        .blocks()
        // The last line's value is the block's.
        .filter_map(|lines| tree[lines].split_last())
        .flat_map(|(_, before)| before)
        .filter_map(|&line| match line {
            Statement::Value(value) if !tree.may_stand_alone(value, source) => {
                Some(discarded(tree, value, source))
            }
            _ => None,
        })
        .collect();
    discards.sort_by_key(|discard| discard.error.span);
    discards
}

#[derive(Clone, Copy)]
struct Walk<'a> {
    tree: &'a Tree,
    source: &'a str,
}

impl<'a> Walk<'a> {
    /// Errors in a type's examples are reported after those in its methods.
    fn methods(self, methods: &[MethodItem]) -> Checked {
        let clauses = methods.iter().filter_map(|method| match method {
            MethodItem::Clause(clause) => Some(clause),
            _ => None,
        });
        let examples = methods.iter().filter_map(|method| match method {
            MethodItem::Expect(example) => Some(example),
            _ => None,
        });
        clauses
            .chain(examples)
            .try_for_each(|clause| self.clause(clause))
    }

    fn clause(self, clause: &Clause) -> Checked {
        self.results(clause.results, Skipped::ClauseGuard, Place::BODY)
    }

    /// `guard` says whose guards these are. The parser gives only an arm a
    /// `return` as its result.
    fn results(self, results: Results, guard: Skipped, place: Place) -> Checked {
        for branch in self.tree.branches(results) {
            if let Some(condition) = branch.guard {
                self.expression(condition, place.skippable(guard))?;
            }
            if matches!(self.tree[branch.result].kind, ExprKind::Return(_)) {
                self.returned(
                    branch.result,
                    place,
                    conditions::arm_returns_inside_expression,
                )?;
            } else {
                self.expression(branch.result, place)?;
            }
        }
        Ok(())
    }

    fn lines(self, lines: &[Statement], place: Place) -> Checked {
        for (at, line) in lines.iter().enumerate() {
            match *line {
                Statement::Value(result) if at + 1 == lines.len() => {
                    self.expression(result, place)?;
                }
                Statement::Value(value) | Statement::Binding { value, .. } => {
                    self.expression(value, place.whole())?;
                }
                Statement::Else {
                    condition,
                    early_return,
                    ..
                }
                | Statement::If {
                    condition,
                    early_return,
                    ..
                } => {
                    self.expression(condition, place.inner())?;
                    let inside = conditions::line_returns_inside_expression;
                    self.returned(early_return, place, inside)?;
                }
            }
        }
        Ok(())
    }

    /// Checks the `return` that an arm or a line at `place` is.
    fn returned(self, early_return: ExprId, place: Place, inside: fn() -> Message) -> Checked {
        let Expr { span, kind } = self.tree[early_return];
        let ExprKind::Return(value) = kind else {
            unreachable!("an early return is parsed as one");
        };
        if let Some(message) = place.refuses_return(inside) {
            return Err(SyntaxError::late(
                LateCheck::ReturnInsideExpression,
                span,
                message,
            ));
        }
        self.expression(value, place.whole())
    }

    fn expression(self, expr: ExprId, place: Place) -> Checked {
        self.itself(expr, place)?;
        match self.tree[expr].kind {
            ExprKind::Paren(inner) => self.expression(inner, place),
            ExprKind::Block(lines) => self.lines(&self.tree[lines], place),
            ExprKind::If { condition, yes, no } => {
                self.expression(condition, place.inner())?;
                self.expression(yes, place)?;
                self.expression(no, place)
            }
            ExprKind::Match(value, arms) => {
                self.expression(value, place.inner())?;
                self.tree[arms]
                    .iter()
                    .try_for_each(|arm| self.results(arm.results, Skipped::ArmGuard, place))
            }
            ExprKind::Lambda(_, body) => self
                .expression(body, Place::BODY)
                .map_err(|error| self.ungrouped_parameter(expr, &error).unwrap_or(error)),
            ExprKind::Section(body) => self.expression(body, Place::BODY),
            ExprKind::Binary {
                op: BinaryOp::And | BinaryOp::Or,
                left,
                right,
            } => {
                self.expression(left, place.inner())?;
                self.expression(right, place.skippable(Skipped::RightSide))
            }
            ExprKind::Return(_) => unreachable!("an arm or a line takes its own `return`"),
            _ => self
                .tree
                .try_for_each_child(expr, |inner| self.expression(inner, place.inner())),
        }
    }

    /// Checks `expr` itself, and not what is inside it.
    fn itself(self, expr: ExprId, place: Place) -> Checked {
        if let Some(error) = self.no_value(expr) {
            return Err(error);
        }
        if let (Some(reason), Some(step)) = (place.skipped, self.step(expr)) {
            return Err(step.error(reason, self.source));
        }
        match self.tree[expr].kind {
            ExprKind::Binary {
                op: BinaryOp::Or,
                left,
                right,
            } => self.no_alternative(left, right),
            _ => Ok(()),
        }
    }

    /// The error for `expr` itself where it is a form that has no value.
    fn no_value(self, expr: ExprId) -> Option<SyntaxError> {
        let Expr { span, kind } = self.tree[expr];
        let ExprKind::Arms(arms) = kind else {
            return self.pattern_as_value(expr);
        };
        let first = self.tree[arms].first();
        Some(SyntaxError::late(
            LateCheck::ArmsWithoutIs,
            first.map_or(span, |arm| self.tree[arm.pattern].span()),
            conditions::arms_need_value(),
        ))
    }

    /// The error for `expr` itself where only a pattern may be written so.
    fn pattern_as_value(self, expr: ExprId) -> Option<SyntaxError> {
        let Expr { span, kind } = self.tree[expr];
        let text = || span.text(self.source);
        let (at, message) = match kind {
            ExprKind::Wild => (span, pattern_errors::wild_as_value()),
            ExprKind::Equal(name) => (
                span,
                pattern_errors::comparison_without_left(text(), name.text(self.source)),
            ),
            ExprKind::Range { start, end } => {
                let listed = self.listed_range(start, end);
                let message = pattern_errors::range_as_value(text(), listed.as_deref());
                (span, message)
            }
            ExprKind::List(elements, None) => {
                let listed = self.lone_range(elements)?;
                (span, pattern_errors::range_in_list(text(), &listed))
            }
            ExprKind::List(_, Some(rest)) => {
                let star = self.unnamed_copy(rest)?;
                let named = self.named_copy(span, star, "list");
                (star, pattern_errors::star_needs_list(named.as_deref()))
            }
            ExprKind::Update(_, base) if self.tree.is_lone_star(base, self.source) => {
                let star = self.tree[base].span;
                let named = self.named_copy(span, star, "record");
                (star, pattern_errors::star_needs_record(named.as_deref()))
            }
            _ => return None,
        };
        Some(SyntaxError::late(LateCheck::PatternAsValue, at, message))
    }

    /// The call that lists the numbers of a range with two natural ends.
    fn listed_range(self, start: Option<Bound>, end: Option<Bound>) -> Option<String> {
        let natural = |bound: Bound| {
            (!bound.negative && bound.numeral.kind == NumeralKind::Number)
                .then(|| literal::magnitude(bound.numeral, self.source).ok())
                .flatten()
        };
        let (first, last) = (natural(start?)?, natural(end?)?);
        if first > last {
            return None;
        }
        let count = last - &first + 1_u8;
        Some(if first == num_bigint::BigUint::ZERO {
            format!("List.range({count})")
        } else {
            format!("List.range({count}).map(|x| x + {first})")
        })
    }

    /// The call for `[0..9]`, which lists a range's numbers in other languages.
    fn lone_range(self, elements: Run<ExprId>) -> Option<String> {
        let &[only] = &self.tree[elements] else {
            return None;
        };
        match self.tree[only].kind {
            ExprKind::Range { start, end } => self.listed_range(start, end),
            _ => None,
        }
    }

    /// The first `*` in a list's rest with no list after it.
    fn unnamed_copy(self, rest: ExprId) -> Option<Span> {
        let (front, last) = match self.tree[rest].kind {
            ExprKind::Ending(front, last) => (front, &self.tree[last]),
            _ => (rest, &[][..]),
        };
        let spread = last
            .iter()
            .filter_map(|&element| match self.tree[element].kind {
                ExprKind::Spread(copied) => Some(copied),
                _ => None,
            });
        std::iter::once(front)
            .chain(spread)
            .find(|&copied| self.tree.is_lone_star(copied, self.source))
            .map(|star| self.tree[star].span)
    }

    /// The code at `whole` with `name` after the `*` at `star`.
    fn named_copy(self, whole: Span, star: Span, name: &str) -> Option<String> {
        let mut code = short(whole, self.source)?.to_owned();
        let after_star = usize::try_from(star.end - whole.start).expect("u32 fits usize");
        code.insert_str(after_star, name);
        Some(code)
    }

    /// Rejects `test | tag`, whose tag was to be another alternative of the
    /// test.
    fn no_alternative(self, left: ExprId, right: ExprId) -> Checked {
        let Some(test) = self.last_test(left) else {
            return Ok(());
        };
        if self.tree.constructor(right, self.source).is_none() {
            return Ok(());
        }
        let tag = self.tree[right].span;
        Err(SyntaxError::late(
            LateCheck::UngroupedAlternative,
            tag,
            conditions::ungrouped_alternative(test, tag.text(self.source)),
        ))
    }

    /// The test that `expr` ends in: `x is A` in `y & x is A`.
    fn last_test(self, expr: ExprId) -> Option<Test<'a>> {
        match self.tree[self.tree.bare(expr)].kind {
            ExprKind::Is(value, pattern) => Some(Test {
                value: self.tree[value].span.text(self.source),
                pattern: self.tree[pattern].span().text(self.source),
            }),
            ExprKind::Binary {
                op: BinaryOp::And | BinaryOp::Or,
                right,
                ..
            } => self.last_test(right),
            _ => None,
        }
    }

    /// `|A(n) | B(n, _)| n`, where `error` is that an alternative, read as
    /// the start of the body, has what only a pattern can.
    fn ungrouped_parameter(self, lambda: ExprId, error: &SyntaxError) -> Option<SyntaxError> {
        if error.late != Some(LateCheck::PatternAsValue) {
            return None;
        }
        let Ungrouped { at, message, .. } = Ungrouped::of(self.tree, lambda, self.source)?;
        at.contains(error.span)
            .then(|| SyntaxError::late(LateCheck::UngroupedAlternative, at, message))
    }

    /// The step that `expr` itself is.
    fn step(self, expr: ExprId) -> Option<Step> {
        let Expr { span, kind } = self.tree[expr];
        if matches!(kind, ExprKind::Try(_)) {
            return Some(Step::Try(span));
        }
        let effect = self.tree.called_effect(expr, self.source)?;
        Some(Step::Effect(span, effect))
    }
}

/// A `?` or an effect's call, which a reader counts on running where it is
/// written.
#[derive(Clone, Copy)]
enum Step {
    Try(Span),
    Effect(Span, Name),
}

impl Step {
    /// The error for this step where `place` might skip it.
    fn error(self, place: Skipped, source: &str) -> SyntaxError {
        let (span, message) = match self {
            Self::Try(span) => (span, conditions::skipped_try(place)),
            Self::Effect(span, name) => {
                (span, conditions::skipped_effect(name.text(source), place))
            }
        };
        SyntaxError::late(LateCheck::SkippedStep, span, message)
    }
}
