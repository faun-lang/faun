//! Rejects an expression that the grammar reads where it cannot stand.
//!
//! What an expression is for shows only after it, or around it, so the
//! grammar reads more than the language has. Once a tree is whole, a walk
//! over it holds three rules:
//!
//! - **A pattern's form is no value.** `_`, `==name`, `1..3` and a `*` alone
//!   are in the tree only because a pattern is read as an expression.
//! - **A step always runs.** `f(x)?` and `f!(x)` may not be on the right of
//!   `&` or `|`, or in a guard, where they might be skipped.
//! - **A `return` leaves a line,** never an expression inside one: a block may
//!   return early only where it is itself the whole value of a line or a body.
//!
//! The first error in the order written is the one reported. A line whose
//! value nothing reads is reported apart, by [`discarded_values`], since most
//! follow from an error in a name or a type.

use super::ast::{
    BinaryOp, Bound, Clause, Expr, ExprId, ExprKind, Item, MethodItem, Name, NumeralKind, Results,
    Run, Span, Statement, Tree,
};
use super::discarded::{Discard, discarded};
use super::error::{LateCheck, SyntaxError};
use super::literal;
use super::nearby::short;
use super::ungrouped::Ungrouped;
use faun_diagnostics::syntax::conditions::{self, Skipped, Test};
use faun_diagnostics::syntax::patterns as pattern_errors;

/// Whether an expression is the whole value of a line or a body, as the
/// branches of one that is are too. Only there may a block return early.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Placement {
    Whole,
    Inner,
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

impl Walk<'_> {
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
        self.results(clause.results, Skipped::ClauseGuard, Placement::Whole)
    }

    /// `guard` says whose guards these are. Only an arm's result may be a
    /// `return`.
    fn results(self, results: Results, guard: Skipped, place: Placement) -> Checked {
        for branch in self.tree.branches(results) {
            if let Some(condition) = branch.guard {
                self.guard(condition, guard)?;
            }
            let Expr { span, kind } = self.tree[branch.result];
            match (kind, place) {
                (ExprKind::Return(value), Placement::Whole) => {
                    self.expression(value, Placement::Whole)?;
                }
                (ExprKind::Return(_), Placement::Inner) => {
                    return Err(SyntaxError::late(
                        LateCheck::ReturnInsideExpression,
                        span,
                        conditions::arm_returns_inside_expression(),
                    ));
                }
                _ => self.expression(branch.result, place)?,
            }
        }
        Ok(())
    }

    fn guard(self, guard: ExprId, place: Skipped) -> Checked {
        if let Some(step) = self.step_within(guard) {
            return Err(step.skipped(place, self.source));
        }
        if let Some(span) = self.return_within(guard) {
            return Err(SyntaxError::late(
                LateCheck::ReturnInsideExpression,
                span,
                conditions::guard_returns(),
            ));
        }
        self.expression(guard, Placement::Inner)
    }

    fn lines(self, lines: &[Statement], block: Placement) -> Checked {
        for (at, line) in lines.iter().enumerate() {
            match *line {
                Statement::Value(result) if at + 1 == lines.len() => {
                    self.expression(result, block)?;
                }
                Statement::Value(value) | Statement::Binding { value, .. } => {
                    self.expression(value, Placement::Whole)?;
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
                } => self.early_return(condition, early_return, block)?,
            }
        }
        Ok(())
    }

    fn early_return(self, condition: ExprId, early_return: ExprId, block: Placement) -> Checked {
        let Expr { span, kind } = self.tree[early_return];
        if block == Placement::Inner {
            return Err(SyntaxError::late(
                LateCheck::ReturnInsideExpression,
                span,
                conditions::line_returns_inside_expression(),
            ));
        }
        self.expression(condition, Placement::Inner)?;
        let ExprKind::Return(value) = kind else {
            unreachable!("an early return is parsed as one");
        };
        self.expression(value, Placement::Whole)
    }

    fn expression(self, expr: ExprId, place: Placement) -> Checked {
        if let Some(error) = self.no_value(expr) {
            return Err(error);
        }
        match self.tree[expr].kind {
            ExprKind::Paren(inner) => self.expression(inner, place),
            ExprKind::Block(lines) => self.lines(&self.tree[lines], place),
            ExprKind::If { condition, yes, no } => {
                self.expression(condition, Placement::Inner)?;
                self.expression(yes, place)?;
                self.expression(no, place)
            }
            ExprKind::Match(value, arms) => {
                self.expression(value, Placement::Inner)?;
                self.tree[arms]
                    .iter()
                    .try_for_each(|arm| self.results(arm.results, Skipped::ArmGuard, place))
            }
            ExprKind::Lambda(_, body) => self
                .expression(body, Placement::Whole)
                .map_err(|error| self.pattern_in_body(expr).unwrap_or(error)),
            ExprKind::Section(body) => self.expression(body, Placement::Whole),
            ExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or),
                left,
                right,
            } => {
                self.right_side(op, left, right)?;
                self.expression(left, Placement::Inner)?;
                self.expression(right, Placement::Inner)
            }
            _ => self
                .tree
                .try_for_each_child(expr, |inner| self.expression(inner, Placement::Inner)),
        }
    }

    /// Rejects what may not be on the right of a `&` or `|`: a step, which
    /// might be skipped, and a tag that was to be another alternative of the
    /// test on the left, as in `x is A | B`.
    fn right_side(self, op: BinaryOp, left: ExprId, right: ExprId) -> Checked {
        if op == BinaryOp::Or && self.is_test(left) && self.is_constructor(right) {
            return Err(self.ungrouped_alternative(left, right));
        }
        self.step_within(right).map_or(Ok(()), |step| {
            Err(step.skipped(Skipped::RightSide, self.source))
        })
    }

    /// The error for `expr` itself, not for what is inside it, where it is a
    /// form that has no value.
    fn no_value(self, expr: ExprId) -> Option<SyntaxError> {
        let Expr { span, kind } = self.tree[expr];
        let (check, at, message) = match kind {
            ExprKind::Arms(arms) => (
                LateCheck::ArmsWithoutIs,
                self.tree[arms]
                    .first()
                    .map_or(span, |arm| self.tree[arm.pattern].span()),
                conditions::arms_need_value(),
            ),
            ExprKind::Return(_) => (
                LateCheck::ReturnInsideExpression,
                span,
                conditions::return_needs_condition(),
            ),
            _ => return self.pattern_as_value(expr),
        };
        Some(SyntaxError::late(check, at, message))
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
            ExprKind::Update(_, base) if matches!(self.tree[base].kind, ExprKind::Wild) => {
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
            .map(|copied| self.tree[copied])
            .find(|copied| matches!(copied.kind, ExprKind::Wild))
            .map(|copied| copied.span)
    }

    /// The code at `whole` with `name` after the `*` at `star`.
    fn named_copy(self, whole: Span, star: Span, name: &str) -> Option<String> {
        let mut code = short(whole, self.source)?.to_owned();
        let after_star = usize::try_from(star.end - whole.start).expect("u32 fits usize");
        code.insert_str(after_star, name);
        Some(code)
    }

    fn ungrouped_alternative(self, test: ExprId, tag: ExprId) -> SyntaxError {
        let tag = self.tree[tag].span;
        let test = match self.tree[test].kind {
            ExprKind::Is(value, pattern) => Some(Test {
                value: self.tree[value].span.text(self.source),
                pattern: self.tree[pattern].span().text(self.source),
            }),
            _ => None,
        };
        SyntaxError::late(
            LateCheck::UngroupedAlternative,
            tag,
            conditions::ungrouped_alternative(test, tag.text(self.source)),
        )
    }

    /// `|A(n) | B(n, _)| n`, whose body begins with what only a pattern can be.
    fn pattern_in_body(self, lambda: ExprId) -> Option<SyntaxError> {
        let ungrouped = Ungrouped::of(self.tree, lambda, self.source)?;
        let is_pattern = |&alternative: &ExprId| {
            self.expression(alternative, Placement::Inner)
                .is_err_and(|error| error.late == Some(LateCheck::PatternAsValue))
        };
        ungrouped.alternatives.iter().any(is_pattern).then(|| {
            SyntaxError::late(
                LateCheck::UngroupedAlternative,
                ungrouped.at,
                ungrouped.message,
            )
        })
    }

    /// Whether `expr` ends in a test, `x is A` or `y & x is A`.
    fn is_test(self, expr: ExprId) -> bool {
        match self.tree[self.tree.bare(expr)].kind {
            ExprKind::Is(..) => true,
            ExprKind::Binary {
                op: BinaryOp::And,
                right,
                ..
            } => self.is_test(right),
            _ => false,
        }
    }

    fn is_constructor(self, expr: ExprId) -> bool {
        match self.tree[self.tree.bare(expr)].kind {
            ExprKind::Name(name) => name.is_capitalised(self.source),
            ExprKind::Call(head, _) => self.is_constructor(head),
            _ => false,
        }
    }

    /// The first `return` that leaves `expr` itself, not a lambda in it.
    fn return_within(self, expr: ExprId) -> Option<Span> {
        match self.tree[expr].kind {
            ExprKind::Return(_) => Some(self.tree[expr].span),
            ExprKind::Lambda(..) | ExprKind::Section(_) => None,
            _ => self.first_within(expr, |inner| self.return_within(inner)),
        }
    }

    /// The first step that `expr` takes: a lambda's steps are its own, taken
    /// where it is called, so they are not counted.
    fn step_within(self, expr: ExprId) -> Option<Step> {
        let Expr { span, kind } = self.tree[expr];
        let called = match kind {
            ExprKind::Try(_) => return Some(Step::Try(span)),
            ExprKind::Lambda(..) | ExprKind::Section(_) => return None,
            ExprKind::Method { name, .. } => Some(name),
            ExprKind::Call(head, _) => match self.tree[self.tree.bare(head)].kind {
                ExprKind::Name(name) | ExprKind::Member(_, name) => Some(name),
                _ => None,
            },
            _ => None,
        };
        match called {
            Some(name) if name.is_effect(self.source) => Some(Step::Effect(span, name)),
            _ => self.first_within(expr, |inner| self.step_within(inner)),
        }
    }

    /// What `find` finds in the first expression directly inside `expr` where
    /// it finds anything.
    fn first_within<T>(self, expr: ExprId, find: impl Fn(ExprId) -> Option<T>) -> Option<T> {
        self.tree
            .try_for_each_child(expr, |inner| find(inner).map_or(Ok(()), Err))
            .err()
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
    fn skipped(self, place: Skipped, source: &str) -> SyntaxError {
        let (span, message) = match self {
            Self::Try(span) => (span, conditions::skipped_try(place)),
            Self::Effect(span, name) => {
                (span, conditions::skipped_effect(name.text(source), place))
            }
        };
        SyntaxError::late(LateCheck::SkippedStep, span, message)
    }
}
