//! Rejects expressions that the grammar allows but the language doesn't.
//!
//! The parser reads patterns as expressions, so it also accepts `x = _`. Once
//! the tree is complete, [`validate`] walks it and rejects:
//!
//! - a pattern used as a value, such as `x = _` or `x = 1..3`
//! - a `?`, an effect or a `return` that is easy to miss because it might not
//!   run: on the right of `&` or `|`, as in `is_ready & save!(x)`, or in a guard
//! - a `return` inside a larger expression, as in `1 + (if x > 0 return 2 …)`
//! - arms without a value to match: `(A then 1)` instead of `x is (A then 1)`
//! - alternatives without parentheses, as in `x is A | B`, where `B` is read as
//!   a separate condition
//!
//! It stops at the first error. It checks an expression before the ones inside
//! it, from left to right, and a type's methods before its `expect` lines.
//!
//! [`discarded_values`] finds lines of a block that do nothing, such as
//! `a + 1`. A misspelled name can cause one, so the compiler reports unknown
//! names first.

use super::ast::{
    BinaryOp, Bound, Clause, Expr, ExprId, ExprKind, Item, MethodItem, Name, NumeralKind, Results,
    Run, Span, Statement, Tree,
};
use super::code::short;
use super::discarded::{Discard, discarded};
use super::error::{LateCheck, SyntaxError};
use super::literal;
use super::ungrouped::Ungrouped;
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::syntax::conditions::{self, Skipped, Test};
use faun_diagnostics::syntax::patterns as pattern_errors;

/// Whether an expression is all of a line or of a function's body. A block
/// can return early only if it is: `x = (…)` can, and `x = 1 + (…)` can't.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Extent {
    Whole,
    Inner,
}

/// The context of an expression. It decides whether a `return`, a `?` or an
/// effect is allowed there.
#[derive(Clone, Copy, Debug)]
struct Place {
    extent: Extent,
    /// Why the expression might not run, for example because it's on the right
    /// of `&`. If there are several reasons, this is the outermost.
    skipped: Option<Skipped>,
}

impl Place {
    /// The body of a function or a lambda. What surrounds a lambda doesn't
    /// matter: `a & xs.all(|x| f(x)?)` is allowed, because the `?` returns from
    /// the lambda.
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

    /// Returns the error for a `return` in this place, if it isn't allowed.
    /// `inside` creates the error for one that is part of a larger expression.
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

/// Whether evaluating `expr` can run an effect or a `?`. Those in a lambda
/// don't count, because they run when the lambda is called.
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

/// Returns the lines of blocks that compute a value and don't use it, in
/// source order.
pub(crate) fn discarded_values(tree: &Tree, source: &str) -> Vec<Discard> {
    let mut discards: Vec<_> = tree
        .blocks()
        // The last line is the block's result.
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

    /// Checks the guards and results of a clause or an arm. `guard` is the
    /// reason to give for a `?` or an effect in a guard. Only an arm can have a
    /// `return` as its result, as in `None return 0`.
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

    /// Checks the `return` of an arm, or of a line such as `if n > 9 return 9`.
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

    /// Checks `expr` but not the expressions inside it.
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

    /// Returns an error if `expr` is a pattern, or arms without an `is`.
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

    /// Returns an error if `expr` can only be a pattern, such as `_`, `1..3` or
    /// `[a, *]`.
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

    /// Returns `List.range(3).map(|x| x + 1)` for `1..3`, to suggest in an
    /// error.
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

    /// Returns `List.range(3).map(|x| x + 1)` for `[1..3]`, which is how some
    /// languages write that list.
    fn lone_range(self, elements: Run<ExprId>) -> Option<String> {
        let &[only] = &self.tree[elements] else {
            return None;
        };
        match self.tree[only].kind {
            ExprKind::Range { start, end } => self.listed_range(start, end),
            _ => None,
        }
    }

    /// Finds the first `*` with no list after it, as in `[a, *]`.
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

    /// Returns the code with `name` after the star: `[a, *list]` for `[a, *]`.
    fn named_copy(self, whole: Span, star: Span, name: &str) -> Option<String> {
        let mut code = short(whole, self.source)?.to_owned();
        let after_star = usize::try_from(star.end - whole.start).expect("u32 fits usize");
        code.insert_str(after_star, name);
        Some(code)
    }

    /// Rejects `x is A | B`, where `B` was probably meant as an alternative.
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

    /// Returns the `is` at the end of `expr`: `x is A` for `y & x is A`.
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

    /// `|A(n) | B(n, _)| n` is read as a lambda with the parameter `A(n)` and
    /// the body `B(n, _) | n`, where `_` is an error. Returns a better error,
    /// which suggests `|(A(n) | B(n, _))| n`.
    fn ungrouped_parameter(self, lambda: ExprId, error: &SyntaxError) -> Option<SyntaxError> {
        if error.late != Some(LateCheck::PatternAsValue) {
            return None;
        }
        let Ungrouped { at, message, .. } = Ungrouped::of(self.tree, lambda, self.source)?;
        at.contains(error.span)
            .then(|| SyntaxError::late(LateCheck::UngroupedAlternative, at, message))
    }

    /// Returns the `?` or effect call that `expr` is, ignoring any inside it.
    fn step(self, expr: ExprId) -> Option<Step> {
        let Expr { span, kind } = self.tree[expr];
        if matches!(kind, ExprKind::Try(_)) {
            return Some(Step::Try(span));
        }
        let effect = self.tree.called_effect(expr, self.source)?;
        Some(Step::Effect(span, effect))
    }
}

/// A `?` or a call to an effect, as in `f(x)?` and `print!(x)`.
#[derive(Clone, Copy)]
enum Step {
    Try(Span),
    Effect(Span, Name),
}

impl Step {
    /// Returns the error for a step that might not run. `place` says why.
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
