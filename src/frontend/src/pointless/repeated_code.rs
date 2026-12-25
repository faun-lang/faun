//! Finds an `if` whose branches are the same code, and a test that is already
//! known to be false.
//!
//! A value never changes, so a test without effects has the same result
//! wherever it is made. A name that is bound in between can't change the result
//! either, because each binding has its own local.

use super::same_code::{Comparison, Free, has_effect, is_same};
use super::{Found, Written};
use crate::ast::Span;
use crate::typed as t;
use faun_diagnostics::warnings::Warning;

pub(super) fn find(written: Written<'_>) -> Vec<Found> {
    let mut found = Vec::new();
    for clause in written.clauses {
        let mut repeats = Repeats {
            written,
            clause,
            found: &mut found,
        };
        let inside = clause.guard.iter();
        let inside = inside.chain(clause.body.bindings.iter().map(|line| &line.value));
        for expression in inside {
            repeats.visit(expression, Place::Inside, &mut Vec::new());
        }
        repeats.visit(&clause.body.result, Place::Last, &mut Vec::new());
    }
    // Branches that share one pattern become several clauses, all with the
    // spans of that pattern.
    let is_branch = |one: &t::Clause, next: &t::Clause| {
        !one.pattern_spans.is_empty() && one.pattern_spans == next.pattern_spans
    };
    for branches in written.clauses.chunk_by(is_branch) {
        let branches = branches.iter().map(|clause| Branch {
            patterns: &clause.patterns,
            patterns_end: clause.parameters_span().end,
            guard: clause.guard.as_ref(),
            result: Outcome::Clause(&clause.body),
        });
        find_in_branches(written, &branches.collect::<Vec<_>>(), &mut found);
    }
    found
}

/// Whether an expression's value is what the clause or lambda returns.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    Last,
    Inside,
}

struct Repeats<'a, 'f> {
    written: Written<'a>,
    clause: &'a t::Clause,
    found: &'f mut Vec<Found>,
}

/// One of the results that the conditions after a pattern choose between.
struct Branch<'a> {
    patterns: &'a [t::Pattern],
    patterns_end: u32,
    guard: Option<&'a t::Expr>,
    result: Outcome<'a>,
}

#[derive(Clone, Copy)]
enum Outcome<'a> {
    Clause(&'a t::Body),
    Arm(&'a t::Expr),
}

impl Outcome<'_> {
    const fn end(self) -> Span {
        match self {
            Self::Clause(body) => body.result.span,
            Self::Arm(body) => body.span,
        }
    }
}

impl<'a> Repeats<'a, '_> {
    /// `failed` is the tests that are false wherever `expression` runs.
    fn visit(&mut self, expression: &'a t::Expr, place: Place, failed: &mut Vec<&'a t::Expr>) {
        match &expression.kind {
            t::ExprKind::If(condition, yes, no) => {
                let is_repeated = is_same(returned(yes, place), returned(no, place))
                    && !has_effect(condition, self.clause, self.written.symbols);
                let found = is_repeated.then(|| same_results(expression.span, yes, no));
                self.found.extend(found);
                self.visit_condition(condition, failed);
                self.visit(yes, place, failed);
                let before = failed.len();
                self.failed_with(condition, failed);
                self.visit(no, place, failed);
                failed.truncate(before);
            }
            t::ExprKind::Match(value, arms) => {
                self.visit(value, Place::Inside, failed);
                for arm in arms {
                    if let Some(guard) = &arm.guard {
                        self.visit(guard, Place::Inside, failed);
                    }
                    self.visit(&arm.body, place, failed);
                }
                for branches in arms.chunk_by(|one, next| one.pattern_span == next.pattern_span) {
                    let branches = branches.iter().map(|arm| Branch {
                        patterns: std::slice::from_ref(&arm.pattern),
                        patterns_end: arm.pattern_span.end,
                        guard: arm.guard.as_ref(),
                        result: Outcome::Arm(&arm.body),
                    });
                    find_in_branches(self.written, &branches.collect::<Vec<_>>(), self.found);
                }
            }
            t::ExprKind::Block(body) => {
                for line in &body.bindings {
                    self.visit(&line.value, Place::Inside, failed);
                }
                self.visit(&body.result, place, failed);
            }
            t::ExprKind::Lambda(_, body) => self.visit(body, Place::Last, failed),
            _ => expression.for_each_child(|child| self.visit(child, Place::Inside, failed)),
        }
    }

    /// Visits a condition. If the whole condition is known to be false, it is
    /// reported. Otherwise the tests that `&` and `|` join in it are visited.
    fn visit_condition(&mut self, test: &'a t::Expr, failed: &mut Vec<&'a t::Expr>) {
        let first = failed.iter().find(|earlier| is_same(earlier, test));
        if let Some(first) = first {
            self.found.push(Found {
                at: test.span,
                warning: Warning::FailedTest { first: first.span },
            });
            return;
        }
        match &test.kind {
            t::ExprKind::Connective(_, left, right) => {
                self.visit_condition(left, failed);
                self.visit_condition(right, failed);
            }
            _ => self.visit(test, Place::Inside, failed),
        }
    }

    /// If `a | b` is false, both `a` and `b` are.
    fn failed_with(&self, condition: &'a t::Expr, failed: &mut Vec<&'a t::Expr>) {
        if !has_effect(condition, self.clause, self.written.symbols) {
            failed.extend(alternatives(condition, self.written));
        }
    }
}

/// Returns the value of a branch. In the last place, `return x` does the same
/// as `x`. In any other place it also leaves the clause, so it isn't the same.
fn returned(branch: &t::Expr, place: Place) -> &t::Expr {
    match &branch.kind {
        t::ExprKind::Return(value) if place == Place::Last => value,
        _ => branch,
    }
}

/// An early return becomes an `if` whose other branch is a block of the lines
/// after it. That block has the span of the whole `if`.
fn same_results(whole: Span, yes: &t::Expr, no: &t::Expr) -> Found {
    let early_return = if no.span == whole {
        Some(yes)
    } else if yes.span == whole {
        Some(no)
    } else {
        None
    };
    let (at, warning) = early_return.map_or((whole, Warning::SameBranches), |returned| {
        let line = Span {
            start: whole.start,
            end: returned.span.end,
        };
        (line, Warning::SameEarlyReturn)
    });
    Found { at, warning }
}

fn alternatives<'a>(condition: &'a t::Expr, written: Written<'_>) -> Vec<&'a t::Expr> {
    match &condition.kind {
        t::ExprKind::Connective(t::Target::Direct(method), left, right)
            if *method == written.prelude.bool_or =>
        {
            let mut found = alternatives(left, written);
            found.extend(alternatives(right, written));
            found
        }
        _ => vec![condition],
    }
}

/// Adds a condition to `found`, and also each test that `&` and `|` join in it.
fn tests<'a>(condition: &'a t::Expr, found: &mut Vec<&'a t::Expr>) {
    found.push(condition);
    if let t::ExprKind::Connective(_, left, right) = &condition.kind {
        tests(left, found);
        tests(right, found);
    }
}

/// A guard has no effects, so nothing here checks for them.
fn find_in_branches(written: Written<'_>, branches: &[Branch<'_>], found: &mut Vec<Found>) {
    // A pattern such as `==name` adds a test to the guard of every branch,
    // although the source has it once. Such a test starts before the end of the
    // patterns.
    let is_plain = |branch: &Branch<'_>| {
        let mut guard = branch.guard.iter();
        guard.all(|guard| guard.span.start >= branch.patterns_end)
    };
    if branches.len() < 2 || !branches.iter().all(is_plain) {
        return;
    }
    find_failed_guards(written, branches, found);
    find_same_results(written, branches, found);
}

/// Finds a guard that repeats a test that already failed in an earlier branch.
fn find_failed_guards(written: Written<'_>, branches: &[Branch<'_>], found: &mut Vec<Found>) {
    for (at, branch) in branches.iter().enumerate() {
        let Some(guard) = branch.guard else {
            continue;
        };
        let mut made = Vec::new();
        tests(guard, &mut made);
        for test in made {
            let first = branches[..at].iter().find_map(|earlier| {
                let failed = alternatives(earlier.guard?, written);
                let mut failed = failed.into_iter();
                failed.find(|failed| earlier.compared(branch).exprs(failed, test))
            });
            found.extend(first.map(|first| Found {
                at: test.span,
                warning: Warning::FailedTest { first: first.span },
            }));
        }
    }
}

/// Compares the results of the last `if` and its `else`.
fn find_same_results(written: Written<'_>, branches: &[Branch<'_>], found: &mut Vec<Found>) {
    let [.., conditional, otherwise] = branches else {
        return;
    };
    let (Some(guard), None) = (conditional.guard, otherwise.guard) else {
        return;
    };
    let mut comparison = conditional.compared(otherwise);
    let is_repeated = match (conditional.result, otherwise.result) {
        (Outcome::Clause(one), Outcome::Clause(other)) => comparison.bodies(one, other),
        (Outcome::Arm(one), Outcome::Arm(other)) => comparison.exprs(one, other),
        _ => false,
    };
    if is_repeated {
        found.push(Found {
            at: keyword_before(guard.span, written.source).through(otherwise.result.end()),
            warning: Warning::SameBranches,
        });
    }
}

/// The `if` that a condition follows.
fn keyword_before(condition: Span, source: &str) -> Span {
    const KEYWORD: &str = "if";
    let before = Span {
        start: 0,
        end: condition.start,
    };
    let before = before.text(source).trim_end();
    before.strip_suffix(KEYWORD).map_or(condition, |rest| {
        Span::new(rest.len(), rest.len() + KEYWORD.len())
    })
}

impl Branch<'_> {
    /// Compares two branches. Each branch binds the names of the patterns to
    /// its own locals. Only the branches of an arm can read names from outside.
    fn compared(&self, other: &Self) -> Comparison {
        let free = match self.result {
            Outcome::Clause(_) => Free::None,
            Outcome::Arm(_) => Free::Same,
        };
        Comparison::of_branches(self.patterns, other.patterns, free)
    }
}
