//! Hints for errors that come from operator precedence.
//!
//! `&`, `|` and `^` bind looser than the comparisons. So `flags & 4 == 0` means
//! `flags & (4 == 0)`, which passes a `Nat` and a `Bool` to one `and`. The type
//! error marks an operand and says nothing about precedence. If one side of the
//! bitwise operator is a comparison without parentheses, this adds the version
//! that the author probably meant, `(flags & 4) == 0`.
//!
//! A `|` also ends a lambda's parameters, so alternatives there need
//! parentheses. Without them, `|A(n) | B(n)| n` has the parameter `A(n)` and
//! the body `B(n) | n`. An error in that body is replaced by one about the
//! alternatives.

use crate::ast::{BinaryOp, Span};
use crate::declarations as n;
use crate::diagnostic::PassError;
use crate::hir as h;
use faun_diagnostics::operators::{self, Regrouped};
use faun_syntax::ungrouped::{self, Ungrouped};

/// Adds a hint to `error` if it says that the operands of a bitwise operator
/// differ, and one of them is a comparison without parentheses.
///
/// If the error comes from a lambda's alternatives without parentheses, it's
/// replaced.
pub(super) fn add_hint(error: PassError, program: &n::Program, text: &str) -> PassError {
    let module = error.at.module;
    if let Some(found) = ungrouped_alternatives(&error, text) {
        return found.message.at(module, found.at);
    }
    let regrouped = |expression: &h::Expr| hint(expression, &error, text);
    let found = program
        .functions
        .iter()
        .filter(|function| function.module == module)
        .flat_map(|function| &function.clauses)
        .flat_map(|clause| clause.body.exprs().chain(clause.guard.as_ref()))
        .find_map(|expression| expression.find(&|inner| regrouped(inner).is_some()))
        .and_then(regrouped);
    match found {
        Some(regrouped) => operators::because_of_grouping(error, &regrouped),
        None => error,
    }
}

/// Returns the lambda whose alternatives are the operands that `error` marks.
fn ungrouped_alternatives(error: &PassError, text: &str) -> Option<Ungrouped> {
    let others = error.secondary.iter().map(|label| label.site);
    let marked: Vec<Span> = std::iter::once(error.at)
        .chain(others)
        .filter(|site| site.module == error.at.module)
        .map(|site| site.span)
        .filter(|&span| follows_bar(span, text))
        .collect();
    if marked.is_empty() {
        return None;
    }
    ungrouped::find(text, |found| {
        marked.iter().any(|&span| found.explains(span))
    })
}

/// Returns whether a `|` comes just before `span`. This is so for the operands
/// in the body of `|A(n) | B(n)| n`.
fn follows_bar(span: Span, text: &str) -> bool {
    let before = Span {
        start: 0,
        end: span.start,
    };
    before.text(text).trim_end().ends_with('|')
}

/// Returns what to write for `expression`, if it's a bitwise operator whose
/// operands `error` marks and one side is a comparison.
fn hint(expression: &h::Expr, error: &PassError, text: &str) -> Option<Regrouped> {
    let marks_left = |left: Span| error.secondary.iter().any(|label| label.site.span == left);
    if let h::ExprKind::Binary(operator, left, right) = &expression.kind
        && let Some(bitwise) = bitwise(*operator)
        && right.span == error.at.span
        && marks_left(left.span)
    {
        let written = |span: Span| span.text(text);
        // A shift next to the bitwise operator gets parentheses in the hint.
        let beside = |side: &h::Expr| {
            let written = side.span.text(text);
            if shifts(side, text) {
                format!("({written})")
            } else {
                written.to_owned()
            }
        };
        // `flags & 4 == 0` means `flags & (4 == 0)`.
        if let Some(Comparison {
            operator: compared,
            left: low,
            right: high,
        }) = comparison(right, text)
        {
            let code = format!(
                "({} {bitwise} {}) {compared} {}",
                written(left.span),
                beside(low),
                written(high.span)
            );
            return Some(Regrouped {
                looser: bitwise,
                tighter: compared,
                code,
            });
        }
        // `0 == flags & 4` means `(0 == flags) & 4`.
        if let Some(Comparison {
            operator: compared,
            left: low,
            right: high,
        }) = comparison(left, text)
        {
            let code = format!(
                "{} {compared} ({} {bitwise} {})",
                written(low.span),
                beside(high),
                written(right.span)
            );
            return Some(Regrouped {
                looser: bitwise,
                tighter: compared,
                code,
            });
        }
    }
    None
}

const fn bitwise(operator: BinaryOp) -> Option<&'static str> {
    match operator {
        BinaryOp::And => Some("&"),
        BinaryOp::Or => Some("|"),
        BinaryOp::Xor => Some("^"),
        _ => None,
    }
}

/// Returns whether `expression` is a shift written without parentheses.
fn shifts(expression: &h::Expr, text: &str) -> bool {
    matches!(
        expression.kind,
        h::ExprKind::Binary(BinaryOp::ShiftLeft | BinaryOp::ShiftRight, ..)
    ) && !parenthesized(expression.span.text(text))
}

struct Comparison<'a> {
    operator: &'static str,
    left: &'a h::Expr,
    right: &'a h::Expr,
}

/// Returns the parts of a comparison written without parentheses.
fn comparison<'a>(expression: &'a h::Expr, text: &str) -> Option<Comparison<'a>> {
    let h::ExprKind::Binary(operator, left, right) = &expression.kind else {
        return None;
    };
    let compared = match operator {
        BinaryOp::Equal => "==",
        BinaryOp::NotEqual => "!=",
        BinaryOp::Less => "<",
        BinaryOp::LessEqual => "<=",
        BinaryOp::Greater => ">",
        BinaryOp::GreaterEqual => ">=",
        _ => return None,
    };
    if parenthesized(expression.span.text(text)) {
        return None;
    }
    Some(Comparison {
        operator: compared,
        left,
        right,
    })
}

/// Returns whether `written` is one parenthesized expression. The first `(`
/// closes at the end of `(4 == 0)`, but earlier in `(a) == (b)`.
fn parenthesized(written: &str) -> bool {
    if !written.starts_with('(') {
        return false;
    }
    let mut depth = 0usize;
    for (at, character) in written.char_indices() {
        match character {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return at + 1 == written.len();
                }
            }
            _ => {}
        }
    }
    false
}
