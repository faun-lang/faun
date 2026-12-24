//! What an error says of precedence.
//!
//! `&`, `|` and `^` bind looser than the comparisons, so a mask test
//! written as C writes it unparenthesized, `flags & 4 == 0`, is
//! `flags & (4 == 0)`: a `Nat` and a `Bool` passed to one `and`. The
//! refusal is a type's, at the operand, and says nothing of why; where it
//! falls on the operand of a bitwise operator one of whose sides is a
//! comparison written without parentheses, this adds the reading the author
//! likely meant.
//!
//! A `|` also ends a lambda's parameters, so the alternatives of one need
//! parentheses. Without them, `|A(n) | B(n)| n` passes `B(n)` and `n` to one
//! `or`, and an error of that is replaced.

use crate::ast::{BinaryOp, Span};
use crate::declarations as n;
use crate::diagnostic::PassError;
use crate::hir as h;
use faun_diagnostics::operators::{self, Regrouped};
use faun_syntax::ungrouped::{self, Ungrouped};

/// `error`, with what to write instead where it says that the right of a
/// bitwise operator differs from its left, and either is an unparenthesized
/// comparison, or the error of a lambda's ungrouped alternatives.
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

/// The lambda whose alternatives are the operands that `error` marks.
fn ungrouped_alternatives(error: &PassError, text: &str) -> Option<Ungrouped> {
    let others = error.secondary.iter().map(|label| label.site);
    let marked: Vec<Span> = [error.at]
        .into_iter()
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

/// Whether a `|` comes before `span`, as it does before each operand of a
/// lambda's body that is a `|`.
fn follows_bar(span: Span, text: &str) -> bool {
    let before = Span {
        start: 0,
        end: span.start,
    };
    before.text(text).trim_end().ends_with('|')
}

/// What to write for `expression`, a bitwise operator whose operands `error`
/// marks, where one side is a comparison.
fn hint(expression: &h::Expr, error: &PassError, text: &str) -> Option<Regrouped> {
    let marks_left = |left: Span| error.secondary.iter().any(|label| label.site.span == left);
    if let h::ExprKind::Binary(operator, left, right) = &expression.kind
        && let Some(bitwise) = bitwise(*operator)
        && right.span == error.at.span
        && marks_left(left.span)
    {
        let written = |span: Span| span.text(text);
        // A shift beside the bitwise operator takes parentheses with it.
        let beside = |side: &h::Expr| {
            let written = side.span.text(text);
            if shifts(side, text) {
                format!("({written})")
            } else {
                written.to_owned()
            }
        };
        // `flags & 4 == 0`, read `flags & (4 == 0)`.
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
        // `0 == flags & 4`, read `(0 == flags) & 4`.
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

/// Whether `expression` is a shift written without parentheses.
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

/// The operator of a comparison written without parentheses, and its two
/// sides.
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

/// Whether `written` is one parenthesized expression: its first `(`
/// closes at its end, as in `(4 == 0)` and not `(a) == (b)`.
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
