//! What an error says of precedence.
//!
//! `&`, `|` and `^` bind looser than the comparisons, so a mask test
//! written as C writes it unparenthesized, `flags & 4 == 0`, is
//! `flags & (4 == 0)`: a `Nat` and a `Bool` passed to one `and`. The
//! refusal is a type's, at the operand, and says nothing of why; where it
//! falls on the operand of a bitwise operator one of whose sides is a
//! comparison written without parentheses, this adds the reading the author
//! likely meant.

use crate::ast::{BinaryOp, Span, UnaryOp};
use crate::context::Context;
use crate::declarations as n;
use crate::diagnostic::{Advised, PassError};
use crate::hir as h;

/// What a prefix operator applies to, where a reader may expect another operand.
#[derive(Clone, Copy, Debug)]
pub(super) enum Prefix {
    /// `!x is P` tests `!x`.
    Tested,
    /// `-x.abs()` negates the result of the call.
    BeforePostfix(UnaryOp),
}

impl Prefix {
    pub(super) fn explain(self, error: PassError) -> PassError {
        match self {
            Self::Tested => error
                .note("`!` binds tighter than `is`")
                .help("negate the whole test: `!(x is P)`"),
            Self::BeforePostfix(operator) => {
                let operator = match operator {
                    UnaryOp::Negate => "-",
                    UnaryOp::Not => "!",
                };
                error
                    .note(format!(
                        "a call, a field and `?` bind tighter than `{operator}`"
                    ))
                    .help(format!(
                        "group the operand to apply `{operator}` first: `({operator}x).f()`"
                    ))
            }
        }
    }
}

/// `refused`, with what to write instead where it falls on the right of a
/// bitwise operator whose other side, or whose right, is an unparenthesized
/// comparison.
pub(super) fn add_hint(mut error: PassError, program: &n::Program, cx: &Context) -> PassError {
    let crate::diagnostic::ModuleSite { module, span: at } = error.at;
    let text = cx.source(module).text();
    let mut found = None;
    for function in program.functions.iter().filter(|f| f.module == module) {
        for clause in &function.clauses {
            let body = clause.body.exprs().chain(clause.guard.as_ref());
            for expression in body {
                if found.is_none() {
                    found = hint(expression, at, text);
                }
            }
        }
    }
    if let Some(Regrouped {
        looser,
        tighter,
        fix,
    }) = found
    {
        // What an error of its own would advise, such as converting a
        // numeral, does not apply to an operand the author did not mean.
        error.advice.help.clear();
        error = error
            .note(format!("`{looser}` binds looser than `{tighter}`"))
            .help(format!("group the `{looser}`: `{fix}`"));
    }
    error
}

/// What to write for the bitwise operator in `expression` whose right
/// operand is at `at`, where one side is a comparison.
fn hint(expression: &h::Expr, at: Span, text: &str) -> Option<Regrouped> {
    if let h::ExprKind::Binary(operator, left, right) = &expression.kind
        && let Some(bitwise) = bitwise(*operator)
        && right.span == at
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
            let fix = format!(
                "({} {bitwise} {}) {compared} {}",
                written(left.span),
                beside(low),
                written(high.span)
            );
            return Some(Regrouped {
                looser: bitwise,
                tighter: compared,
                fix,
            });
        }
        // `0 == flags & 4`, read `(0 == flags) & 4`.
        if let Some(Comparison {
            operator: compared,
            left: low,
            right: high,
        }) = comparison(left, text)
        {
            let fix = format!(
                "{} {compared} ({} {bitwise} {})",
                written(low.span),
                beside(high),
                written(right.span)
            );
            return Some(Regrouped {
                looser: bitwise,
                tighter: compared,
                fix,
            });
        }
    }
    let mut found = None;
    expression.for_each_child(|child| {
        if found.is_none() {
            found = hint(child, at, text);
        }
    });
    found
}

struct Regrouped {
    looser: &'static str,
    tighter: &'static str,
    fix: String,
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
