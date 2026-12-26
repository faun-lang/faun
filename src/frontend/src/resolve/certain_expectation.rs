//! Warns about an expectation that is true whatever the code does.

use super::{ModuleId, ModuleSyntax, Warning, Warnings, s};
use crate::diagnostic::ModuleSite;

pub(super) fn warn(
    module: ModuleId,
    body: s::ExprId,
    syntax: ModuleSyntax<'_>,
    warnings: &mut Warnings,
) {
    let result = last_value(body, syntax.tree);
    let warning = if is_true(result, syntax) {
        Warning::CertainExpectation
    } else if compares_itself(result, syntax) {
        Warning::SelfComparison
    } else {
        return;
    };
    let span = syntax.tree[result].span;
    warnings.add(ModuleSite::new(module, span), warning);
}

fn last_value(body: s::ExprId, tree: &s::Tree) -> s::ExprId {
    let body = tree.bare(body);
    match tree[body].kind {
        s::ExprKind::Block(lines) => match tree[lines].last() {
            Some(&s::Statement::Value(value)) => last_value(value, tree),
            _ => body,
        },
        _ => body,
    }
}

fn is_true(expression: s::ExprId, syntax: ModuleSyntax<'_>) -> bool {
    match syntax.tree[syntax.tree.bare(expression)].kind {
        s::ExprKind::Name(name) => name.text(syntax.source) == "True",
        s::ExprKind::Binary { op, left, right } => match op {
            s::BinaryOp::Or => is_true(left, syntax) || is_true(right, syntax),
            s::BinaryOp::And => is_true(left, syntax) && is_true(right, syntax),
            _ => false,
        },
        _ => false,
    }
}

/// Returns whether both sides of `==` have the same text. The same text reads
/// the same names, and an expectation has no effects, so both sides have the
/// same value.
fn compares_itself(expression: s::ExprId, syntax: ModuleSyntax<'_>) -> bool {
    let ModuleSyntax { source, tree } = syntax;
    let s::ExprKind::Binary {
        op: s::BinaryOp::Equal,
        left,
        right,
    } = tree[expression].kind
    else {
        return false;
    };
    let text = |side: s::ExprId| tree[tree.bare(side)].span.text(source);
    text(left) == text(right)
}
