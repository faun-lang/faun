//! Finds tests that always succeed, such as `pair is (first, _)`, and
//! suggests what to write instead.

use super::head::Head;
use super::search::cover_everything;
use super::types::Types;
use crate::ModuleId;
use crate::ast::Span;
use crate::diagnostic::ModuleSite;
use crate::typed as t;
use faun_diagnostics::warnings::InsteadOfTest;

/// A test `value is pattern` whose pattern matches every value.
pub(crate) struct CertainTest {
    pub(crate) at: ModuleSite,
    pub(crate) instead: InsteadOfTest,
}

pub(super) fn find(
    module: ModuleId,
    clauses: &[t::Clause],
    types: &Types<'_>,
    source: &str,
) -> Vec<CertainTest> {
    let mut found = Vec::new();
    for expression in clauses.iter().flat_map(t::Clause::exprs) {
        visit(expression, &mut |test, value, pattern| {
            let head = Head::unguarded(std::slice::from_ref(pattern), types.prelude);
            if cover_everything(&[head], &[value.ty], types) {
                found.push(CertainTest {
                    at: ModuleSite {
                        module,
                        span: test.span,
                    },
                    instead: instead_of(test, value, pattern, source),
                });
            }
        });
    }
    found
}

/// Calls `found` with each test. `pair is (==x, _)` is skipped, because the
/// comparison can fail. It was desugared to `pair is (y, _) & y == x`, where
/// both sides of the `&` have the span of the whole test.
fn visit<'a>(
    expression: &'a t::Expr,
    found: &mut impl FnMut(&'a t::Expr, &'a t::Expr, &'a t::Pattern),
) {
    match &expression.kind {
        t::ExprKind::Is(value, pattern) => {
            found(expression, value, pattern);
            visit(value, found);
        }
        t::ExprKind::Connective(_, left, right) if left.span == expression.span => {
            left.for_each_child(|child| visit(child, found));
            visit(right, found);
        }
        _ => expression.for_each_child(|child| visit(child, found)),
    }
}

fn instead_of(
    test: &t::Expr,
    value: &t::Expr,
    pattern: &t::Pattern,
    source: &str,
) -> InsteadOfTest {
    if !binds(pattern) {
        return InsteadOfTest::Nothing;
    }
    let after = Span {
        start: value.span.end,
        end: test.span.end,
    };
    match after.text(source).split_once("is") {
        Some((_, pattern_text)) if !names_whole(pattern) => {
            let line = format!("{} = {}", pattern_text, value.span.text(source));
            InsteadOfTest::Binding(line.split_whitespace().collect::<Vec<_>>().join(" "))
        }
        _ => InsteadOfTest::Arms {
            value: value.span.text(source).to_owned(),
        },
    }
}

/// Whether a name in the pattern binds a value that another pattern also
/// matches. A binding on a line of its own cannot do that.
fn names_whole(pattern: &t::Pattern) -> bool {
    matches!(pattern, t::Pattern::As(..)) || pattern.parts().any(names_whole)
}

fn binds(pattern: &t::Pattern) -> bool {
    matches!(pattern, t::Pattern::Bind(_) | t::Pattern::As(..)) || pattern.parts().any(binds)
}
