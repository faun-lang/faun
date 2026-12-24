use super::{Coverage, Span, t};
use crate::diagnostic::ModuleSite;
use faun_diagnostics::warnings::InsteadOfTest;

/// A test, `value is pattern`, whose pattern matches every value there is.
pub(super) struct CertainTest {
    pub(super) at: ModuleSite,
    pub(super) instead: InsteadOfTest,
}

pub(super) fn find(
    function: &t::Function,
    checker: &Coverage<'_>,
    source: &str,
) -> Vec<CertainTest> {
    let t::Definition::Body(clauses) = &function.definition else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for expression in clauses.iter().flat_map(t::Clause::exprs) {
        visit(expression, &mut |test, value, pattern| {
            if checker.always_matches(value, pattern) {
                found.push(CertainTest {
                    at: ModuleSite {
                        module: function.module,
                        span: test.span,
                    },
                    instead: instead_of(test, value, pattern, source),
                });
            }
        });
    }
    found
}

/// A pattern with an `==name` is a test and the comparisons after it, both
/// with the span of the whole. The comparisons can fail, so it is left out.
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

/// Whether a name binds what a pattern beside it matches, which no line's
/// binding does.
fn names_whole(pattern: &t::Pattern) -> bool {
    matches!(pattern, t::Pattern::As(..)) || pattern.parts().any(names_whole)
}

fn binds(pattern: &t::Pattern) -> bool {
    matches!(pattern, t::Pattern::Bind(_) | t::Pattern::As(..)) || pattern.parts().any(binds)
}

impl Coverage<'_> {
    fn always_matches(&self, value: &t::Expr, pattern: &t::Pattern) -> bool {
        let rows = t::Pattern::rows(std::slice::from_ref(pattern));
        let rows: Vec<_> = rows.iter().map(|row| self.row(row)).collect();
        self.missing(&rows, &[Some(value.ty)], 1).is_empty()
    }
}
