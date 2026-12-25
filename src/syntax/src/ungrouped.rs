//! Explains `|A(n) | B(n)| n`, which was meant as `|(A(n) | B(n))| n`.
//!
//! Its parameter is only `A(n)`, and its body is `B(n) | n`. That is an error
//! if `n` isn't a `Bool`, or because `A(n)` doesn't match every value. The
//! frontend then shows this explanation.

use super::ast::{ExprId, ExprKind, Name, Pattern, PatternId, Span, Tree};
use super::visit::{Visit, walk_expr, walk_module};
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::patterns;

/// A lambda such as `|A(n) | B(n) | C(n)| n`.
#[derive(Debug)]
pub struct Ungrouped {
    pub lambda: Span,
    /// `B(n)`, `C(n)` and `n`.
    operands: Vec<Span>,
    /// `B(n)` and `C(n)`.
    pub alternatives: Vec<ExprId>,
    /// The place of `B(n) | C(n)`, for the error.
    pub at: Span,
    pub message: Message,
}

impl Ungrouped {
    /// Whether `span` is one or more operands of the body, such as `C(n) | n`.
    #[must_use]
    pub fn explains(&self, span: Span) -> bool {
        (self.operands.iter()).any(|operand| operand.start == span.start)
            && self.operands.iter().any(|operand| operand.end == span.end)
    }

    /// Returns `None` if `expr` isn't such a lambda.
    pub(crate) fn of(tree: &Tree, expr: ExprId, source: &str) -> Option<Self> {
        let ExprKind::Lambda(parameters, body) = tree[expr].kind else {
            return None;
        };
        let parameters = &tree[parameters];
        let pattern = unnamed(tree, *parameters.last()?);
        let Pattern::Constructor { name: matched, .. } = tree[pattern] else {
            return None;
        };
        let operands = tree.alternatives(body);
        let (_, before_last) = operands.split_last()?;
        let alternatives: Vec<ExprId> = before_last
            .iter()
            .copied()
            .take_while(|&operand| is_other(tree, operand, matched, source))
            .collect();
        let span = |expr: ExprId| tree[expr].span;
        let at = span(*alternatives.first()?).through(span(*alternatives.last()?));
        let before = Span {
            start: tree[*parameters.first()?].span().start,
            end: tree[pattern].span().start,
        };
        let written: Vec<&str> = (alternatives.iter())
            .map(|&alternative| span(alternative).text(source))
            .collect();
        let message = patterns::ungrouped_in_lambda(
            before.text(source),
            tree[pattern].span().text(source),
            &written,
        );
        Some(Self {
            lambda: span(expr),
            operands: operands.into_iter().map(span).collect(),
            alternatives,
            at,
            message,
        })
    }
}

/// Returns the first such lambda in `source` for which `test` is true.
#[must_use]
pub fn find(source: &str, test: impl Fn(&Ungrouped) -> bool) -> Option<Ungrouped> {
    struct Search<'a, T> {
        source: &'a str,
        test: T,
        found: Option<Ungrouped>,
    }

    impl<T: Fn(&Ungrouped) -> bool> Visit for Search<'_, T> {
        fn expr(&mut self, tree: &Tree, expr: ExprId) {
            if self.found.is_none() {
                self.found = Ungrouped::of(tree, expr, self.source).filter(&self.test);
                walk_expr(self, tree, expr);
            }
        }
    }

    let (module, _) = super::parse_lenient(source);
    let mut search = Search {
        source,
        test,
        found: None,
    };
    walk_module(&mut search, &module);
    search.found
}

/// Returns the `A(n)` of the parameter `x is A(n)`.
fn unnamed(tree: &Tree, pattern: PatternId) -> PatternId {
    match tree[pattern] {
        Pattern::As { pattern, .. } => pattern,
        _ => pattern,
    }
}

/// Whether `operand` is a constructor other than `matched`. `(B(n))` isn't, as
/// its parentheses show that it belongs to the body.
fn is_other(tree: &Tree, operand: ExprId, matched: Name, source: &str) -> bool {
    !matches!(tree[operand].kind, ExprKind::Paren(_))
        && tree
            .constructor(operand, source)
            .is_some_and(|name| name.text(source) != matched.text(source))
}
