//! The alternatives of a lambda's parameter, written without parentheses.
//!
//! `|A(n) | B(n)| n` is the parameter `A(n)` and the body `B(n) | n`. That is
//! a program where the type of `B(n)` has such an `or`, so the parser accepts
//! it, and what finds an error in one asks here whether the author meant
//! alternatives.

use super::ast::{BinaryOp, ExprId, ExprKind, Pattern, PatternId, Span, Tree};
use super::visit::{Visit, walk_expr, walk_module};
use faun_diagnostics::diagnostic::Message;
use faun_diagnostics::patterns;

/// A lambda whose last parameter and the start of its body are different
/// constructors or tags, with a `|` between them.
#[derive(Debug)]
pub struct Ungrouped {
    pub lambda: Span,
    /// Each operand of the body's `|`s.
    operands: Vec<Span>,
    /// The operands that were to be alternatives.
    pub alternatives: Vec<ExprId>,
    /// What the error of one is about.
    pub at: Span,
    pub message: Message,
}

impl Ungrouped {
    /// Whether an error at `span` is one of the body's `|`s or its operands.
    #[must_use]
    pub fn explains(&self, span: Span) -> bool {
        (self.operands.iter()).any(|operand| operand.start == span.start)
            && self.operands.iter().any(|operand| operand.end == span.end)
    }

    /// The lambda `expr`, if it is one.
    pub(crate) fn of(tree: &Tree, expr: ExprId, source: &str) -> Option<Self> {
        let ExprKind::Lambda(parameters, body) = tree[expr].kind else {
            return None;
        };
        let parameters = &tree[parameters];
        let pattern = unnamed(tree, *parameters.last()?);
        let Pattern::Constructor { name: matched, .. } = tree[pattern] else {
            return None;
        };
        let operands = operands(tree, body);
        let (_, before_last) = operands.split_last()?;
        let alternatives: Vec<ExprId> = before_last
            .iter()
            .copied()
            .take_while(|&operand| {
                constructor(tree, operand, source).is_some_and(|name| name != matched.text(source))
            })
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

/// The first lambda in `source` with ungrouped alternatives that `test`
/// accepts.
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

/// The pattern without a name that it gives the whole.
fn unnamed(tree: &Tree, pattern: PatternId) -> PatternId {
    match tree[pattern] {
        Pattern::As { pattern, .. } => pattern,
        _ => pattern,
    }
}

/// The operands of the `|`s that `expr` is, from the left.
fn operands(tree: &Tree, expr: ExprId) -> Vec<ExprId> {
    let mut first = expr;
    let mut operands = Vec::new();
    while let ExprKind::Binary {
        op: BinaryOp::Or,
        left,
        right,
    } = tree[first].kind
    {
        operands.push(right);
        first = left;
    }
    operands.push(first);
    operands.reverse();
    operands
}

/// The name of the constructor or tag that `expr` is, or is a call of.
fn constructor<'a>(tree: &Tree, expr: ExprId, source: &'a str) -> Option<&'a str> {
    match tree[expr].kind {
        ExprKind::Name(name) => {
            let text = name.text(source);
            text.starts_with(|c: char| c.is_ascii_uppercase())
                .then_some(text)
        }
        ExprKind::Call(head, _) => constructor(tree, head, source),
        _ => None,
    }
}
