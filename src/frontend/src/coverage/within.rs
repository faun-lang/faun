//! Finds the patterns inside a function's clauses.

use crate::ast::Span;
use crate::check::{Ty, View};
use crate::typed as t;

#[derive(Default)]
pub(super) struct Within<'a> {
    pub(super) sole: Vec<SolePattern<'a>>,
    pub(super) matches: Vec<Match<'a>>,
}

pub(super) struct Match<'a> {
    pub(super) value: &'a t::Expr,
    pub(super) arms: &'a [t::Arm],
}

impl<'a> Within<'a> {
    pub(super) fn of(clauses: &'a [t::Clause]) -> Self {
        let mut within = Self::default();
        for clause in clauses {
            within.bindings(&clause.body);
        }
        for expression in clauses.iter().flat_map(t::Clause::exprs) {
            expression.for_each_within(&mut |inner| match &inner.kind {
                t::ExprKind::Match(value, arms) => within.matches.push(Match { value, arms }),
                t::ExprKind::Block(body) => within.bindings(body),
                t::ExprKind::Lambda(patterns, body) => within.sole.push(SolePattern::Lambda {
                    expression: inner,
                    patterns,
                    body,
                }),
                _ => {}
            });
        }
        within
    }

    fn bindings(&mut self, body: &'a t::Body) {
        self.sole
            .extend(body.bindings.iter().map(SolePattern::Binding));
    }
}

/// The pattern of a binding, or the parameters of a lambda. There is no other
/// clause or arm, so these patterns must match every value.
pub(super) enum SolePattern<'a> {
    Binding(&'a t::Binding),
    Lambda {
        expression: &'a t::Expr,
        patterns: &'a [t::Pattern],
        body: &'a t::Expr,
    },
}

impl SolePattern<'_> {
    pub(super) const fn patterns(&self) -> &[t::Pattern] {
        match self {
            Self::Binding(binding) => std::slice::from_ref(&binding.pattern),
            Self::Lambda { patterns, .. } => patterns,
        }
    }

    pub(super) fn columns(&self) -> Vec<Ty> {
        match self {
            Self::Binding(binding) => vec![binding.value.ty],
            Self::Lambda { expression, .. } => match expression.ty.view() {
                View::Function(parameters, _) => parameters.to_vec(),
                _ => unreachable!("a lambda has a function type"),
            },
        }
    }

    /// Returns the code to mark in an error, which is the pattern of a binding or
    /// the `|parameters|` of a lambda.
    pub(super) fn span(&self, text: &str) -> Span {
        match self {
            Self::Binding(binding) => binding.pattern_span,
            Self::Lambda {
                expression, body, ..
            } => {
                let whole = expression.span.text(text);
                let before_body = body.span.start.saturating_sub(expression.span.start);
                let parameters = usize::try_from(before_body)
                    .ok()
                    .and_then(|before_body| whole.get(..before_body)?.rfind('|'));
                parameters.map_or(expression.span, |end| {
                    let start = usize::try_from(expression.span.start).expect("u32 fits usize");
                    Span::new(start, start + end + 1)
                })
            }
        }
    }
}
