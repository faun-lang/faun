//! Expand record builders into pairwise calls.
//!
//! A function with shape `(F(a, e), F(b, e), (a, b) -> c) -> F(c, e)` can build
//! a record. For example, `Result.map2({x: rx, y: ry})` becomes a call with
//! `rx`, `ry`, and a lambda building the record from their values. Each
//! additional field combines with the partial record. Fields evaluate once in
//! source order.

use rustc_hash::FxHashSet as HashSet;

use crate::Symbol;
use crate::context::Context;
use crate::hir as h;

/// Recognize pairings from earlier modules and signatures whose aliases are
/// already expanded.
pub(crate) fn desugar(
    mut program: h::Program,
    cx: &mut Context,
    pairings: &mut HashSet<Symbol>,
) -> h::Program {
    pairings.extend(self::pairings(&program.modules));
    if pairings.is_empty() {
        return program;
    }
    let sites = &mut cx.sites;
    for module in &mut program.modules {
        for item in &mut module.items {
            match item {
                h::Item::Clause(clause) => clause_builders(clause, pairings, sites),
                h::Item::Data(data) => {
                    for method in &mut data.methods {
                        if let h::MethodItem::Clause(clause) = method {
                            clause_builders(clause, pairings, sites);
                        }
                    }
                }
                h::Item::Signature(_) => {}
            }
        }
    }
    program
}

fn pairings(modules: &[h::Module]) -> HashSet<Symbol> {
    let signatures = modules
        .iter()
        .flat_map(|module| &module.items)
        .flat_map(|item| {
            let own: Box<dyn Iterator<Item = &h::SignatureDecl>> = match item {
                h::Item::Signature(signature) => Box::new(std::iter::once(signature)),
                h::Item::Data(data) => {
                    Box::new(data.methods.iter().filter_map(|method| match method {
                        h::MethodItem::Signature(signature) => Some(signature),
                        h::MethodItem::Clause(_) => None,
                    }))
                }
                h::Item::Clause(_) => Box::new(std::iter::empty()),
            };
            own
        });
    signatures
        .filter(|signature| pairs(signature))
        .map(|signature| signature.name)
        .collect()
}

fn pairs(signature: &h::SignatureDecl) -> bool {
    let [
        h::Type::Named(shape, first),
        h::Type::Named(other, second),
        h::Type::Function(combined, _, combined_result),
    ] = signature.parameters.as_slice()
    else {
        return false;
    };
    let h::Type::Named(result, produced) = &signature.result else {
        return false;
    };
    let (
        Some((h::Type::Variable(a), rest)),
        Some((h::Type::Variable(b), other_rest)),
        Some((h::Type::Variable(c), result_rest)),
    ) = (
        first.split_first(),
        second.split_first(),
        produced.split_first(),
    )
    else {
        return false;
    };
    shape == other
        && shape == result
        && a != b
        && rest == other_rest
        && rest == result_rest
        && combined.as_slice() == [h::Type::Variable(*a), h::Type::Variable(*b)]
        && **combined_result == h::Type::Variable(*c)
}

fn clause_builders(clause: &mut h::Clause, pairings: &HashSet<Symbol>, sites: &mut h::Sites) {
    let mut builder = Builder {
        pairings,
        sites,
        next: clause.locals,
    };
    if let Some(guard) = &mut clause.guard {
        builder.expr(guard);
    }
    for expression in clause.body.exprs_mut() {
        builder.expr(expression);
    }
    clause.locals = builder.next;
}

struct Builder<'a> {
    sites: &'a mut h::Sites,
    pairings: &'a HashSet<Symbol>,
    next: u32,
}

impl Builder<'_> {
    const fn fresh(&mut self) -> h::LocalId {
        let local = h::LocalId(self.next);
        self.next = self.next.checked_add(1).expect("fewer than 2^32 locals");
        local
    }

    fn expr(&mut self, expression: &mut h::Expr) {
        expression.for_each_child_mut(|inner| self.expr(inner));
        if let h::ExprKind::Call(head, arguments) = &expression.kind
            && let Some(built) = self.built(expression.span, head, arguments)
        {
            expression.kind = built;
        }
    }

    /// Builder syntax requires a record literal with at least two fields.
    fn built(
        &mut self,
        span: crate::ast::Span,
        head: &h::Expr,
        arguments: &[h::Expr],
    ) -> Option<h::ExprKind> {
        let h::ExprKind::Global(function) = head.kind else {
            return None;
        };
        let [
            h::Expr {
                kind: h::ExprKind::Record(fields),
                ..
            },
        ] = arguments
        else {
            return None;
        };
        if !self.pairings.contains(&function) || fields.len() < 2 {
            return None;
        }
        let names: Vec<Symbol> = fields.iter().map(|(name, _)| *name).collect();
        let first = self.first_pair(span, &names[..2]);
        let mut built = h::ExprKind::Call(
            Box::new(self.sites.expr(span, head.kind.clone())),
            vec![fields[0].1.clone(), fields[1].1.clone(), first],
        );
        for count in 2..fields.len() {
            let combine = self.next_pair(span, &names[..count], names[count]);
            let so_far = self.sites.expr(span, built);
            built = h::ExprKind::Call(
                Box::new(self.sites.expr(span, head.kind.clone())),
                vec![so_far, fields[count].1.clone(), combine],
            );
        }
        Some(built)
    }

    fn first_pair(&mut self, span: crate::ast::Span, names: &[Symbol]) -> h::Expr {
        let (first, second) = (self.fresh(), self.fresh());
        let record = h::ExprKind::Record(vec![
            (names[0], self.sites.expr(span, h::ExprKind::Local(first))),
            (names[1], self.sites.expr(span, h::ExprKind::Local(second))),
        ]);
        let record = self.sites.expr(span, record);
        self.sites.expr(
            span,
            h::ExprKind::Lambda(
                vec![h::Pattern::Bind(first), h::Pattern::Bind(second)],
                Box::new(record),
            ),
        )
    }

    /// Keep existing fields by projecting them from the partial record.
    fn next_pair(&mut self, span: crate::ast::Span, earlier: &[Symbol], added: Symbol) -> h::Expr {
        let (so_far, value) = (self.fresh(), self.fresh());
        let mut rebuilt = Vec::with_capacity(earlier.len() + 1);
        for &name in earlier {
            let read = self.sites.expr(span, h::ExprKind::Local(so_far));
            rebuilt.push((
                name,
                self.sites
                    .expr(span, h::ExprKind::Member(Box::new(read), name)),
            ));
        }
        rebuilt.push((added, self.sites.expr(span, h::ExprKind::Local(value))));
        let record = self.sites.expr(span, h::ExprKind::Record(rebuilt));
        self.sites.expr(
            span,
            h::ExprKind::Lambda(
                vec![h::Pattern::Bind(so_far), h::Pattern::Bind(value)],
                Box::new(record),
            ),
        )
    }
}
