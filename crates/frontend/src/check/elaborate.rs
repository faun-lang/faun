//! Attach inference decisions to typed HIR before releasing resolved syntax.

use super::builders::Build;
use super::{Facts, Reading, Ty};
use crate::Symbol;
use crate::ast::{BinaryOp, Span};
use crate::blessed::{self, PreludeIds};
use crate::hir as h;
use crate::typed as t;

pub(super) fn finish(
    program: crate::declarations::Program,
    mut facts: Facts,
    prelude: &PreludeIds,
    sites: &mut h::Sites,
) -> t::Program {
    let mut members = std::mem::take(&mut facts.unsigned_members);
    let narrowed = std::mem::take(&mut facts.narrowed);
    let mut elaborator = Elaborator {
        facts,
        prelude,
        sites,
        next_local: 0,
    };
    let functions = program
        .functions
        .into_iter()
        .map(|function| {
            if let (Some(owner), Some(signature)) = (function.owner, &function.signature) {
                members.insert((owner, signature.spelling), function.name);
            }
            let span = function.clauses.first().map_or_else(
                || {
                    function
                        .signature
                        .as_ref()
                        .expect("a bodyless declaration has a signature")
                        .span
                },
                |clause| clause.span,
            );
            let definition = if function.clauses.is_empty() {
                t::Definition::External(
                    function
                        .signature
                        .expect("a bodyless declaration has a signature")
                        .spelling,
                )
            } else {
                t::Definition::Body(
                    function
                        .clauses
                        .into_iter()
                        .map(|clause| elaborator.clause(clause))
                        .collect(),
                )
            };
            t::Function {
                module: function.module,
                span,
                name: function.name,
                scheme: elaborator
                    .facts
                    .values
                    .remove(&function.name)
                    .expect("every definition has a scheme"),
                definition,
            }
        })
        .collect();
    t::Program {
        functions,
        data: program.data,
        members,
        narrowed,
    }
}

struct Elaborator<'a> {
    facts: Facts,
    prelude: &'a PreludeIds,
    sites: &'a mut h::Sites,
    /// The next local the clause being elaborated has not numbered.
    next_local: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemberAccess {
    Call,
    Bare,
}

impl Elaborator<'_> {
    fn clause(&mut self, clause: h::Clause) -> t::Clause {
        let super::ClauseSignature { signature, bounds } = self.facts.clauses[&clause.site].clone();
        self.next_local = clause.locals;
        let patterns = clause
            .patterns
            .into_iter()
            .map(|p| self.pattern(p))
            .collect();
        let guard = clause.guard.map(|expr| self.expr(expr));
        let body = self.body(clause.body);
        t::Clause {
            span: clause.span,
            signature,
            bounds,
            patterns,
            pattern_spans: clause.pattern_spans,
            guard,
            body,
            locals: self.next_local,
            effects: clause.effects,
        }
    }

    const fn fresh_local(&mut self) -> h::LocalId {
        let local = h::LocalId(self.next_local);
        self.next_local = self
            .next_local
            .checked_add(1)
            .expect("fewer than 2^32 locals");
        local
    }

    /// Write out a record builder as its calls. The record is bound once,
    /// the first call pairs its first two fields, and each later call
    /// pairs the record so far with the next field.
    fn built(
        &mut self,
        span: Span,
        function: Symbol,
        argument: h::Expr,
        build: &Build,
    ) -> t::ExprKind {
        let bound = self.fresh_local();
        let argument = self.expr(argument);
        let pattern_span = argument.span;
        let read = |this: &mut Self, at: usize| {
            let (name, ty) = build.fields[at];
            let whole = this.generated(span, build.record, t::ExprKind::Local(bound));
            this.generated(span, ty, t::ExprKind::Project(Box::new(whole), name))
        };
        let mut so_far = read(self, 0);
        for (step, added) in build.steps.iter().zip(1..) {
            let (whole, value) = (self.fresh_local(), self.fresh_local());
            let mut fields = Vec::with_capacity(added + 1);
            if added == 1 {
                let first = self.generated(span, step.so_far, t::ExprKind::Local(whole));
                fields.push((build.fields[0].0, first));
            } else {
                for ((name, _), ty) in build.fields[..added].iter().zip(&step.kept) {
                    let read = self.generated(span, step.so_far, t::ExprKind::Local(whole));
                    let kept = t::ExprKind::Project(Box::new(read), *name);
                    fields.push((*name, self.generated(span, *ty, kept)));
                }
            }
            let added_value = self.generated(span, step.added, t::ExprKind::Local(value));
            fields.push((build.fields[added].0, added_value));
            let record = self.generated(span, step.built, t::ExprKind::Record(fields));
            let combine = t::ExprKind::Lambda(
                vec![t::Pattern::Bind(whole), t::Pattern::Bind(value)],
                Box::new(record),
            );
            let combine = self.generated(span, step.combine, combine);
            let callee = self.generated(span, step.function, t::ExprKind::Function(function));
            let field = read(self, added);
            let call = t::ExprKind::Call(Box::new(callee), vec![so_far, field, combine]);
            so_far = self.generated(span, step.result, call);
        }
        t::ExprKind::Block(Box::new(t::Body {
            bindings: vec![t::Binding {
                pattern: t::Pattern::Bind(bound),
                pattern_span,
                value: argument,
            }],
            result: so_far,
        }))
    }

    fn body(&mut self, body: h::Body) -> t::Body {
        t::Body {
            bindings: body
                .bindings
                .into_iter()
                .map(|binding| t::Binding {
                    pattern: self.pattern(binding.pattern),
                    pattern_span: binding.pattern_span,
                    value: self.expr(binding.value),
                })
                .collect(),
            result: self.expr(body.result),
        }
    }

    fn pattern(&self, pattern: h::Pattern) -> t::Pattern {
        match pattern {
            h::Pattern::Wild => t::Pattern::Wild,
            h::Pattern::Bind(local) => t::Pattern::Bind(local),
            h::Pattern::Constructor(name, fields) => {
                t::Pattern::Constructor(name, fields.into_iter().map(|p| self.pattern(p)).collect())
            }
            h::Pattern::Tag(name, fields) => {
                t::Pattern::Tag(name, fields.into_iter().map(|p| self.pattern(p)).collect())
            }
            h::Pattern::Dual(dual, fields) => {
                let fields = fields.into_iter().map(|p| self.pattern(p)).collect();
                match self.facts.readings[&dual.site] {
                    Reading::Constructor(name) => t::Pattern::Constructor(name, fields),
                    Reading::Tag(name) => t::Pattern::Tag(name, fields),
                }
            }
            h::Pattern::Number {
                magnitude,
                sign,
                notation,
            } => t::Pattern::Number {
                magnitude,
                sign,
                notation,
            },
            h::Pattern::Range(low, high) => t::Pattern::Range(low, high),
            h::Pattern::String(bytes) => t::Pattern::String(bytes),
            h::Pattern::List(elements, rest) => t::Pattern::List(
                elements.into_iter().map(|p| self.pattern(p)).collect(),
                rest.map(|p| Box::new(self.pattern(*p))),
            ),
            h::Pattern::Ending(front, last) => t::Pattern::Ending(
                Box::new(self.pattern(*front)),
                last.into_iter().map(|p| self.pattern(p)).collect(),
            ),
            h::Pattern::Record(fields, open) => t::Pattern::Record(
                fields
                    .into_iter()
                    .map(|(name, p)| (name, self.pattern(p)))
                    .collect(),
                open,
            ),
            h::Pattern::Tuple(members) => {
                t::Pattern::Tuple(members.into_iter().map(|p| self.pattern(p)).collect())
            }
            h::Pattern::Or(alternatives) => {
                t::Pattern::Or(alternatives.into_iter().map(|p| self.pattern(p)).collect())
            }
            h::Pattern::As(local, pattern) => {
                t::Pattern::As(local, Box::new(self.pattern(*pattern)))
            }
        }
    }

    /// Distinguish bare member access from a call so specialization can choose
    /// a field.
    fn target(&self, site: h::SiteId, access: MemberAccess) -> t::Target {
        if let Some(super::BoundMember { owner, member }) = self.facts.bound_sites.get(&site) {
            t::Target::Bound {
                owner: *owner,
                member: *member,
                bare: access == MemberAccess::Bare,
            }
        } else {
            t::Target::Direct(self.facts.methods[&site])
        }
    }

    const fn generated(&mut self, span: Span, ty: Ty, kind: t::ExprKind) -> t::Expr {
        t::Expr {
            site: self.sites.fresh(),
            span,
            ty,
            kind,
        }
    }

    fn expr(&mut self, expression: h::Expr) -> t::Expr {
        let (site, span) = (expression.site, expression.span);
        let expression = self.written_expr(expression);
        if let Some(target) = self.facts.widenings.get(&site) {
            let target = *target;
            self.generated(span, target, t::ExprKind::Widen(Box::new(expression)))
        } else {
            expression
        }
    }

    fn written_expr(&mut self, expression: h::Expr) -> t::Expr {
        let h::Expr { site, span, kind } = expression;
        let ty = *self
            .facts
            .expressions
            .get(site)
            .expect("checking records each expression's type");
        let kind = if let Some(unshown) = self.facts.unshown.get(&site) {
            // A failed expectation without `to_str` displays the type name
            // after a null byte.
            let named = [&[0u8][..], unshown.as_bytes()].concat();
            t::ExprKind::Literal(blessed::string(&named, self.prelude))
        } else if let Some(literal) = self.facts.literals.get(site) {
            t::ExprKind::Literal(literal.clone())
        } else if let Some(numeral) = self.facts.deferred_numerals.get(site) {
            t::ExprKind::Numeral(numeral.clone())
        } else {
            match kind {
                h::ExprKind::Block(body) => t::ExprKind::Block(Box::new(self.body(*body))),
                h::ExprKind::Local(local) => t::ExprKind::Local(local),
                h::ExprKind::Global(name) => t::ExprKind::Function(name),
                h::ExprKind::Constructor(name) | h::ExprKind::Tag(name) => {
                    t::ExprKind::Constructor(name)
                }
                h::ExprKind::Dual(dual) => {
                    let (Reading::Constructor(name) | Reading::Tag(name)) =
                        self.facts.readings[&dual.site];
                    t::ExprKind::Constructor(name)
                }
                h::ExprKind::Associated(..) => {
                    t::ExprKind::Method(self.target(site, MemberAccess::Call), Vec::new())
                }
                h::ExprKind::Number(_) | h::ExprKind::Character(_) | h::ExprKind::Decimal(..) => {
                    unreachable!("every numeral was elaborated or deferred")
                }
                h::ExprKind::String(parts) => {
                    let mut pieces = Vec::new();
                    for part in parts {
                        match part {
                            h::StringPart::Text(bytes) if bytes.is_empty() => {}
                            h::StringPart::Text(bytes) => {
                                let literal = blessed::string(&bytes, self.prelude);
                                pieces.push(self.generated(
                                    span,
                                    ty,
                                    t::ExprKind::Literal(literal),
                                ));
                            }
                            h::StringPart::Splice(value) => pieces.push(self.expr(value)),
                        }
                    }
                    let mut pieces = pieces.into_iter();
                    let mut joined = pieces.next().expect("an interpolated string has a splice");
                    for piece in pieces {
                        joined = self.generated(
                            span,
                            ty,
                            t::ExprKind::Method(
                                t::Target::Direct(self.prelude.str_concat),
                                vec![joined, piece],
                            ),
                        );
                    }
                    return joined;
                }
                h::ExprKind::List(elements, Some(rest)) if elements.is_empty() => {
                    return self.expr(*rest);
                }
                h::ExprKind::List(elements, rest) => t::ExprKind::List(
                    elements.into_iter().map(|e| self.expr(e)).collect(),
                    rest.map(|rest| Box::new(self.expr(*rest))),
                ),
                h::ExprKind::Record(fields) => t::ExprKind::Record(
                    fields
                        .into_iter()
                        .map(|(name, value)| (name, self.expr(value)))
                        .collect(),
                ),
                h::ExprKind::Update(base, fields) => t::ExprKind::Update(
                    Box::new(self.expr(*base)),
                    fields
                        .into_iter()
                        .map(|(name, value)| (name, self.expr(value)))
                        .collect(),
                ),
                h::ExprKind::Tuple(members) => {
                    t::ExprKind::Tuple(members.into_iter().map(|e| self.expr(e)).collect())
                }
                h::ExprKind::Lambda(patterns, body) => t::ExprKind::Lambda(
                    patterns.into_iter().map(|p| self.pattern(p)).collect(),
                    Box::new(self.expr(*body)),
                ),
                h::ExprKind::Call(head, mut arguments)
                    if let h::ExprKind::Global(function) = head.kind
                        && let Some(build) = self.facts.builds.remove(&site) =>
                {
                    let argument = arguments.pop().expect("a builder has one argument");
                    self.built(span, function, argument, &build)
                }
                h::ExprKind::Call(head, arguments) => {
                    let arguments = arguments.into_iter().map(|e| self.expr(e)).collect();
                    match &head.kind {
                        h::ExprKind::Associated(..) => {
                            t::ExprKind::Method(self.target(site, MemberAccess::Call), arguments)
                        }
                        h::ExprKind::Constructor(name) | h::ExprKind::Tag(name) => {
                            t::ExprKind::Construct(*name, arguments)
                        }
                        h::ExprKind::Dual(dual) => {
                            let (Reading::Constructor(name) | Reading::Tag(name)) =
                                self.facts.readings[&dual.site];
                            t::ExprKind::Construct(name, arguments)
                        }
                        _ => t::ExprKind::Call(Box::new(self.expr(*head)), arguments),
                    }
                }
                h::ExprKind::Member(receiver, _) => {
                    let receiver = self.expr(*receiver);
                    match self.facts.projections.get(&site) {
                        Some(field) => t::ExprKind::Project(Box::new(receiver), *field),
                        None => t::ExprKind::Method(
                            self.target(site, MemberAccess::Bare),
                            vec![receiver],
                        ),
                    }
                }
                h::ExprKind::Method(receiver, _, _, arguments) if self.sites.is_spliced(site) => {
                    debug_assert!(
                        arguments.is_empty(),
                        "a splice's `to_str` takes no arguments"
                    );
                    let target = self.target(site, MemberAccess::Call);
                    t::ExprKind::Spliced(target, Box::new(self.expr(*receiver)))
                }
                h::ExprKind::Method(receiver, _, _, arguments) => {
                    let target = self.target(site, MemberAccess::Call);
                    let arguments = std::iter::once(*receiver)
                        .chain(arguments)
                        .map(|e| self.expr(e))
                        .collect();
                    t::ExprKind::Method(target, arguments)
                }
                h::ExprKind::Try(value) => t::ExprKind::Try(Box::new(self.expr(*value))),
                h::ExprKind::Return(value) => t::ExprKind::Return(Box::new(self.expr(*value))),
                h::ExprKind::Is(test) => {
                    let h::Test { value, pattern, .. } = *test;
                    t::ExprKind::Is(Box::new(self.expr(value)), self.pattern(pattern))
                }
                h::ExprKind::Match(value, arms) => t::ExprKind::Match(
                    Box::new(self.expr(*value)),
                    arms.into_iter()
                        .map(|arm| t::Arm {
                            pattern: self.pattern(arm.pattern),
                            pattern_span: arm.pattern_span,
                            guard: arm.guard.map(|guard| self.expr(guard)),
                            body: self.expr(arm.body),
                        })
                        .collect(),
                ),
                h::ExprKind::If(condition, yes, no) => t::ExprKind::If(
                    Box::new(self.expr(*condition)),
                    Box::new(self.expr(*yes)),
                    Box::new(self.expr(*no)),
                ),
                h::ExprKind::Unary(_, value) => t::ExprKind::Method(
                    self.target(site, MemberAccess::Call),
                    vec![self.expr(*value)],
                ),
                h::ExprKind::Binary(BinaryOp::And | BinaryOp::Or, left, right) => {
                    let target = self.target(site, MemberAccess::Call);
                    let left = Box::new(self.expr(*left));
                    let right = Box::new(self.expr(*right));
                    t::ExprKind::Connective(target, left, right)
                }
                h::ExprKind::Binary(operator, left, right) => {
                    let target = self.target(site, MemberAccess::Call);
                    let arguments = vec![self.expr(*left), self.expr(*right)];
                    let call = t::ExprKind::Method(target, arguments);
                    let view = match operator {
                        BinaryOp::Less => Some((self.prelude.order, self.prelude.order_lt)),
                        BinaryOp::LessEqual => Some((self.prelude.order, self.prelude.order_le)),
                        BinaryOp::Greater => Some((self.prelude.order, self.prelude.order_gt)),
                        BinaryOp::GreaterEqual => Some((self.prelude.order, self.prelude.order_ge)),
                        BinaryOp::NotEqual => Some((self.prelude.bool_, self.prelude.bool_not)),
                        _ => None,
                    };
                    if let Some((comparison_type, view)) = view {
                        let compared =
                            self.generated(span, Ty::named(comparison_type, Vec::new()), call);
                        t::ExprKind::Method(t::Target::Direct(view), vec![compared])
                    } else {
                        call
                    }
                }
            }
        };
        t::Expr {
            site,
            span,
            ty,
            kind,
        }
    }
}
