//! Unify values at branches, match arms, and function returns.
//!
//! Only returning paths constrain a join. If all paths have type `[]`, the join
//! also has type `[]`. Delay inputs whose types may resolve to `[]`. At
//! defaulting, constrain remaining unknowns to the join type.

use super::render::rests_tags;
use super::unify::{Mismatch, OTHER_REST, Subsumption};
use super::{Cause, Checker, Marks, ModuleSite, RestFlow, TypedSite};
use super::{Ty, View};
use crate::ModuleId;
use crate::ast::Span;
use crate::diagnostic::{Advised, PassError};
use crate::hir as h;

#[derive(Clone, Debug)]
pub(super) struct Join {
    module: ModuleId,
    span: Span,
    kind: JoinKind,
    pub(super) result_ty: Ty,
    /// The first input whose type was known explains a later mismatch.
    decided_by: Option<Span>,
    /// A signature or a returning input can determine the result.
    result: JoinResult,
    waiting: usize,
    phase: JoinPhase,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JoinResult {
    Unconstrained,
    Constrained,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum JoinPhase {
    Collecting,
    Closed,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum JoinKind {
    Branches,
    Arms,
    /// The span is the type a signature gives a value with no parameters.
    Value(Span),
    /// Include the result type's span for a signed clause.
    Returns(Option<Span>),
    /// The span covers the parameters too.
    Lambda(Span),
    Expect,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum JoinConstraint {
    Unified,
    /// Widen a closed row at its result site when the signature expects a
    /// larger row.
    Subsumed(h::SiteId),
}

#[derive(Clone, Copy, Debug)]
pub(super) struct PendingJoinInput {
    pub(super) join: usize,
    module: ModuleId,
    span: Span,
    pub(super) ty: Ty,
    constraint: JoinConstraint,
}

pub(super) fn is_never(ty: &Ty) -> bool {
    matches!(ty.view(), View::Variants(tags, None) if tags.is_empty())
}

/// A pending call may diverge. A constructor or tag application constructs a
/// value.
pub(super) fn may_diverge(expression: &h::Expr) -> bool {
    match &expression.kind {
        h::ExprKind::Call(head, _) => !matches!(
            head.kind,
            h::ExprKind::Constructor(_) | h::ExprKind::Dual(_) | h::ExprKind::Tag(_)
        ),
        h::ExprKind::Method(..)
        | h::ExprKind::Member(..)
        | h::ExprKind::Associated(..)
        | h::ExprKind::Try(_)
        | h::ExprKind::If(..)
        | h::ExprKind::Match(..) => true,
        h::ExprKind::Block(body) => may_diverge(&body.result),
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum JoinResolution {
    Known,
    Flush,
}

impl Checker<'_> {
    /// A result fixed by a signature counts as a returning input.
    pub(super) fn join(
        &mut self,
        module: ModuleId,
        span: Span,
        kind: JoinKind,
        result_ty: Ty,
    ) -> usize {
        let result = if matches!(self.env.infer.resolve(result_ty).view(), View::Var(_)) {
            JoinResult::Unconstrained
        } else {
            JoinResult::Constrained
        };
        self.work.joins.push(Join {
            module,
            span,
            kind,
            result_ty,
            decided_by: None,
            result,
            waiting: 0,
            phase: JoinPhase::Collecting,
        });
        self.work.joins.len() - 1
    }

    pub(super) fn return_kind(&self) -> JoinKind {
        match self.work.signature {
            Some(signature) if signature.result != h::Type::Hole => match signature.source {
                h::SignatureSource::Written { result, .. } if signature.parameters.is_empty() => {
                    JoinKind::Value(result)
                }
                h::SignatureSource::Written { result, .. } => JoinKind::Returns(Some(result)),
                h::SignatureSource::Expect => JoinKind::Expect,
                h::SignatureSource::Implied => JoinKind::Returns(None),
            },
            _ => JoinKind::Returns(None),
        }
    }

    pub(super) fn join_type(&self, join: usize) -> Ty {
        self.work.joins[join].result_ty
    }

    /// An early `Err` counts as a returning input even though `?` continues
    /// with the success value.
    pub(super) fn record_return_input(&mut self, join: usize) {
        self.work.joins[join].result = JoinResult::Constrained;
    }

    /// Skip a diverging input and defer one that may still diverge.
    pub(super) fn add_join_input(
        &mut self,
        join: usize,
        module: ModuleId,
        expression: &h::Expr,
        ty: &Ty,
        constraint: JoinConstraint,
    ) -> Result<(), PassError> {
        let resolved = self.env.infer.resolve(ty);
        if is_never(&resolved) {
            return Ok(());
        }
        self.record_cause(module, expression, ty, Cause::Join(join));
        if matches!(resolved.view(), View::Var(_)) && may_diverge(expression) {
            self.work.joins[join].waiting += 1;
            self.work.pending_join_inputs.push(Some(PendingJoinInput {
                join,
                module,
                span: expression.span,
                ty: *ty,
                constraint,
            }));
            return Ok(());
        }
        let input = PendingJoinInput {
            join,
            module,
            span: expression.span,
            ty: *ty,
            constraint,
        };
        self.constrain_input(input, |checker, result_ty, reason| {
            checker.mismatch_in(module, expression, ty, result_ty, reason)
        })
    }

    pub(super) fn close_join(&mut self, join: usize) -> Result<(), PassError> {
        self.work.joins[join].phase = JoinPhase::Closed;
        self.finalize_join(join)
    }

    fn constrain_input(
        &mut self,
        input: PendingJoinInput,
        mismatch: impl Fn(&Self, &Ty, &Mismatch) -> PassError,
    ) -> Result<(), PassError> {
        let PendingJoinInput { join, span, ty, .. } = input;
        let is_known = !matches!(self.env.infer.resolve(ty).view(), View::Var(_));
        self.work.joins[join].result = JoinResult::Constrained;
        let result_ty = self.work.joins[join].result_ty;
        let joined = match input.constraint {
            JoinConstraint::Unified => self.env.infer.unify(ty, result_ty).map(|()| None),
            JoinConstraint::Subsumed(site) => self
                .env
                .infer
                .subsume(ty, result_ty)
                .map(|subsumption| Some((site, subsumption))),
        };
        let subsumed = joined.map_err(|reason| {
            let error = mismatch(self, &result_ty, &reason);
            self.input_mismatch(input, error, &reason)
        })?;
        if let Some((site, subsumption)) = subsumed {
            let flow = RestFlow {
                site,
                module: input.module,
                span,
                actual: ty,
                expected: result_ty,
            };
            self.record_subsumption(subsumption, flow);
        }
        if is_known && self.work.joins[join].decided_by.is_none() {
            self.work.joins[join].decided_by = Some(span);
        }
        Ok(())
    }

    fn input_mismatch(
        &self,
        PendingJoinInput {
            join, module, ty, ..
        }: PendingJoinInput,
        error: PassError,
        reason: &Mismatch,
    ) -> PassError {
        let Join {
            kind,
            ref result_ty,
            decided_by,
            ..
        } = self.work.joins[join];
        let is_missing_tag = matches!(reason, Mismatch::NotAmong { .. })
            || !error.advice.help.is_empty()
            || self.missing_constructor(module, &ty, result_ty).is_some();
        let title = match kind {
            JoinKind::Branches => Some("these `if` branches have incompatible types"),
            JoinKind::Arms => Some("these `is` arms have incompatible types"),
            JoinKind::Value(_) | JoinKind::Returns(_) | JoinKind::Lambda(_) | JoinKind::Expect => {
                None
            }
        };
        let error = match title {
            Some(_) if is_missing_tag => return error,
            Some(title) if decided_by.is_some() => error.retitled(title),
            _ => error,
        };
        let error = self.explain(error, module, Cause::Join(join), None);
        if !matches!(kind, JoinKind::Value(_) | JoinKind::Returns(Some(_))) {
            return error;
        }
        // Independently quantified signature tails cannot unify.
        let error = if matches!(reason, Mismatch::Reason(OTHER_REST)) {
            let row = if rests_tags(self.env.infer.resolve(result_ty)) {
                "row"
            } else {
                "record"
            };
            error.help(format!(
                "write `_` as the return type to let the compiler infer the {row}'s rest"
            ))
        } else {
            error
        };
        if is_never(&self.env.infer.resolve(result_ty)) {
            error.help(super::NEVER_RETURNS_HELP)
        } else {
            error
        }
    }

    /// Widen a value at its result site now, or once its row's rest is
    /// decided.
    pub(super) fn record_subsumption(&mut self, subsumption: Subsumption, flow: RestFlow) {
        match subsumption {
            Subsumption::Exact => {}
            Subsumption::Widened => self.work.widenings.push(TypedSite {
                site: flow.site,
                ty: flow.expected,
            }),
            Subsumption::Undecided => self.work.rest_flows.push(flow),
        }
    }

    /// Decide each body's rest, and widen each value whose rest closed.
    pub(super) fn settle_rest_flows(&mut self) -> Result<(), PassError> {
        self.env.infer.settle_body_rests();
        for flow in std::mem::take(&mut self.work.rest_flows) {
            let RestFlow {
                site,
                module,
                span,
                actual,
                expected,
            } = flow;
            let widened = self
                .env
                .infer
                .widens(actual, expected)
                .map_err(|reason| self.mismatch(module, span, &actual, &expected, &reason))?;
            if widened {
                self.work.widenings.push(TypedSite { site, ty: expected });
            }
        }
        Ok(())
    }

    /// The expression whose own cause explains a join that no input decided.
    pub(super) fn outer_span(&self, join: usize) -> Option<Span> {
        match self.work.joins[join].kind {
            JoinKind::Branches | JoinKind::Arms => Some(self.work.joins[join].span),
            JoinKind::Lambda(span) => Some(span),
            JoinKind::Value(_) | JoinKind::Returns(_) | JoinKind::Expect => None,
        }
    }

    pub(super) fn explain_join(&self, error: PassError, join: usize) -> PassError {
        let Join {
            module,
            kind,
            decided_by,
            ..
        } = self.work.joins[join];
        match (kind, decided_by, self.outer_span(join)) {
            (JoinKind::Expect, ..) => error.note("`expect` takes a `Bool`"),
            (JoinKind::Value(written), ..) => {
                error.also(module, written, "expected because of this type")
            }
            (JoinKind::Returns(Some(written)), ..) => {
                error.also(module, written, "expected because of this return type")
            }
            (_, Some(input), _) => error.also(module, input, "expected because of this"),
            (_, None, Some(span)) => {
                self.explain_recorded(error, ModuleSite { module, span }, None)
            }
            (_, None, None) => error,
        }
    }

    /// A completed join with no returning inputs has type `[]`.
    fn finalize_join(&mut self, join: usize) -> Result<(), PassError> {
        let Join {
            module,
            span,
            ref result_ty,
            result,
            waiting,
            phase,
            ..
        } = self.work.joins[join];
        if phase != JoinPhase::Closed || waiting > 0 || result == JoinResult::Constrained {
            return Ok(());
        }
        let result_ty = *result_ty;
        let never_ty = Ty::variants(Vec::new(), None);
        self.unify_at(module, span, &never_ty, &result_ty)
    }

    /// Settle known inputs. In the final pass, constrain unresolved inputs to
    /// the join type.
    pub(super) fn resolve_join_inputs(
        &mut self,
        marks: Marks,
        resolution: JoinResolution,
    ) -> Result<bool, PassError> {
        let mut progress = false;
        loop {
            let mut moved = false;
            for index in marks.join_inputs..self.work.pending_join_inputs.len() {
                let Some(input) = self.work.pending_join_inputs[index] else {
                    continue;
                };
                let resolved = self.env.infer.resolve(input.ty);
                if matches!(resolved.view(), View::Var(_)) && resolution == JoinResolution::Known {
                    continue;
                }
                self.work.pending_join_inputs[index] = None;
                self.work.joins[input.join].waiting -= 1;
                if !is_never(&resolved) {
                    self.constrain_input(input, |checker, result_ty, reason| {
                        checker.mismatch(input.module, input.span, &input.ty, result_ty, reason)
                    })?;
                }
                self.finalize_join(input.join)?;
                moved = true;
            }
            if !moved {
                return Ok(progress);
            }
            progress = true;
        }
    }
}
