//! Unify values at branches, match arms, and function returns.
//!
//! Only returning paths constrain a join. If all paths have type `[]`, the join
//! also has type `[]`. Delay inputs whose types may resolve to `[]`. At
//! defaulting, constrain remaining unknowns to the join type.

use super::render::{TypePair, rests_tags, show, show_pair};
use super::unify::{Mismatch, OTHER_REST};
use super::{Checker, Marks};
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
    /// Keep input order so mismatches can point to an earlier branch.
    inputs: Vec<JoinInput>,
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
struct JoinInput {
    span: Span,
    ty: Ty,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum JoinKind {
    Branches,
    /// The span identifies the matched value.
    Arms(Span),
    /// Include the result type's span for a signed clause.
    Returns(Option<Span>),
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
        let result = if matches!(self.infer.resolve(result_ty).view(), View::Var(_)) {
            JoinResult::Unconstrained
        } else {
            JoinResult::Constrained
        };
        self.joins.push(Join {
            module,
            span,
            kind,
            result_ty,
            inputs: Vec::new(),
            result,
            waiting: 0,
            phase: JoinPhase::Collecting,
        });
        self.joins.len() - 1
    }

    pub(super) fn join_type(&self, join: usize) -> Ty {
        self.joins[join].result_ty
    }

    /// An early `Err` counts as a returning input even though `?` continues
    /// with the success value.
    pub(super) fn record_return_input(&mut self, join: usize) {
        self.joins[join].result = JoinResult::Constrained;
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
        let resolved = self.infer.resolve(ty);
        if is_never(&resolved) {
            return Ok(());
        }
        if matches!(resolved.view(), View::Var(_)) && may_diverge(expression) {
            self.joins[join].waiting += 1;
            self.pending_join_inputs.push(Some(PendingJoinInput {
                join,
                module,
                span: expression.span,
                ty: *ty,
                constraint,
            }));
            return Ok(());
        }
        self.constrain_input(join, module, expression.span, ty, constraint)
    }

    pub(super) fn close_join(&mut self, join: usize) -> Result<(), PassError> {
        self.joins[join].phase = JoinPhase::Closed;
        self.finalize_join(join)
    }

    fn constrain_input(
        &mut self,
        join: usize,
        module: ModuleId,
        span: Span,
        ty: &Ty,
        constraint: JoinConstraint,
    ) -> Result<(), PassError> {
        self.joins[join].result = JoinResult::Constrained;
        let result_ty = self.joins[join].result_ty;
        match constraint {
            JoinConstraint::Unified => self
                .infer
                .unify(ty, result_ty)
                .map_err(|reason| self.input_mismatch(join, module, span, ty, &reason))?,
            JoinConstraint::Subsumed(site) => {
                let widened = self
                    .infer
                    .subsume(ty, result_ty)
                    .map_err(|reason| self.input_mismatch(join, module, span, ty, &reason))?;
                if widened {
                    self.widenings.push(super::TypedSite {
                        site,
                        ty: result_ty,
                    });
                }
            }
        }
        self.joins[join].inputs.push(JoinInput { span, ty: *ty });
        Ok(())
    }

    /// Point to the preceding branch, arms, or signature that fixed the
    /// expected type.
    fn input_mismatch(
        &self,
        join: usize,
        module: ModuleId,
        span: Span,
        ty: &Ty,
        reason: &Mismatch,
    ) -> PassError {
        let Join {
            module: at,
            kind,
            ref result_ty,
            ref inputs,
            ..
        } = self.joins[join];
        let error = self.mismatch(module, span, ty, result_ty, reason);
        let shown = |ty: &Ty| show(self.infer.resolve(ty), self.symbols);
        let among = matches!(reason, Mismatch::NotAmong { .. })
            || self.missing_constructor(ty, result_ty).is_some();
        match kind {
            JoinKind::Branches if !among => match inputs.first() {
                Some(first) => error
                    .retitled("`if` and `else` have incompatible types")
                    .also(at, first.span, "expected because of this"),
                None => error,
            },
            JoinKind::Arms(tested) if !among => inputs.iter().fold(
                error.retitled("`is` arms have incompatible types").also(
                    at,
                    tested,
                    "`is` arms have incompatible types",
                ),
                |error, arm| {
                    error.also(
                        at,
                        arm.span,
                        format!("this is found to be of type `{}`", shown(&arm.ty)),
                    )
                },
            ),
            JoinKind::Returns(Some(written)) => {
                let TypePair { expected, .. } = show_pair(
                    self.infer.resolve(result_ty),
                    self.infer.resolve(ty),
                    self.symbols,
                );
                let error = error.also(
                    at,
                    written,
                    format!("expected `{expected}` because of return type"),
                );
                // Independently quantified signature tails cannot unify.
                let error = if matches!(reason, Mismatch::Reason(OTHER_REST)) {
                    let row = if rests_tags(self.infer.resolve(result_ty)) {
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
                if is_never(&self.infer.resolve(result_ty)) {
                    error.help(
                        "end the body with a call that never returns, such as `host.exit!(0)`",
                    )
                } else {
                    error
                }
            }
            JoinKind::Branches | JoinKind::Arms(_) | JoinKind::Returns(None) => error,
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
        } = self.joins[join];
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
            for index in marks.join_inputs..self.pending_join_inputs.len() {
                let Some(input) = self.pending_join_inputs[index] else {
                    continue;
                };
                let resolved = self.infer.resolve(input.ty);
                if matches!(resolved.view(), View::Var(_)) && resolution == JoinResolution::Known {
                    continue;
                }
                self.pending_join_inputs[index] = None;
                self.joins[input.join].waiting -= 1;
                if !is_never(&resolved) {
                    self.constrain_input(
                        input.join,
                        input.module,
                        input.span,
                        &input.ty,
                        input.constraint,
                    )?;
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
