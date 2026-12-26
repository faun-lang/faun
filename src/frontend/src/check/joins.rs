//! Unifies the values of branches, match arms and function returns.
//!
//! Each `if`, `is` and body has a join, and the values it can return are the
//! inputs of the join. A path that never returns, such as one that calls
//! `host.exit!`, has the type `[]` and is ignored. If every path has that type,
//! the join has it too.
//!
//! An input whose type could still resolve to `[]` is delayed. At defaulting,
//! the inputs that are still unknown are unified with the join's type.

use super::render::rigid_rest;
use super::unify::Mismatch;
use super::{Cause, Checker, Marks, ModuleSite};
use super::{Ty, View};
use crate::ast::Span;
use crate::diagnostic::PassError;
use crate::hir as h;
use crate::{ModuleId, Symbol};
use faun_diagnostics::types::{self, Choice, Conflict, Expectation, Signed};
use faun_diagnostics::{programs, returns};

#[derive(Clone, Debug)]
pub(super) struct Join {
    module: ModuleId,
    span: Span,
    kind: JoinKind,
    pub(super) result_ty: Ty,
    /// The first input whose type was known. It explains a later mismatch.
    decided_by: Option<Span>,
    /// The first `?` that can return an `Error` to this join.
    tried: Option<Span>,
    /// Whether a signature or a returning input has determined the result type.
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
    /// The value of a signed definition with no parameters.
    Value(WrittenResult),
    /// The value that a clause returns, with the result type in its signature
    /// if there is one.
    Returns(Option<WrittenResult>),
    /// The span covers the parameters too.
    Lambda(Span),
    /// A `main!`, whose type the host gives.
    Main,
    Expect,
}

/// The result type in the signature of the definition `name`.
#[derive(Clone, Copy, Debug)]
pub(super) struct WrittenResult {
    name: Symbol,
    span: Span,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum JoinConstraint {
    Unified,
    /// A returned value. Its type may be a closed row that has fewer tags than
    /// the row in the signature.
    Subsumed,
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

/// Returns whether an expression could still turn out to have the type `[]`. A
/// call could, but applying a constructor or a tag always builds a value.
pub(super) fn may_diverge(expression: &h::Expr) -> bool {
    match &expression.kind {
        h::ExprKind::Call(head, _) => {
            !matches!(head.kind, h::ExprKind::Constructor(_) | h::ExprKind::Tag(_))
        }
        h::ExprKind::Method(..)
        | h::ExprKind::Member(..)
        | h::ExprKind::Associated(..)
        | h::ExprKind::Hole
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
    /// Creates a join. If a signature already gives the result type, that
    /// counts as a returning input, so the type doesn't become `[]` when no
    /// path returns.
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
            tried: None,
            result,
            waiting: 0,
            phase: JoinPhase::Collecting,
        });
        self.work.joins.len() - 1
    }

    pub(super) fn return_kind(&self) -> JoinKind {
        let Some(signature) = self.work.signature else {
            return JoinKind::Returns(None);
        };
        match signature.source {
            _ if signature.result == h::Type::Hole => JoinKind::Returns(None),
            h::SignatureSource::Written { result: span, .. } => {
                let name = signature.name;
                let result = WrittenResult { name, span };
                if signature.parameters.is_empty() {
                    JoinKind::Value(result)
                } else {
                    JoinKind::Returns(Some(result))
                }
            }
            h::SignatureSource::Expect => JoinKind::Expect,
            h::SignatureSource::Implied => JoinKind::Main,
        }
    }

    pub(super) fn is_expectation(&self, join: usize) -> bool {
        matches!(self.work.joins[join].kind, JoinKind::Expect)
    }

    /// Returns whether a signature gives the type of the join.
    pub(super) fn has_written_result(&self, join: usize) -> bool {
        let kind = self.work.joins[join].kind;
        matches!(kind, JoinKind::Value(_) | JoinKind::Returns(Some(_)))
    }

    pub(super) fn join_type(&self, join: usize) -> Ty {
        self.work.joins[join].result_ty
    }

    /// Records a `?` that can return an `Error` to the join. This counts as a
    /// returning input, although the code after the `?` continues with the
    /// success value.
    pub(super) fn record_try(&mut self, join: usize, span: Span) {
        self.work.joins[join].result = JoinResult::Constrained;
        self.work.joins[join].tried.get_or_insert(span);
    }

    /// Adds a value to the join. A value that never returns is skipped, and one
    /// that may still turn out to never return is delayed.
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
            JoinConstraint::Unified => self.env.infer.unify(ty, result_ty),
            // The value may have fewer tags than the result. Specialization
            // widens it, since all types are known there.
            JoinConstraint::Subsumed => self.env.infer.subsume(ty, result_ty),
        };
        joined.map_err(|reason| {
            let error = mismatch(self, &result_ty, &reason);
            self.input_mismatch(input, error, &reason)
        })?;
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
        mut error: PassError,
        reason: &Mismatch,
    ) -> PassError {
        let Join {
            kind,
            ref result_ty,
            decided_by,
            ..
        } = self.work.joins[join];
        if self.gives_no_value(join) {
            // The value in this branch is `{}`, which is allowed. The branch to
            // mark is the one whose value isn't used.
            let is_empty = matches!(self.env.infer.resolve(ty).view(), View::Record([], None));
            if let Some(valued) = decided_by.filter(|_| is_empty) {
                error.at.span = valued;
            }
            return types::because(error, Expectation::NoValue);
        }
        if matches!(kind, JoinKind::Main) {
            return programs::main_returns(error.at);
        }
        let is_missing_tag = matches!(reason, Mismatch::NotAmong { .. })
            || !error.advice.help().is_empty()
            || self.missing_constructor(module, &ty, result_ty).is_some();
        let choice = match kind {
            JoinKind::Branches => Some(Choice::If),
            JoinKind::Arms => Some(Choice::Is),
            JoinKind::Value(_)
            | JoinKind::Returns(_)
            | JoinKind::Lambda(_)
            | JoinKind::Main
            | JoinKind::Expect => None,
        };
        let error = match choice {
            Some(_) if is_missing_tag => return error,
            Some(choice) if decided_by.is_some() => types::between_branches(error, choice),
            _ => error,
        };
        let error = self.explain(error, module, Cause::Join(join), None);
        let written = matches!(kind, JoinKind::Value(_) | JoinKind::Returns(Some(_)));
        if !written && !matches!(kind, JoinKind::Returns(None)) {
            return error;
        }
        // A written result type can't name the rest of a parameter's row or
        // record, which the parameter writes as `*`.
        let met_rest = matches!(
            reason,
            Mismatch::Conflict(Conflict::OtherRest | Conflict::NoRest)
        );
        let error = if written && met_rest {
            types::infer_rest(error, rigid_rest(self.env.infer.resolve(ty)))
        } else {
            error
        };
        if is_never(&self.env.infer.resolve(result_ty)) {
            returns::end_without_returning(error)
        } else {
            error
        }
    }

    /// Returns whether the join is that of an `if` or an `is` on a line of its
    /// own, where nothing uses the value.
    fn gives_no_value(&self, join: usize) -> bool {
        let module = self.work.joins[join].module;
        let cause = self
            .outer_span(join)
            .and_then(|span| self.work.causes.get(&ModuleSite::new(module, span)));
        matches!(cause, Some(Cause::Language(Expectation::NoValue)))
    }

    /// Returns the expression whose recorded cause explains the join if no
    /// input decided its type.
    pub(super) fn outer_span(&self, join: usize) -> Option<Span> {
        match self.work.joins[join].kind {
            JoinKind::Branches | JoinKind::Arms => Some(self.work.joins[join].span),
            JoinKind::Lambda(span) => Some(span),
            JoinKind::Value(_) | JoinKind::Returns(_) | JoinKind::Main | JoinKind::Expect => None,
        }
    }

    pub(super) fn explain_join(&self, error: PassError, join: usize) -> PassError {
        let Join {
            module,
            kind,
            decided_by,
            tried,
            ..
        } = self.work.joins[join];
        if self.gives_no_value(join) {
            return types::because(error, Expectation::NoValue);
        }
        match (kind, decided_by, self.outer_span(join)) {
            (JoinKind::Main, ..) => programs::main_returns(error.at),
            (JoinKind::Expect, ..) => types::because(error, Expectation::Expect),
            (JoinKind::Value(WrittenResult { name, span }), ..) => {
                let signed = Signed::Value(self.symbols.spelling(name));
                types::because_of_type(error, ModuleSite::new(module, span), signed)
            }
            (JoinKind::Returns(Some(WrittenResult { name, span })), ..) => {
                let signed = Signed::Result(self.symbols.spelling(name));
                types::because_of_type(error, ModuleSite::new(module, span), signed)
            }
            (_, Some(span), _) => {
                types::because_of_value(error, ModuleSite::new(module, span), None)
            }
            (_, None, _) if let Some(span) = tried => {
                if error.at.span == span {
                    returns::return_result_itself(error)
                } else {
                    returns::because_of_question_mark(error, ModuleSite::new(module, span))
                }
            }
            (_, None, Some(span)) => {
                self.explain_recorded(error, ModuleSite::new(module, span), None)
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

    /// Adds the delayed inputs whose types are now known, and returns whether
    /// there were any. With [`JoinResolution::Flush`], an input that is still
    /// unknown is unified with the join's type.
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
