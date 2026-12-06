//! Where ways meet: the branches of an `if`, the arms of an `is`, and what
//! a clause or lambda answers, by its body and its `return`s. Each way
//! answers the join's type, except one whose type is `[]`, the empty tag
//! row: it never answers, so it takes the type the others answer. Where
//! every way is `[]`, the join is too.
//!
//! The rule is one way: a value of another type never flows into `[]`. A
//! way whose type is not yet known where it stands, a call whose receiver
//! or callee is still being worked out, waits for it, and is settled with
//! what else waits. One still unknown when the line holding it, or its
//! clause or group of definitions, takes its defaults answers the join's
//! type, as any way does: a call through a generic receiver, whose answer
//! is `[]` only once a caller says what the receiver is, is one.

use super::unify::{Mismatch, OTHER_REST, format_type_pair, rests_tags, show};
use super::{Checker, Marks};
use super::{Ty, View};
use crate::ModuleId;
use crate::ast::Span;
use crate::diagnostic::{Advised, PassError};
use crate::hir as h;

/// A join's ways, as far as they are known.
#[derive(Clone, Debug)]
pub(super) struct Join {
    module: ModuleId,
    span: Span,
    kind: JoinKind,
    /// What the join answers.
    result_ty: Ty,
    /// Each way that met the answer, and its type, in the order they met.
    inputs: Vec<JoinInput>,
    /// Whether a way of a type other than `[]` met the answer, or the
    /// answer was decided before any way did, as a signature decides it.
    result: JoinResult,
    /// How many ways wait for their type.
    waiting: usize,
    /// Whether every way is in.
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

/// What a join's ways are, which says why one that does not fit was
/// wanted to be of the type it was.
#[derive(Clone, Copy, Debug)]
pub(super) enum JoinKind {
    /// The branches of an `if`.
    Branches,
    /// The arms of an `is`, taking apart the value at this span.
    Arms(Span),
    /// What a clause or lambda answers, by its body and its `return`s, and
    /// where its signature writes that type, where one does.
    Returns(Option<Span>),
}

/// How a way's value meets its join's answer.
#[derive(Clone, Copy, Debug)]
pub(super) enum JoinConstraint {
    /// Unified.
    Unified,
    /// Subsumed, as a clause's body meets its signature: a closed row may
    /// be widened where it is answered, at this site.
    Subsumed(h::SiteId),
}

/// A way whose type was not known where it stood.
#[derive(Clone, Copy, Debug)]
pub(super) struct PendingJoinInput {
    join: usize,
    module: ModuleId,
    span: Span,
    ty: Ty,
    constraint: JoinConstraint,
}

/// Whether `ty`, resolved, is `[]`.
pub(super) fn is_never(ty: &Ty) -> bool {
    matches!(ty.view(), View::Variants(tags, None) if tags.is_empty())
}

/// Whether `expression` may turn out never to answer once what it waits
/// on is settled: a call, or what answers one. A word or tag applied
/// builds a value, and its position is what decides its reading.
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
    /// A join answering `answer`, at `span`. An answer already decided,
    /// as a signature's is, counts as a way of its type.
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

    /// Note that a way of another type than `[]` met `join`'s answer, as a
    /// `?` does when it answers an `Err` early.
    pub(super) fn record_return_input(&mut self, join: usize) {
        self.joins[join].result = JoinResult::Constrained;
    }

    /// The way `expression`, of type `ty`, into `join`: skipped where it
    /// is `[]`, waiting where it may yet be, and otherwise meeting the
    /// answer.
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

    /// Every way of `join` is in: where none waits, it is decided.
    pub(super) fn close_join(&mut self, join: usize) -> Result<(), PassError> {
        self.joins[join].phase = JoinPhase::Closed;
        self.finalize_join(join)
    }

    /// A way's value meeting its join's answer.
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

    /// Why a way at `span`, of type `ty`, does not meet `join`'s answer,
    /// pointing as Rust does at what made the answer the type it is: the
    /// branch before it, the arms before it, or the signature.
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
        let among = matches!(reason, Mismatch::NotAmong { .. });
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
                let (expected, _) = format_type_pair(
                    self.infer.resolve(result_ty),
                    self.infer.resolve(ty),
                    self.symbols,
                );
                let error = error.also(
                    at,
                    written,
                    format!("expected `{expected}` because of return type"),
                );
                // Each `*` is a rest of its own, so a body answers the
                // rest it was given only where the answer's type is
                // worked out from it.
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
                // Nothing answers `[]`, so a body of that type ends by
                // leaving, as an exit does.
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

    /// A join every way of which is in and known: where each was `[]`,
    /// so is the answer.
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

    /// Settle each way since `marks` whose type is now known, or with
    /// `flush`, every one: what is still unknown answers its join's type.
    /// Answers whether any was settled.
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
