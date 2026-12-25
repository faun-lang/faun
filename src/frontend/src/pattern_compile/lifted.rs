//! Bodies in which each `if`, match and `?` is bound on its own.
//!
//! Early returns and the assignments of a branch are only looked for in the
//! branches of a [`Step`], so nothing after this stage has to search inside an
//! expression for them.

use super::{LocalId, ModuleSite, Pattern, Symbol, d};
use crate::specialize::{Connective, FunctionKey, Type};
use num_bigint::BigUint;
use std::convert::Infallible;

/// An expression that contains no block, `if`, match, test or `?`.
#[derive(Clone, Debug)]
pub(crate) struct Expr {
    pub(crate) site: ModuleSite,
    pub(crate) ty: Type,
    pub(crate) kind: ExprKind,
}

#[derive(Clone, Debug)]
pub(crate) enum ExprKind {
    Local(LocalId),
    Construct(Symbol, Vec<Expr>),
    /// See [`crate::typed::ExprKind::List`].
    List(Vec<Expr>, Option<Box<Expr>>),
    Natural(BigUint),
    Bytes(Vec<u8>),
    Record(Vec<(Symbol, Expr)>),
    Update(Box<Expr>, Vec<(Symbol, Expr)>),
    Tuple(Vec<Expr>),
    Project(Box<Expr>, Symbol),
    DirectCall(FunctionKey, Vec<Expr>),
    /// The right operand is evaluated only if needed.
    Connective(Connective, Box<Expr>, Box<Expr>),
    /// The value is preserved when its tag row gains additional tags.
    Widen(Box<Expr>),
    /// This is only at the end of a function, whose result is the value.
    Return(Box<Expr>),
}

impl Expr {
    pub(super) const fn local(site: ModuleSite, ty: Type, local: LocalId) -> Self {
        Self {
            site,
            ty,
            kind: ExprKind::Local(local),
        }
    }

    pub(super) fn for_each_within<'a>(&'a self, visit: &mut dyn FnMut(&'a Self)) {
        visit(self);
        self.for_each_child(&mut |child| child.for_each_within(visit));
    }

    fn for_each_child<'a>(&'a self, visit: &mut dyn FnMut(&'a Self)) {
        match &self.kind {
            ExprKind::Local(_) | ExprKind::Natural(_) | ExprKind::Bytes(_) => {}
            ExprKind::Construct(_, parts)
            | ExprKind::Tuple(parts)
            | ExprKind::DirectCall(_, parts) => parts.iter().for_each(visit),
            ExprKind::List(elements, rest) => {
                elements.iter().chain(rest.as_deref()).for_each(visit);
            }
            ExprKind::Record(fields) => fields.iter().for_each(|(_, field)| visit(field)),
            ExprKind::Update(base, fields) => {
                visit(base);
                for (_, field) in fields {
                    visit(field);
                }
            }
            ExprKind::Connective(_, left, right) => {
                visit(left);
                visit(right);
            }
            ExprKind::Project(inner, _) | ExprKind::Widen(inner) | ExprKind::Return(inner) => {
                visit(inner);
            }
        }
    }

    fn returns(&self) -> bool {
        let mut found = false;
        self.for_each_within(&mut |inner| found |= matches!(inner.kind, ExprKind::Return(_)));
        found
    }
}

#[derive(Debug)]
pub(super) struct Body {
    pub(super) bindings: Vec<Binding>,
    pub(super) result: Expr,
}

#[derive(Debug)]
pub(super) struct Binding {
    pub(super) pattern: Pattern,
    pub(super) value: Step,
}

/// What a binding evaluates.
#[derive(Debug)]
pub(super) struct Step {
    pub(super) site: ModuleSite,
    pub(super) ty: Type,
    pub(super) kind: StepKind,
}

#[derive(Debug)]
pub(super) enum StepKind {
    Value(Expr),
    Try(Expr),
    If {
        condition: Expr,
        yes: Body,
        no: Body,
    },
    /// An `if` whose condition matches patterns.
    Test {
        subject: Expr,
        alternatives: Vec<d::GuardedPattern>,
        yes: Body,
        no: Body,
    },
    Match {
        subject: Expr,
        arms: Vec<Arm>,
    },
}

#[derive(Debug)]
pub(super) struct Arm {
    pub(super) rows: Vec<d::GuardedPattern>,
    pub(super) body: Body,
}

impl Body {
    /// Returns whether evaluating this body can end the function.
    fn leaves(&self) -> bool {
        self.result.returns() || self.bindings.iter().any(|binding| binding.value.leaves())
    }

    /// Returns the locals that a binding of this body gives a value, without
    /// those inside branches.
    pub(super) fn assigned(&self) -> impl Iterator<Item = (LocalId, Type)> {
        self.bindings
            .iter()
            .filter_map(|binding| match binding.pattern {
                Pattern::Bind(local) => Some((local, binding.value.ty)),
                _ => None,
            })
    }
}

impl Step {
    pub(super) const fn value(value: Expr) -> Self {
        Self {
            site: value.site,
            ty: value.ty,
            kind: StepKind::Value(value),
        }
    }

    /// Returns the expression that this step evaluates first.
    pub(super) const fn evaluated(&self) -> &Expr {
        match &self.kind {
            StepKind::Value(value) | StepKind::Try(value) => value,
            StepKind::If { condition, .. } => condition,
            StepKind::Test { subject, .. } | StepKind::Match { subject, .. } => subject,
        }
    }

    pub(super) fn branches(&self) -> Vec<&Body> {
        match &self.kind {
            StepKind::Value(_) | StepKind::Try(_) => Vec::new(),
            StepKind::If { yes, no, .. } | StepKind::Test { yes, no, .. } => vec![yes, no],
            StepKind::Match { arms, .. } => arms.iter().map(|arm| &arm.body).collect(),
        }
    }

    pub(super) fn map_branches(self, mut change: impl FnMut(Body) -> Body) -> Self {
        let Ok(step) = self.try_map_branches(|branch| Ok::<_, Infallible>(change(branch)));
        step
    }

    pub(super) fn try_map_branches<E>(
        self,
        mut change: impl FnMut(Body) -> Result<Body, E>,
    ) -> Result<Self, E> {
        let kind = match self.kind {
            kind @ (StepKind::Value(_) | StepKind::Try(_)) => kind,
            StepKind::If { condition, yes, no } => StepKind::If {
                condition,
                yes: change(yes)?,
                no: change(no)?,
            },
            StepKind::Test {
                subject,
                alternatives,
                yes,
                no,
            } => StepKind::Test {
                subject,
                alternatives,
                yes: change(yes)?,
                no: change(no)?,
            },
            StepKind::Match { subject, arms } => {
                let arms = arms.into_iter().map(|Arm { rows, body }| {
                    let body = change(body)?;
                    Ok(Arm { rows, body })
                });
                StepKind::Match {
                    subject,
                    arms: arms.collect::<Result<_, E>>()?,
                }
            }
        };
        Ok(Self { kind, ..self })
    }

    /// Returns whether a branch of this step can end the function.
    pub(super) fn branches_leave(&self) -> bool {
        self.branches().into_iter().any(Body::leaves)
    }

    fn leaves(&self) -> bool {
        match &self.kind {
            StepKind::Try(_) => true,
            StepKind::Value(value) => value.returns(),
            StepKind::If { .. } | StepKind::Test { .. } | StepKind::Match { .. } => {
                self.guards().any(guard_leaves) || self.branches_leave()
            }
        }
    }

    /// Returns the rows of patterns that this step tests.
    pub(super) fn rows(&self) -> impl Iterator<Item = &d::GuardedPattern> {
        let (alternatives, arms) = match &self.kind {
            StepKind::Test { alternatives, .. } => (alternatives.as_slice(), [].as_slice()),
            StepKind::Match { arms, .. } => ([].as_slice(), arms.as_slice()),
            StepKind::Value(_) | StepKind::Try(_) | StepKind::If { .. } => {
                ([].as_slice(), [].as_slice())
            }
        };
        alternatives
            .iter()
            .chain(arms.iter().flat_map(|arm| &arm.rows))
    }

    fn guards(&self) -> impl Iterator<Item = &d::Expr> {
        self.rows().filter_map(|row| row.guard.as_ref())
    }
}

/// A guard is compiled when its row is planned, so its `?` is still inside it.
fn guard_leaves(guard: &d::Expr) -> bool {
    let mut found = false;
    guard.for_each_within(&mut |inner| found |= matches!(inner.kind, d::ExprKind::Try(_)));
    found
}
