//! Evaluate Barb on constants, within a budget.

use super::budget::{Budget, LimitExceeded};
use super::constant::{ConstantView, ConstructionError, OwnedConstant, natural_size};
use super::recognised::Recognised;
use super::{Body, Expr, ExprId, Intrinsic, Operation, Program, TypeId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum CannotFold {
    DynamicInput,
    ExternalCall,
    Limit(LimitExceeded),
}

impl From<LimitExceeded> for CannotFold {
    fn from(limit: LimitExceeded) -> Self {
        Self::Limit(limit)
    }
}

pub(super) type Evaluation = Result<OwnedConstant, CannotFold>;

pub(super) struct Evaluator<'a> {
    pub program: &'a Program,
    pub recognised: &'a Recognised,
}

impl Evaluator<'_> {
    /// Evaluates `id`. `env` has the value of each local in scope, or the
    /// reason it couldn't be evaluated. While an arm of a match is evaluated,
    /// its fields and bindings are added to `env`.
    pub(super) fn expr(
        &self,
        id: ExprId,
        env: &mut Vec<Evaluation>,
        budget: &mut Budget,
    ) -> Evaluation {
        self.expr_with(id, env, budget, &mut Vec::new())
    }

    fn expr_with(
        &self,
        id: ExprId,
        env: &mut Vec<Evaluation>,
        budget: &mut Budget,
        fields: &mut Vec<OwnedConstant>,
    ) -> Evaluation {
        budget.descend(|budget| self.expr_inner(id, env, budget, fields))
    }

    fn args(
        &self,
        range: super::Range,
        env: &[Evaluation],
        budget: &mut Budget,
        fields: &mut Vec<OwnedConstant>,
    ) -> Result<(), CannotFold> {
        let atoms = self.program.atoms(range);
        budget.spend(u64::try_from(atoms.len()).map_err(|_| LimitExceeded::Work)?)?;
        // Charge before allocating the argument list. The values themselves are
        // shared.
        for a in atoms {
            budget.share(env[a.0.index()].as_ref().map_err(|e| *e)?.encoded_len())?;
        }
        fields.clear();
        fields.extend(
            atoms
                .iter()
                .map(|a| env[a.0.index()].as_ref().expect("charged value").clone()),
        );
        Ok(())
    }

    fn expr_inner(
        &self,
        id: ExprId,
        env: &mut Vec<Evaluation>,
        budget: &mut Budget,
        fields: &mut Vec<OwnedConstant>,
    ) -> Evaluation {
        match self.program.expr(id) {
            Expr::Atom(a) => {
                let value = env[a.0.index()].as_ref().map_err(|e| *e)?;
                budget.share(value.encoded_len())?;
                Ok(value.clone())
            }
            Expr::Static(value) => Ok(self.program.constant(value).to_owned(budget)?),
            Expr::Con(ctor, args) => {
                self.args(args, env, budget, fields)?;
                self.construct(ctor, fields, budget)
            }
            Expr::Call(called, args) => {
                self.args(args, env, budget, fields)?;
                self.call_with(called, fields, budget)
            }
            Expr::Match(value, arms) => {
                let level = env.len();
                let arm = self.arm(value, arms, env, budget, fields)?;
                let result = self.run(arm, env, level, budget);
                env.truncate(level);
                result
            }
        }
    }

    /// Evaluates a call. A recognized operation is computed directly, and any
    /// other definition by evaluating its body.
    pub(super) fn call(
        &self,
        called: super::FnId,
        mut fields: Vec<OwnedConstant>,
        budget: &mut Budget,
    ) -> Evaluation {
        self.call_with(called, &mut fields, budget)
    }

    fn call_with(
        &self,
        called: super::FnId,
        fields: &mut Vec<OwnedConstant>,
        budget: &mut Budget,
    ) -> Evaluation {
        if let Some(result) = self.evaluate_recognised(called, fields, budget) {
            return result;
        }
        let body = self
            .program
            .function(called)
            .body()
            .ok_or(CannotFold::ExternalCall)?;
        self.body(body, fields.drain(..).map(Ok).collect(), budget)
    }

    /// Computes a call of a recognized operation. Returns `None` for any other
    /// definition.
    fn evaluate_recognised(
        &self,
        called: super::FnId,
        fields: &[OwnedConstant],
        budget: &mut Budget,
    ) -> Option<Evaluation> {
        // `faun.as_length` returns the number it is passed.
        if self.program.intrinsic(called) == Some(Intrinsic::AsLength) {
            return Some(Ok(fields[0].clone()));
        }
        let function = self.program.function(called);
        if let Some(float) = function.float {
            if let Err(limit) = budget.spend(u64::try_from(fields.len()).unwrap_or(u64::MAX)) {
                return Some(Err(limit.into()));
            }
            let result =
                super::floats::evaluate(self.program, float, function.result, fields, budget);
            if result.is_some() {
                return result;
            }
        }
        let op = self.recognised.operation(called)?;
        Some(self.arithmetic(op, function.result, fields, budget))
    }

    pub(super) fn construct(
        &self,
        ctor: super::CtorId,
        fields: &[OwnedConstant],
        budget: &mut Budget,
    ) -> Evaluation {
        match OwnedConstant::build(self.program.type_info(), ctor, fields, budget) {
            Ok(value) => Ok(value),
            Err(ConstructionError::Limit(limit)) => Err(limit.into()),
            Err(error) => panic!("ill-typed Barb construction: {error}"),
        }
    }

    /// Returns the arm that a match on `value` takes, and adds the arm's fields
    /// to `env`.
    fn arm(
        &self,
        value: super::Atom,
        arms: super::Range,
        env: &mut Vec<Evaluation>,
        budget: &mut Budget,
        fields: &mut Vec<OwnedConstant>,
    ) -> Result<Body, CannotFold> {
        budget.spend(1)?;
        let scrutinee = env[value.0.index()].as_ref().map_err(|e| *e)?;
        let ctor = scrutinee.unpack(self.program.type_info(), budget, fields)?;
        // Validation checks that the arms are exhaustive and in tag order.
        let tag = usize::try_from(self.program.tag(ctor)).expect("an arm index");
        let arm = &self.program.arms(arms)[tag];
        debug_assert_eq!(arm.ctor, ctor);
        Self::bind_fields(env, fields);
        Ok(arm.body)
    }

    fn bind_fields(env: &mut Vec<Evaluation>, fields: &mut Vec<OwnedConstant>) {
        env.extend(fields.drain(..).map(Ok));
    }

    pub(super) fn arithmetic(
        &self,
        op: Operation,
        result: TypeId,
        fields: &[OwnedConstant],
        budget: &mut Budget,
    ) -> Evaluation {
        // Recognition guarantees two natural operands, and their sizes were
        // already checked.
        let (ConstantView::Natural(a), ConstantView::Natural(b)) = (
            fields[0].as_constant(self.program.type_info()).view(),
            fields[1].as_constant(self.program.type_info()).view(),
        ) else {
            panic!("recognized arithmetic takes naturals");
        };
        let (a, b) = (a.to_biguint(), b.to_biguint());
        let bits = a.bits().max(b.bits());
        let output = match op {
            Operation::Add => bits.saturating_add(1),
            Operation::Mul => a.bits().saturating_add(b.bits()),
            Operation::Pow => a
                .bits()
                .saturating_mul(u64::try_from(&b).unwrap_or(u64::MAX))
                .max(1),
            _ => bits,
        };
        budget.bytes(natural_size(output)?)?;
        let words = |bits: u64| bits.div_ceil(64).max(1);
        let work = match op {
            Operation::Mul => words(a.bits()).saturating_mul(words(b.bits())),
            Operation::Pow => words(output).saturating_mul(words(output)),
            Operation::Div | Operation::Mod => words(bits).saturating_mul(words(bits)),
            _ => words(bits),
        };
        budget.spend(work)?;
        if let Some(n) = op.calculate(&a, &b) {
            return Ok(OwnedConstant::number(self.program.type_info(), result, &n));
        }
        let Some(ctor) = op.compare(a.cmp(&b)) else {
            return Err(LimitExceeded::ValueSize.into());
        };
        self.construct(ctor, &[], budget)
    }

    /// Evaluates `body`, where `env` has the values of the locals before it.
    pub(super) fn body(
        &self,
        body: Body,
        mut env: Vec<Evaluation>,
        budget: &mut Budget,
    ) -> Evaluation {
        self.run(body, &mut env, 0, budget)
    }

    /// Evaluates `body` and adds its bindings to `env`. The first
    /// `parent_local_count` locals in `env` belong to the caller and are kept.
    ///
    /// A match or call in tail position continues in this loop instead of
    /// recursing. A loop in the program therefore costs work but no depth, and
    /// only nested expressions are limited by depth. A tail call reuses `env`
    /// if the caller has no locals in it. Otherwise it starts a new one.
    fn run(
        &self,
        mut body: Body,
        env: &mut Vec<Evaluation>,
        parent_local_count: usize,
        budget: &mut Budget,
    ) -> Evaluation {
        // Each expression consumes its arguments before the next one
        // starts. Reuse the scratch space across bindings and tail calls.
        let mut fields = Vec::new();
        loop {
            for &binding in self.program.bindings(body.bindings) {
                // An unused binding must still be evaluated, because it may
                // have effects or never return.
                let value = self.expr_with(binding, env, budget, &mut fields)?;
                env.push(Ok(value));
            }
            match self.program.expr(body.tail) {
                Expr::Match(value, arms) => {
                    body = self.arm(value, arms, env, budget, &mut fields)?;
                }
                Expr::Call(called, args) => {
                    self.args(args, env, budget, &mut fields)?;
                    if let Some(result) = self.evaluate_recognised(called, &fields, budget) {
                        return result;
                    }
                    budget.spend(1)?;
                    body = self
                        .program
                        .function(called)
                        .body()
                        .ok_or(CannotFold::ExternalCall)?;
                    if parent_local_count > 0 {
                        return self.body(body, fields.into_iter().map(Ok).collect(), budget);
                    }
                    env.clear();
                    Self::bind_fields(env, &mut fields);
                }
                Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => {
                    return self.expr_with(body.tail, env, budget, &mut fields);
                }
            }
        }
    }
}
