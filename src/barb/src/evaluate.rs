//! Bounded evaluation over validated compact constants, not unary trees.
//! A value's structural kind and a reason not to fold are separate concepts.

use super::budget::{Budget, LimitExceeded};
use super::constant::{ConstantView, ConstructionError, OwnedConstant, natural_size};
use super::{Atom, Body, Expr, ExprId, FnId, Operation, Program, TypeId};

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
    pub operations: &'a [Option<Operation>],
}

/// The locals of every body being evaluated, one body's after another's, so
/// that calling a definition allocates nothing.
struct Locals {
    values: Vec<Evaluation>,
    /// Where those of the body at hand start.
    base: usize,
}

impl Locals {
    fn read(&self, atom: Atom) -> Result<&OwnedConstant, CannotFold> {
        self.values[self.base + atom.0.index()]
            .as_ref()
            .map_err(|e| *e)
    }
}

fn known(value: &Evaluation) -> &OwnedConstant {
    value.as_ref().expect("an operand is known")
}

impl Evaluator<'_> {
    /// What `id` evaluates to, where `env` holds what each local before it
    /// is.
    pub(super) fn expr(&self, id: ExprId, env: Vec<Evaluation>, budget: &mut Budget) -> Evaluation {
        let mut env = Locals {
            values: env,
            base: 0,
        };
        self.nested(id, &mut env, budget)
    }

    /// What `body` answers, where `env` holds what each local before it is.
    pub(super) fn body(&self, body: Body, env: Vec<Evaluation>, budget: &mut Budget) -> Evaluation {
        let mut env = Locals {
            values: env,
            base: 0,
        };
        self.run(body, &mut env, 0, budget)
    }

    /// A call's answer: from its operands where it is recognized,
    /// and otherwise by walking its body.
    pub(super) fn call(
        &self,
        called: FnId,
        fields: Vec<OwnedConstant>,
        budget: &mut Budget,
    ) -> Evaluation {
        let mut env = Locals {
            values: fields.into_iter().map(Ok).collect(),
            base: 0,
        };
        self.called(called, &mut env, 0, budget)
    }

    /// [`Self::expr`], leaving `env` as it found it unless it declines.
    fn nested(&self, id: ExprId, env: &mut Locals, budget: &mut Budget) -> Evaluation {
        budget.descend(|budget| self.nested_inner(id, env, budget))
    }

    fn nested_inner(&self, id: ExprId, env: &mut Locals, budget: &mut Budget) -> Evaluation {
        match self.program.expr(id) {
            Expr::Atom(a) => {
                let value = env.read(a)?;
                budget.share(value.encoded_len())?;
                Ok(value.clone())
            }
            Expr::Static(value) => Ok(self.program.constant(value).to_owned(budget)?),
            Expr::Con(ctor, fields) => {
                self.charge(fields, env, budget)?;
                let fields = self.program.atoms(fields).iter();
                let fields = fields.map(|a| known(&env.values[env.base + a.0.index()]));
                self.constructed(ctor, fields, budget)
            }
            Expr::Call(called, args) => {
                let (base, from) = (env.base, env.values.len());
                self.pass(args, env, budget)?;
                env.base = from;
                let result = self.called(called, env, from, budget)?;
                env.values.truncate(from);
                env.base = base;
                Ok(result)
            }
            Expr::Match(value, arms) => {
                let (base, from) = (env.base, env.values.len());
                let arm = self.arm(value, arms, env, budget)?;
                let result = self.run(arm, env, from, budget)?;
                env.values.truncate(from);
                env.base = base;
                Ok(result)
            }
        }
    }

    /// Charge for reading `atoms`, each of which must be known. A long
    /// value's encoding is shared, so passing it on copies nothing.
    fn charge(
        &self,
        atoms: super::Range,
        env: &Locals,
        budget: &mut Budget,
    ) -> Result<(), CannotFold> {
        let atoms = self.program.atoms(atoms);
        budget.spend(u64::try_from(atoms.len()).map_err(|_| LimitExceeded::Work)?)?;
        for &atom in atoms {
            budget.share(env.read(atom)?.encoded_len())?;
        }
        Ok(())
    }

    /// Push what a call is passed onto `env`.
    fn pass(
        &self,
        args: super::Range,
        env: &mut Locals,
        budget: &mut Budget,
    ) -> Result<(), CannotFold> {
        self.charge(args, env, budget)?;
        for atom in self.program.atoms(args) {
            let value = env.values[env.base + atom.0.index()].clone();
            env.values.push(value);
        }
        Ok(())
    }

    /// The answer of a call whose arguments are the last of `env`, from
    /// `from`, where its body's locals start.
    fn called(
        &self,
        called: FnId,
        env: &mut Locals,
        from: usize,
        budget: &mut Budget,
    ) -> Evaluation {
        if let Some(result) = self.evaluate_recognised(called, &env.values[from..], budget) {
            return result;
        }
        let body = self
            .program
            .function(called)
            .body()
            .ok_or(CannotFold::ExternalCall)?;
        self.run(body, env, from, budget)
    }

    /// A call's answer from its operands, where it is recognized.
    fn evaluate_recognised(
        &self,
        called: FnId,
        operands: &[Evaluation],
        budget: &mut Budget,
    ) -> Option<Evaluation> {
        // A number forwarded as a list's length is that number.
        if super::split::as_length(self.program, called) {
            return Some(operands[0].clone());
        }
        let function = self.program.function(called);
        if let Some(float) = function.float {
            if let Err(limit) = budget.spend(u64::try_from(operands.len()).unwrap_or(u64::MAX)) {
                return Some(Err(limit.into()));
            }
            let fields = operands.iter().map(known);
            let result =
                super::floats::evaluate(self.program, float, function.result, fields, budget);
            if result.is_some() {
                return result;
            }
        }
        let op = self.operations[called.index()]?;
        let operands = [known(&operands[0]), known(&operands[1])];
        Some(self.arithmetic(op, function.result, operands, budget))
    }

    pub(super) fn construct(
        &self,
        ctor: super::CtorId,
        fields: &[OwnedConstant],
        budget: &mut Budget,
    ) -> Evaluation {
        self.constructed(ctor, fields.iter(), budget)
    }

    fn constructed<'b>(
        &self,
        ctor: super::CtorId,
        fields: impl ExactSizeIterator<Item = &'b OwnedConstant> + Clone,
        budget: &mut Budget,
    ) -> Evaluation {
        match OwnedConstant::build(self.program.type_info(), ctor, fields, budget) {
            Ok(value) => Ok(value),
            Err(ConstructionError::Limit(limit)) => Err(limit.into()),
            Err(error) => panic!("ill-typed Barb construction: {error}"),
        }
    }

    /// The arm a match on `value` takes, its fields pushed onto `env`.
    fn arm(
        &self,
        value: Atom,
        arms: super::Range,
        env: &mut Locals,
        budget: &mut Budget,
    ) -> Result<Body, CannotFold> {
        budget.spend(1)?;
        // A short value costs no more to clone than to borrow, and taking
        // it apart pushes onto what it would be borrowed from.
        let scrutinee = env.read(value)?.clone();
        let ctor = scrutinee.split(self.program.type_info(), budget, Ok, &mut env.values)?;
        let arm = self
            .program
            .arms(arms)
            .iter()
            .find(|a| a.ctor == ctor)
            .expect("an exhaustive match");
        Ok(arm.body)
    }

    pub(super) fn arithmetic(
        &self,
        op: Operation,
        result: TypeId,
        [left, right]: [&OwnedConstant; 2],
        budget: &mut Budget,
    ) -> Evaluation {
        // Recognition proves the operand shapes. Arguments are already size-checked.
        let (ConstantView::Natural(a), ConstantView::Natural(b)) = (
            left.as_constant(self.program.type_info()).view(),
            right.as_constant(self.program.type_info()).view(),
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
        let Some(ctor) = op.compare(&a, &b) else {
            return Err(LimitExceeded::ValueSize.into());
        };
        self.construct(ctor, &[], budget)
    }

    /// What `body` answers, its bindings pushed onto `env`, whose locals
    /// from `own` on nothing else reads.
    ///
    /// A tail taking a match's arm, or calling a definition answered by
    /// walking its body, continues into that body here, in a loop rather than
    /// a level deeper: a loop as long as its input costs work, which the
    /// budget bounds, but not depth, which bounds what is nested. A call's
    /// arguments then take the place of the locals from `own` on.
    fn run(&self, mut body: Body, env: &mut Locals, own: usize, budget: &mut Budget) -> Evaluation {
        loop {
            for &binding in self.program.bindings(body.bindings) {
                // An unused eager binding may perform effects or fail to return.
                let value = self.nested(binding, env, budget)?;
                env.values.push(Ok(value));
            }
            match self.program.expr(body.tail) {
                Expr::Match(value, arms) => body = self.arm(value, arms, env, budget)?,
                Expr::Call(called, args) => {
                    let from = env.values.len();
                    self.pass(args, env, budget)?;
                    if let Some(result) =
                        self.evaluate_recognised(called, &env.values[from..], budget)
                    {
                        return result;
                    }
                    budget.spend(1)?;
                    body = self
                        .program
                        .function(called)
                        .body()
                        .ok_or(CannotFold::ExternalCall)?;
                    env.values.drain(own..from);
                    env.base = own;
                }
                Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => {
                    return self.nested(body.tail, env, budget);
                }
            }
        }
    }
}
