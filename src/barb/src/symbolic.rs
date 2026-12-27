//! Partially evaluate a function on symbolic arguments. Operations on
//! constants use the ordinary evaluator. The remaining arithmetic is a
//! shared expression in the parameters, so using a value twice costs two
//! references even when it stands for a large computation.

use std::rc::Rc;

use super::budget::{Budget, FoldLimits};
use super::constant::OwnedConstant;
use super::evaluate::Evaluator;
use super::partial::{self, Branch, Call, Domain};
use super::recognised::Recognised;
use super::{Arm, ConstId, ConstantView, CtorId, FnId, Operation, Program, TypeShape, type_shape};

pub(super) enum Term {
    Parameter(usize),
    Known(OwnedConstant),
    Call(Operation, Rc<Self>, Rc<Self>),
}

impl Term {
    pub(super) fn number(&self, program: &Program) -> Option<num_bigint::BigUint> {
        let Self::Known(constant) = self else {
            return None;
        };
        let value =
            super::single_field_constant(program, constant.as_constant(program.type_info()));
        let ConstantView::Natural(number) = value.view() else {
            return None;
        };
        Some(number.to_biguint())
    }
}

/// Charge the whole definition for its constant work, including calls in
/// helpers. The expression limit also charges bindings whose result is unused.
pub(super) fn evaluate(
    program: &Program,
    recognised: &Recognised,
    id: FnId,
    remaining: usize,
    depth: usize,
) -> Option<Rc<Term>> {
    let body = program.function(id).body()?;
    let args = (0..program.params(id).len())
        .map(|i| Rc::new(Term::Parameter(i)))
        .collect();
    let mut reader = Reader {
        evaluator: Evaluator {
            program,
            recognised,
        },
        budget: Budget::new(FoldLimits {
            work: 100_000,
            work_per_function: 100_000,
            max_bytes: 1024,
            max_depth: 64,
        }),
    };
    partial::run(program, &mut reader, body, args, remaining, depth)
}

struct Reader<'a> {
    evaluator: Evaluator<'a>,
    budget: Budget,
}

impl Domain for Reader<'_> {
    type Value = Rc<Term>;

    // The arithmetic limit counts expressions. Reading a shared term
    // never expands it, even if the same term occurs on both sides.
    fn read(&mut self, value: &Rc<Term>, _: &mut usize) -> Option<Rc<Term>> {
        Some(Rc::clone(value))
    }

    fn constant(&mut self, id: ConstId) -> Option<Rc<Term>> {
        let value = self
            .evaluator
            .program
            .constant(id)
            .to_owned(&mut self.budget)
            .ok()?;
        Some(Rc::new(Term::Known(value)))
    }

    /// Evaluates a construction whose fields are all constants. Otherwise only
    /// a wrapper is accepted, and its term is that of its field.
    fn construct(&mut self, ctor: CtorId, fields: Vec<Rc<Term>>) -> Option<Rc<Term>> {
        if let Some(known) = known_all(&fields) {
            let constant = self
                .evaluator
                .construct(ctor, &known, &mut self.budget)
                .ok()?;
            return Some(Rc::new(Term::Known(constant)));
        }
        let program = self.evaluator.program;
        matches!(
            type_shape(program, program.ctor(ctor).owner),
            TypeShape::Wrapper { .. }
        )
        .then(|| fields[0].clone())
    }

    /// Follows the arm that a constant selects, or the only arm of a match on a
    /// wrapper. Returns `None` for any other match.
    fn branch(&mut self, on: &Rc<Term>, arms: &[Arm]) -> Option<Branch<Rc<Term>>> {
        let program = self.evaluator.program;
        if let Term::Known(constant) = &**on {
            let parts = constant
                .as_constant(program.type_info())
                .parts(&mut self.budget)
                .ok()?;
            let fields = parts
                .fields
                .into_iter()
                .map(|c| Rc::new(Term::Known(c)))
                .collect();
            return Some(Branch::Take(parts.ctor, fields));
        }
        let [arm] = arms else { return None };
        super::single_field(program, program.ctor(arm.ctor).owner)?;
        Some(Branch::Take(arm.ctor, vec![on.clone()]))
    }

    /// Evaluates a call whose arguments are all constants. Otherwise returns a
    /// term for a recognized operation, or follows the callee's body.
    fn call(&mut self, callee: FnId, args: Vec<Rc<Term>>, depth: usize) -> Option<Call<Rc<Term>>> {
        let operation = self.evaluator.recognised.operation(callee);
        if operation.is_none() && depth == 0 {
            return None;
        }
        if let Some(known) = known_all(&args) {
            let constant = self.evaluator.call(callee, known, &mut self.budget).ok()?;
            return Some(Call::Return(Rc::new(Term::Known(constant))));
        }
        if let Some(operation) = operation {
            let [a, b] = <[_; 2]>::try_from(args).ok()?;
            return Some(Call::Return(Rc::new(Term::Call(operation, a, b))));
        }
        Some(Call::Expand(args))
    }
}

fn known_all(terms: &[Rc<Term>]) -> Option<Vec<OwnedConstant>> {
    terms
        .iter()
        .map(|term| match &**term {
            Term::Known(constant) => Some(constant.clone()),
            _ => None,
        })
        .collect()
}
