//! Evaluate a definition on known naturals at compile time.
//!
//! The frontend needs this for number literals. A literal's value is `from_nat`
//! of its type applied to the number, and the frontend must know the result.
//!
//! This is the evaluator that the optimizer folds with. Before it runs, each
//! body is simplified on its own so that arithmetic is recognized. A comparison
//! of two naturals then takes time in proportion to their number of digits.

use num_bigint::BigUint;

use super::budget::{Budget, FoldLimits};
use super::constant::{Constant, OwnedConstant};
use super::evaluate::{CannotFold, Evaluator};
use super::{FnId, LimitExceeded, Program, ValidationError};

/// A program prepared for evaluating its definitions.
#[derive(Debug)]
pub struct ConstEvaluator {
    program: Program,
}

/// The result of [`ConstEvaluator::evaluate`]. It belongs to the program that
/// evaluated it.
#[derive(Clone, Debug)]
pub struct EvaluatedConstant {
    value: OwnedConstant,
}

/// The reason a definition couldn't be evaluated at compile time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstEvalError {
    /// The result depends on a routine of the host or on a value that is only
    /// known at run time.
    NeedsRuntime,
    /// The evaluation reached a limit.
    Limit(LimitExceeded),
}

impl ConstEvaluator {
    /// Prepares `program` for evaluation.
    ///
    /// # Errors
    /// If `program` isn't valid Barb.
    pub fn new(mut program: Program) -> Result<Self, ValidationError> {
        super::validate(&program)?;
        super::canonical(&mut program);
        super::floats::recognise(&mut program);
        program.recognised();
        Ok(Self { program })
    }

    /// Returns the result of `function` on `arguments`.
    ///
    /// # Errors
    /// If the result can't be computed at compile time. See [`ConstEvalError`].
    ///
    /// # Panics
    /// If `function` doesn't take this many parameters, or one of them isn't a
    /// natural.
    pub fn evaluate(
        &self,
        function: FnId,
        arguments: &[BigUint],
    ) -> Result<EvaluatedConstant, ConstEvalError> {
        let parameters = self.program.params(function);
        assert_eq!(parameters.len(), arguments.len(), "an argument each");
        let types = self.program.type_info();
        let fields = parameters
            .iter()
            .zip(arguments)
            .map(|(owner, number)| OwnedConstant::number(types, *owner, number))
            .collect();
        let recognised = self.program.recognition();
        let evaluator = Evaluator {
            program: &self.program,
            operations: &recognised.operations,
        };
        let mut budget = Budget::new(FoldLimits::default());
        match evaluator.call(function, fields, &mut budget) {
            Ok(value) => Ok(EvaluatedConstant { value }),
            Err(CannotFold::DynamicInput | CannotFold::ExternalCall) => {
                Err(ConstEvalError::NeedsRuntime)
            }
            Err(CannotFold::Limit(limit)) => Err(ConstEvalError::Limit(limit)),
        }
    }

    #[must_use]
    pub fn view<'a>(&'a self, result: &'a EvaluatedConstant) -> Constant<'a> {
        result.value.as_constant(self.program.type_info())
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigUint;

    use super::ConstEvaluator;
    use crate::constructor;
    use crate::fixture::Library;
    use crate::{ConstantView, CtorId, FnId};

    /// Declares `narrow(n, limit)`, which returns `Fits(n)` if `n < limit` and
    /// `TooBig` otherwise, like the `from_nat` of a machine word. Also returns
    /// the constructors `TooBig` and `Fits`.
    fn narrowing() -> (ConstEvaluator, FnId, CtorId, CtorId) {
        let Library {
            mut program,
            nat,
            bool_,
            true_,
            less_than,
            ..
        } = Library::new();
        let narrowed = program.declare_type("Narrowed");
        program.define_type(
            narrowed,
            &[constructor("TooBig", &[]), constructor("Fits", &[nat])],
        );
        let (too_big, fits) = (program.ctor_at(narrowed, 0), program.ctor_at(narrowed, 1));
        let narrow = program.declare("narrow", &[nat, nat], narrowed);
        program.define(narrow, |b, args| {
            let below = b.call(less_than, &[args[0], args[1]]);
            b.match_(below, bool_, |b, ctor, _| {
                if ctor == true_ {
                    b.con(fits, &[args[0]])
                } else {
                    b.con(too_big, &[])
                }
            })
        });
        program.set_entry(narrow);
        let evaluator = ConstEvaluator::new(program).expect("a valid program");
        (evaluator, narrow, too_big, fits)
    }

    #[test]
    fn narrows_constants_beyond_word_width() {
        let (evaluator, narrow, too_big, fits) = narrowing();
        // Counting down to zero one step at a time would never finish.
        let limit = BigUint::from(1_u8) << 64_u32;
        let largest = &limit - 1_u8;
        let result = evaluator
            .evaluate(narrow, &[largest.clone(), limit.clone()])
            .expect("evaluation must return a result");
        let result = evaluator.view(&result);
        assert_eq!(result.constructor(), fits);
        let ConstantView::Constructor(view) = result.view() else {
            panic!("a constructor");
        };
        let [value] = view.fields()[..] else {
            panic!("one field");
        };
        let ConstantView::Natural(value) = value.view() else {
            panic!("a natural");
        };
        assert_eq!(value.to_biguint(), largest);

        let result = evaluator
            .evaluate(narrow, &[limit.clone(), limit])
            .expect("evaluation must return a result");
        assert_eq!(evaluator.view(&result).constructor(), too_big);
    }
}
