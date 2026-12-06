//! What a definition answers on naturals known before the program runs,
//! for a frontend that must know: a numeral is its type's `from_nat` of
//! the number written, worked out where it is compiled.
//!
//! This is the evaluator the schedule folds with, asked directly. Nothing
//! is rewritten for it but each body alone, so that arithmetic is
//! recognized and a comparison of two naturals costs their size, not their
//! value.

use num_bigint::BigUint;

use super::budget::{Budget, FoldLimits};
use super::constant::{Constant, OwnedConstant};
use super::evaluate::{CannotFold, Evaluator};
use super::{FnId, LimitExceeded, Program, ValidationError};

/// A program whose definitions can be asked what they answer.
#[derive(Debug)]
pub struct ConstEvaluator {
    program: Program,
}

/// What a definition answered: a constant of the program asked.
#[derive(Clone, Debug)]
pub struct EvaluatedConstant {
    value: OwnedConstant,
}

/// Why a definition gave no answer before the program runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConstEvalError {
    /// The answer turns on something outside the program: a routine of the
    /// host's, or a value only a run supplies.
    NeedsRuntime,
    /// Working it out took more than evaluation is allowed.
    Limit(LimitExceeded),
}

impl ConstEvaluator {
    /// `program` made ready to be asked.
    ///
    /// # Errors
    /// Where `program` is not a valid Barb program.
    pub fn new(mut program: Program) -> Result<Self, ValidationError> {
        super::validate(&program)?;
        super::canonical(&mut program);
        super::floats::recognise(&mut program);
        program.recognised();
        Ok(Self { program })
    }

    /// What `function` answers on `arguments`.
    ///
    /// # Errors
    /// Where the answer is not to be had here; see [`ConstEvalError`].
    ///
    /// # Panics
    /// Where `function` takes other than these many naturals.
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

    /// View the evaluated constant from this program.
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

    /// `narrow(n, limit)`, which is `Fits(n)` where `n < limit` and
    /// `TooBig` otherwise: the shape of a word's `from_nat`. With it,
    /// `TooBig` and `Fits`.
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
        // Walked as `Succ` chains, either comparison would never end.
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
