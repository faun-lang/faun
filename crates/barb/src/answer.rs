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
use super::constant::{Constant, Held};
use super::evaluate::{CannotFold, Evaluator};
use super::{FnId, LimitExceeded, Program, Refusal};

/// A program whose definitions can be asked what they answer.
#[derive(Debug)]
pub struct Answering {
    program: Program,
}

/// What a definition answered: a constant of the program asked.
#[derive(Clone, Debug)]
pub struct Answer {
    held: Held,
}

/// Why a definition gave no answer before the program runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unanswered {
    /// The answer turns on something outside the program: a routine of the
    /// host's, or a value only a run supplies.
    Outside,
    /// Working it out took more than evaluation is allowed.
    Limit(LimitExceeded),
}

impl Answering {
    /// `program` made ready to be asked.
    ///
    /// # Errors
    /// Where `program` is not a valid Barb program.
    pub fn new(mut program: Program) -> Result<Self, Refusal> {
        super::validate(&program)?;
        super::canonical(&mut program);
        super::floats::recognise(&mut program);
        program.recognised();
        Ok(Self { program })
    }

    /// What `function` answers on `arguments`.
    ///
    /// # Errors
    /// Where the answer is not to be had here; see [`Unanswered`].
    ///
    /// # Panics
    /// Where `function` takes other than these many naturals.
    pub fn answer(&self, function: FnId, arguments: &[BigUint]) -> Result<Answer, Unanswered> {
        let parameters = self.program.params(function);
        assert_eq!(parameters.len(), arguments.len(), "an argument each");
        let types = self.program.type_info();
        let fields = parameters
            .iter()
            .zip(arguments)
            .map(|(owner, number)| Held::number(types, *owner, number))
            .collect();
        let recognised = self.program.recognition();
        let evaluator = Evaluator {
            program: &self.program,
            operations: &recognised.operations,
        };
        let mut budget = Budget::new(FoldLimits::default());
        match evaluator.call(function, fields, &mut budget) {
            Ok(held) => Ok(Answer { held }),
            Err(CannotFold::DynamicInput | CannotFold::ExternalCall) => Err(Unanswered::Outside),
            Err(CannotFold::Limit(limit)) => Err(Unanswered::Limit(limit)),
        }
    }

    /// `answer`, which this program gave, to be read.
    #[must_use]
    pub fn read<'a>(&'a self, answer: &'a Answer) -> Constant<'a> {
        answer.held.as_constant(self.program.type_info())
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigUint;

    use super::Answering;
    use crate::fixture::Library;
    use crate::{ConstantView, CtorId, FnId};

    /// `narrow(n, limit)`, which is `Fits(n)` where `n < limit` and
    /// `TooBig` otherwise: the shape of a word's `from_nat`. With it,
    /// `TooBig` and `Fits`.
    fn narrowing() -> (Answering, FnId, CtorId, CtorId) {
        let Library {
            mut program,
            nat,
            bool_,
            true_,
            less_than,
            ..
        } = Library::new();
        let narrowed = program.declare_type("Narrowed");
        program.define_type(narrowed, &[("TooBig", &[]), ("Fits", &[nat])]);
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
        let asking = Answering::new(program).expect("a valid program");
        (asking, narrow, too_big, fits)
    }

    #[test]
    fn a_narrowing_past_any_machine_word_is_answered_from_its_operands() {
        let (asking, narrow, too_big, fits) = narrowing();
        // Walked as `Succ` chains, either comparison would never end.
        let limit = BigUint::from(1_u8) << 64_u32;
        let largest = &limit - 1_u8;
        let answer = asking
            .answer(narrow, &[largest.clone(), limit.clone()])
            .expect("an answer");
        let answer = asking.read(&answer);
        assert_eq!(answer.constructor(), fits);
        let ConstantView::Constructor(view) = answer.view() else {
            panic!("a constructor");
        };
        let [held] = view.fields()[..] else {
            panic!("one field");
        };
        let ConstantView::Natural(held) = held.view() else {
            panic!("a natural");
        };
        assert_eq!(held.to_biguint(), largest);

        let answer = asking
            .answer(narrow, &[limit.clone(), limit])
            .expect("an answer");
        assert_eq!(asking.read(&answer).constructor(), too_big);
    }
}
