//! Final-program analysis: recognized equations, value ranges and affine forms.

use num_bigint::BigUint;
use num_traits::Zero;

use crate::float::Float;

use super::Bounds;
use super::affine::Affine;
use super::model::{CtorId, ExprId, FnId, TypeId};
use super::program::Program;
use super::ranges::Ranges;

/// Operations on unbounded naturals. These are not wrapping machine ops.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Operation {
    Add,
    Monus,
    Mul,
    /// The quotient is zero when the divisor is zero.
    Div,
    /// The remainder is the dividend when the divisor is zero.
    Mod,
    /// A bit wherever both have one.
    And,
    /// A bit wherever either has one.
    Or,
    /// A bit wherever exactly one has one.
    Xor,
    /// The first to the power of the second, where zero to the zero is
    /// one.
    Pow,
    /// Constructor identity matters: a Bool's declaration order is arbitrary.
    Equals {
        yes: CtorId,
        no: CtorId,
    },
    LessThan {
        yes: CtorId,
        no: CtorId,
    },
}

/// The widest power [`Operation::calculate`] evaluates.
const MOST_POWER_BITS: u64 = 1 << 20;

impl Operation {
    pub(super) fn calculate(self, a: &BigUint, b: &BigUint) -> Option<BigUint> {
        Some(match self {
            Self::Add => a + b,
            Self::Monus => {
                if a < b {
                    BigUint::zero()
                } else {
                    a - b
                }
            }
            Self::Mul => a * b,
            Self::Div => {
                if b.is_zero() {
                    BigUint::zero()
                } else {
                    a / b
                }
            }
            Self::Mod => {
                if b.is_zero() {
                    a.clone()
                } else {
                    a % b
                }
            }
            Self::And => a & b,
            Self::Or => a | b,
            Self::Xor => a ^ b,
            // Too large a power is rejected rather than evaluated; the
            // evaluator's budget rejects it before asking.
            Self::Pow => {
                let exponent = u32::try_from(b).ok()?;
                if a.bits().saturating_mul(u64::from(exponent)) > MOST_POWER_BITS {
                    return None;
                }
                a.pow(exponent)
            }
            Self::Equals { .. } | Self::LessThan { .. } => return None,
        })
    }

    pub(super) fn compare(self, a: &BigUint, b: &BigUint) -> Option<CtorId> {
        match self {
            Self::Equals { yes, no } => Some(if a == b { yes } else { no }),
            Self::LessThan { yes, no } => Some(if a < b { yes } else { no }),
            _ => None,
        }
    }
}

/// A question about a sequence, answered from how a sequence is held rather
/// than by walking it. Like an [`Operation`], it is recognized from what a
/// definition computes, never from its name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SequenceOperation {
    /// How many elements the one parameter holds: zero for the empty
    /// sequence and one more than the rest's for a step, whatever the
    /// element.
    Length,
    /// The first parameter's elements put before the second's, last first.
    ReverseOnto,
    /// The first parameter's elements put before the second's, in order.
    Prepend,
    /// The first parameter followed by the second, one more element.
    Append,
    /// The first parameter without as many of its first elements as the
    /// second counts, or without all of them where it counts more.
    Drop,
    /// As many of the first parameter's first elements as the second
    /// counts, or all of them where it counts more.
    Take,
    /// The first parameter with the element the second counts to replaced
    /// by the third, or unchanged where it counts past the last.
    Replace,
}

impl SequenceOperation {
    /// The index of the list that the operation changes, such as 0 for
    /// `append(list, x)`. The result reuses its memory if nothing else uses it.
    pub(super) const fn written(self) -> Option<usize> {
        match self {
            Self::Prepend | Self::Append | Self::Replace => Some(0),
            Self::ReverseOnto => Some(1),
            Self::Length | Self::Drop | Self::Take => None,
        }
    }

    /// The index of the list that the result is a part of, such as 0 for
    /// `drop(list, n)`. The two share memory.
    pub(super) const fn viewed(self) -> Option<usize> {
        match self {
            Self::Drop | Self::Take => Some(0),
            Self::Length | Self::ReverseOnto | Self::Prepend | Self::Append | Self::Replace => None,
        }
    }
}

/// Which definitions are recognized, one entry per function in each table.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Recognised {
    pub operations: Vec<Option<Operation>>,
    pub sequences: Vec<Option<SequenceOperation>>,
    /// The IEEE 754 operation a definition's code is the standard's
    /// routine for.
    pub floats: Vec<Option<Float>>,
    /// The format a definition's code is the standard's truncation of.
    pub truncations: Vec<Option<crate::float::Format>>,
    pub rotations: Vec<Option<super::Rotation>>,
    /// The count of a word's bits a definition evaluates.
    pub counts: Vec<Option<super::BitCount>>,
    pub tags: Vec<Option<super::TagConversion>>,
}

impl Recognised {
    /// Nothing recognized, of `functions` definitions.
    pub(super) fn none(functions: usize) -> Self {
        Self {
            operations: vec![None; functions],
            sequences: vec![None; functions],
            floats: vec![None; functions],
            truncations: vec![None; functions],
            rotations: vec![None; functions],
            counts: vec![None; functions],
            tags: vec![None; functions],
        }
    }

    /// Whether a call to `id` is answered as what it was recognized as,
    /// rather than by walking its body.
    pub(super) fn is_recognised(&self, id: FnId) -> bool {
        self.operations[id.index()].is_some()
            || self.sequences[id.index()].is_some()
            || self.floats[id.index()].is_some()
            || self.truncations[id.index()].is_some()
            || self.rotations[id.index()].is_some()
            || self.counts[id.index()].is_some()
            || self.tags[id.index()].is_some()
    }

    /// The first definition recognized as `operation` over `params`,
    /// answering `result`.
    pub(super) fn operation_over(
        &self,
        program: &Program,
        operation: Operation,
        params: &[TypeId],
        result: TypeId,
    ) -> Option<FnId> {
        (0..self.operations.len()).map(FnId::at).find(|&id| {
            self.operations[id.index()] == Some(operation)
                && program.params(id) == params
                && program.function(id).result == result
        })
    }

    /// The first definition recognized as `operation` over `params`.
    pub(super) fn sequence_over(
        &self,
        program: &Program,
        operation: SequenceOperation,
        params: &[TypeId],
    ) -> Option<FnId> {
        (0..self.sequences.len()).map(FnId::at).find(|&id| {
            self.sequences[id.index()] == Some(operation) && program.params(id) == params
        })
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Facts {
    recognised: Recognised,
    ranges: Ranges,
    affine: Vec<Option<Affine>>,
    trees: Vec<super::TreeRole>,
    comparisons: Vec<Option<super::FloatComparison>>,
    pure: Vec<bool>,
    returns: Vec<bool>,
    prefixes: Vec<super::prefix::Prefix>,
    repeats: Vec<Option<super::Repeated>>,
}

impl Facts {
    /// Whether every execution of the difference fits without saturation.
    #[must_use]
    pub fn is_exact_difference(&self, id: ExprId) -> bool {
        self.ranges.omitted.get(id.index()) == Some(&Some(super::solve::Check::Subtraction))
    }

    /// Whether every execution divides by more than the dividend, so the
    /// quotient is zero and the remainder the dividend.
    #[must_use]
    pub fn divides_by_more(&self, id: ExprId) -> bool {
        self.ranges.omitted.get(id.index()) == Some(&Some(super::solve::Check::Division))
    }

    /// Whether every execution replaces an element within the sequence.
    #[must_use]
    pub fn replacement_in_bounds(&self, id: ExprId) -> bool {
        self.ranges.omitted.get(id.index()) == Some(&Some(super::solve::Check::Replacement))
    }

    /// Whether the function, of two sequences, returns the same with their
    /// common first elements dropped: see `prefix.rs`.
    #[must_use]
    pub fn skips_common_prefix(&self, id: FnId) -> bool {
        self.prefixes
            .get(id.index())
            .is_some_and(|prefix| prefix.skips)
    }

    /// The cases returned by a structural sequence equality or ordering.
    #[must_use]
    pub fn sequence_equality(&self, id: FnId) -> Option<super::SequenceEquality> {
        self.prefixes.get(id.index())?.equality
    }

    /// What the function puts before its sequence a counted number of
    /// times, where that is all it does: see `repeat.rs`.
    #[must_use]
    pub fn repeated(&self, id: FnId) -> Option<super::Repeated> {
        self.repeats.get(id.index()).copied().flatten()
    }

    /// Whether the function reaches no observable bodyless call.
    #[must_use]
    pub fn pure(&self, id: FnId) -> bool {
        self.pure.get(id.index()).copied().unwrap_or(false)
    }

    /// Whether every call of the function, where it is pure, is known to
    /// return.
    #[must_use]
    pub fn returns(&self, id: FnId) -> bool {
        self.returns.get(id.index()).copied().unwrap_or(false)
    }

    /// A floating comparison proven from this expression's value semantics.
    pub(super) const fn recognised(&self) -> &Recognised {
        &self.recognised
    }

    #[must_use]
    pub fn float_comparison(&self, id: ExprId) -> Option<super::FloatComparison> {
        self.comparisons.get(id.index()).copied().flatten()
    }

    #[must_use]
    pub fn compares_floats(&self, format: crate::float::Format) -> bool {
        let mut comparisons = self.comparisons.iter().flatten();
        comparisons.any(|comparison| comparison.format == format)
    }

    /// A source-level construction or consumption summary. Storage proofs
    /// remain the responsibility of the lowering tier.
    #[must_use]
    pub fn tree_role(&self, id: FnId) -> super::TreeRole {
        self.trees.get(id.index()).copied().unwrap_or_default()
    }

    #[must_use]
    pub fn operation(&self, id: FnId) -> Option<Operation> {
        self.recognised
            .operations
            .get(id.index())
            .copied()
            .flatten()
    }
    /// A structurally recognized rotation whose input range fits its width.
    #[must_use]
    pub fn rotation(&self, id: FnId) -> Option<super::Rotation> {
        let rotation = self
            .recognised
            .rotations
            .get(id.index())
            .copied()
            .flatten()?;
        let high = self.parameter_bounds(id).first()?.high?;
        (rotation.bits == 64 || high < (1u64 << rotation.bits)).then_some(rotation)
    }

    /// The count of a word's bits `id` is recognized as evaluating, where
    /// its input range fits the count's width: a result a target with the
    /// instruction gives in its place. Every count is recognized by its
    /// shape; whether a target writes the instruction or walks the body is
    /// the machine tier's to say.
    #[must_use]
    pub fn bit_count(&self, id: FnId) -> Option<super::BitCount> {
        let count = self.recognised.counts.get(id.index()).copied().flatten()?;
        let high = self.parameter_bounds(id).first()?.high?;
        (count.bits == 64 || high < (1u64 << count.bits)).then_some(count)
    }

    /// How `id` turns an enumeration into numbers, or numbers into one,
    /// where each constructor stands for its own place.
    #[must_use]
    pub fn tag_conversion(&self, id: FnId) -> Option<super::TagConversion> {
        self.recognised.tags.get(id.index()).copied().flatten()
    }

    /// The IEEE 754 operation `id`'s code is recognized as: a result a
    /// target with the instruction gives in its place, and one without it
    /// by walking the body.
    #[must_use]
    pub fn float(&self, id: FnId) -> Option<Float> {
        self.recognised.floats.get(id.index()).copied().flatten()
    }
    /// The format `id`'s code is recognized as truncating: a target with
    /// the instruction converts in its place, and one without it walks the
    /// body.
    #[must_use]
    pub fn truncation(&self, id: FnId) -> Option<crate::float::Format> {
        self.recognised
            .truncations
            .get(id.index())
            .copied()
            .flatten()
    }

    #[must_use]
    pub fn sequence_operation(&self, id: FnId) -> Option<SequenceOperation> {
        self.recognised.sequences.get(id.index()).copied().flatten()
    }
    #[must_use]
    pub fn expression_bounds(&self, id: ExprId) -> Bounds {
        self.ranges
            .terms
            .get(id.index())
            .copied()
            .unwrap_or(Bounds::ANY)
    }
    #[must_use]
    pub fn argument_bounds(&self, id: ExprId) -> &[Bounds] {
        self.ranges
            .arguments
            .get(id.index())
            .map_or(&[], Vec::as_slice)
    }

    #[must_use]
    pub fn scrutinee_bounds(&self, id: ExprId) -> Bounds {
        self.ranges
            .matched
            .get(id.index())
            .copied()
            .unwrap_or(Bounds::ANY)
    }
    /// Whether the walk found anything calling `id`. One it found nothing
    /// calling is never called as the program runs, though a definition it
    /// found never reached may still name it; what it takes is then said to
    /// be anything, since nothing bounds it.
    #[must_use]
    pub fn is_called(&self, id: FnId) -> bool {
        self.ranges.called.get(id.index()).copied().unwrap_or(true)
    }

    /// Parameter indices of the output accumulator and the natural or list
    /// driving one append per step, for a list returned beside other state.
    #[must_use]
    pub fn counted_builder(&self, id: FnId) -> Option<(usize, usize)> {
        self.ranges.builders.get(id.index()).copied().flatten()
    }

    #[must_use]
    pub fn parameter_bounds(&self, id: FnId) -> &[Bounds] {
        self.ranges
            .parameter_bounds
            .get(id.index())
            .map_or(&[], Vec::as_slice)
    }
    #[must_use]
    pub fn affine(&self, id: ExprId) -> Option<&Affine> {
        self.affine.get(id.index())?.as_ref()
    }
    /// What field `at` of `ctor` can hold: every value built into it, or
    /// anything where a value was built out of sight or the field is the
    /// rest of a spine.
    #[must_use]
    pub fn field_bounds(&self, program: &Program, ctor: CtorId, at: usize) -> Bounds {
        self.ranges
            .fields
            .get(super::ranges::slot(program, ctor, at))
            .copied()
            .unwrap_or(Bounds::ANY)
    }
    #[must_use]
    pub fn result_bounds(&self, id: FnId) -> Bounds {
        self.ranges
            .result_bounds
            .get(id.index())
            .copied()
            .unwrap_or(Bounds::ANY)
    }
}

/// Ranges and affine forms over `program`, given which of its functions are
/// recognised equations. [`Program::analyze`] keeps the result.
#[must_use]
pub(super) fn analyze(
    program: &Program,
    recognised: Recognised,
    assumed: &super::Assumed,
) -> Facts {
    let ranges = super::ranges::analyze(program, &recognised, assumed);
    let affine = super::affine::analyze(program, &recognised.operations);
    let graph = program.graph();
    let pure = graph.pure(program, &recognised);
    let returns = graph.returns(&recognised, |id| ranges.counts_down[id.index()]);
    let comparisons = super::float_compare::analyze(program, &recognised.operations);
    let trees = super::tree::analyze(program, &recognised);
    let prefixes = super::prefix::analyze(program, &recognised.operations);
    let repeats = super::repeat::analyze(program);
    Facts {
        recognised,
        ranges,
        affine,
        trees,
        comparisons,
        pure,
        returns,
        prefixes,
        repeats,
    }
}
