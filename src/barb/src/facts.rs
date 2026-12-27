//! What is known about the final program, for lowering it to machine IR.

use num_bigint::BigUint;
use num_traits::Zero;

use super::pure::Pure;
use std::rc::Rc;

use super::Bounds;
use super::affine::Affine;
use super::model::{CtorId, ExprId, FnId};
use super::program::Program;
use super::ranges::Ranges;
use super::recognised::Recognised;
use super::sequence_walk::Walk;
use crate::float::Float;

/// An operation on natural numbers of any size, so none of them overflows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Operation {
    Add,
    Monus,
    Mul,
    /// `a / 0` is 0.
    Div,
    /// `a % 0` is `a`.
    Mod,
    And,
    Or,
    Xor,
    /// `0 ** 0` is 1.
    Pow,
    /// Any type with two constructors can be the result, in either order, so
    /// this names the two that it returns.
    Equals {
        yes: CtorId,
        no: CtorId,
    },
    LessThan {
        yes: CtorId,
        no: CtorId,
    },
}

/// The size of the largest power that [`Operation::calculate`] evaluates.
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

    pub(super) const fn compare(self, order: std::cmp::Ordering) -> Option<CtorId> {
        match self {
            Self::Equals { yes, no } => Some(if order.is_eq() { yes } else { no }),
            Self::LessThan { yes, no } => Some(if order.is_lt() { yes } else { no }),
            _ => None,
        }
    }
}

/// An operation on lists that machine IR implements directly on their buffers.
///
/// Functions are recognized as one of these from their code, whatever their
/// names are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SequenceOperation {
    Length,
    /// `reverse_onto([1, 2], [3])` is `[2, 1, 3]`.
    ReverseOnto,
    /// `prepend([1, 2], [3])` is `[1, 2, 3]`.
    Prepend,
    /// `append([1, 2], 3)` is `[1, 2, 3]`.
    Append,
    /// `drop([1, 2], 1)` is `[2]`, and `drop([1, 2], 5)` is `[]`.
    Drop,
    /// `take([1, 2], 1)` is `[1]`, and `take([1, 2], 5)` is `[1, 2]`.
    Take,
    /// `replace([1, 2], 0, 3)` is `[3, 2]`. The list is unchanged if the index is
    /// too large.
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

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Facts {
    recognised: Rc<Recognised>,
    ranges: Ranges,
    affine: Vec<Option<Affine>>,
    trees: Vec<super::TreeRole>,
    comparisons: Vec<Option<super::FloatComparison>>,
    pure: Pure,
    returns: Vec<bool>,
    walks: Vec<Option<Walk>>,
}

impl Facts {
    pub(super) fn returned_pieces(&self, id: FnId) -> &[super::ReturnedPiece] {
        &self.ranges.pieces[id.index()]
    }

    /// Whether `a - b` always has `a >= b`, so that it needs no check.
    #[must_use]
    pub fn is_exact_difference(&self, id: ExprId) -> bool {
        self.ranges.omitted.get(id.index()) == Some(&Some(super::solve::Check::Subtraction))
    }

    /// Whether `a / b` or `a % b` always has `a < b`, so that the result is 0 or
    /// `a`.
    #[must_use]
    pub fn divides_by_more(&self, id: ExprId) -> bool {
        self.ranges.omitted.get(id.index()) == Some(&Some(super::solve::Check::Division))
    }

    /// Whether a `replace` always has an index within the list.
    #[must_use]
    pub fn replacement_in_bounds(&self, id: ExprId) -> bool {
        self.ranges.omitted.get(id.index()) == Some(&Some(super::solve::Check::Replacement))
    }

    fn walk(&self, id: FnId) -> Option<Walk> {
        self.walks.get(id.index()).copied().flatten()
    }

    /// Whether the function takes two lists and gives the same result without the
    /// elements that both start with, as `equals` does. See `sequence_walk.rs`.
    #[must_use]
    pub fn skips_common_prefix(&self, id: FnId) -> bool {
        matches!(self.walk(id), Some(Walk::Prefix(_)))
    }

    /// The results of a function that compares two lists.
    #[must_use]
    pub fn sequence_equality(&self, id: FnId) -> Option<super::SequenceEquality> {
        let Walk::Prefix(equality) = self.walk(id)? else {
            return None;
        };
        equality
    }

    /// The element that the function repeats, if it works like `List.repeat`. See
    /// `sequence_walk.rs`.
    #[must_use]
    pub fn repeated(&self, id: FnId) -> Option<super::Repeated> {
        let Walk::Repeat(value) = self.walk(id)? else {
            return None;
        };
        Some(value)
    }

    /// Whether calling the function has no visible effect.
    #[must_use]
    pub fn pure(&self, id: FnId) -> bool {
        self.pure.contains(id)
    }

    /// Whether the function is known to return for all arguments, if it is also
    /// [pure](Self::pure).
    #[must_use]
    pub fn returns(&self, id: FnId) -> bool {
        self.returns.get(id.index()).copied().unwrap_or(false)
    }

    pub(super) fn recognised(&self) -> &Recognised {
        &self.recognised
    }

    /// The float comparison that the expression computes, if it is one.
    #[must_use]
    pub fn float_comparison(&self, id: ExprId) -> Option<super::FloatComparison> {
        self.comparisons.get(id.index()).copied().flatten()
    }

    #[must_use]
    pub fn compares_floats(&self, format: crate::float::Format) -> bool {
        let mut comparisons = self.comparisons.iter().flatten();
        comparisons.any(|comparison| comparison.format == format)
    }

    /// How the function builds or reads trees. This says nothing about how the
    /// trees are stored.
    #[must_use]
    pub fn tree_role(&self, id: FnId) -> super::TreeRole {
        self.trees.get(id.index()).copied().unwrap_or_default()
    }

    #[must_use]
    pub fn operation(&self, id: FnId) -> Option<Operation> {
        self.recognised.operation(id)
    }

    /// The bit rotation that the function computes, if the number it rotates
    /// always fits the rotation's width.
    #[must_use]
    pub fn rotation(&self, id: FnId) -> Option<super::Rotation> {
        let rotation = self.recognised.rotation(id)?;
        let high = self.parameter_bounds(id).first()?.high?;
        (rotation.bits == 64 || high < (1u64 << rotation.bits)).then_some(rotation)
    }

    /// The count of bits, such as the number of ones, that the function computes,
    /// if its argument always fits the count's width. A target that has no
    /// instruction for it compiles the function's body.
    #[must_use]
    pub fn bit_count(&self, id: FnId) -> Option<super::BitCount> {
        let count = self.recognised.bit_count(id)?;
        let high = self.parameter_bounds(id).first()?.high?;
        (count.bits == 64 || high < (1u64 << count.bits)).then_some(count)
    }

    /// The conversion that the function computes between an enumeration and
    /// numbers, or between two types of natural number. A test for whether two
    /// constructors are the same also counts.
    #[must_use]
    pub fn tag_conversion(&self, id: FnId) -> Option<super::TagConversion> {
        self.recognised.tag_conversion(id)
    }

    /// The IEEE 754 operation that the function computes. A target that has no
    /// instruction for it compiles the function's body.
    #[must_use]
    pub fn float(&self, id: FnId) -> Option<Float> {
        self.recognised.float(id)
    }

    /// The format of the floats that the function converts to integers. A target
    /// that has no instruction for it compiles the function's body.
    #[must_use]
    pub fn truncation(&self, id: FnId) -> Option<crate::float::Format> {
        self.recognised.truncation(id)
    }

    #[must_use]
    pub fn sequence_operation(&self, id: FnId) -> Option<SequenceOperation> {
        self.recognised.sequence(id)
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

    /// Whether the function can be called when the program runs. If not, its
    /// [parameter bounds](Self::parameter_bounds) are [`Bounds::ANY`]. The code
    /// can still contain a call to it that is never reached.
    #[must_use]
    pub fn is_called(&self, id: FnId) -> bool {
        self.ranges.called.get(id.index()).copied().unwrap_or(true)
    }

    /// The indices of two parameters of a loop that appends one element per step
    /// and returns the list with other values. The first is the list being built,
    /// and the second is the number or list that the loop counts down.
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

    /// The bounds of every value stored in field `at` of `ctor`, including values
    /// from outside the program. They are [`Bounds::ANY`] if the target gives no
    /// bounds for such a value, or if the field is the rest of a list.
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

impl Program {
    /// What each function computes, and nothing else about the program. This
    /// costs far less than the whole analysis.
    #[must_use]
    pub fn meanings(&self) -> Facts {
        Facts {
            recognised: self.recognised(),
            ..Facts::default()
        }
    }
}

#[must_use]
pub(super) fn analyze(
    program: &Program,
    recognised: Rc<Recognised>,
    assumed: &super::Assumed,
) -> Facts {
    let ranges = super::ranges::analyze(program, &recognised, assumed);
    let affine = super::affine::analyze(program, &recognised);
    let graph = program.graph();
    let pure = Pure::of(program);
    let returns = graph.returns(&recognised, |id| ranges.counts_down[id.index()]);
    let comparisons = super::float_compare::analyze(program, &recognised);
    let trees = super::tree::analyze(program, &recognised);
    let walks = super::sequence_walk::analyze(program, &recognised);
    Facts {
        recognised,
        ranges,
        affine,
        trees,
        comparisons,
        pure,
        returns,
        walks,
    }
}
