//! Barb is the first-order IR in A-normal form.
//!
//! Build with [`Program`] and [`Builder`], then run [`optimize`] for a
//! [`Target`].
//! Calls and constructions must be saturated. Match arms follow tag order.
//!
//! Calls reaching external routines are observable even if their results
//! are unused. Passes must preserve their order, path, and multiplicity.
//! Barb does not prove termination.
//! The machine tier chooses representations.

mod absorbing;
mod affine;
mod arithmetic;
mod ascii;
mod backward;
mod bounds;
mod budget;
mod builder;
mod byte_set;
mod calls;
mod chains;
mod cleanup;
mod const_eval;
mod constant;
mod copy;
mod counting;
mod decimal;
mod descent;
mod domain;
mod entered;
mod evaluate;
mod external_bounds;
mod facts;
mod filled;
mod fingerprint;
#[cfg(any(test, feature = "test-support"))]
pub mod fixture;
pub mod float;
mod float_compare;
mod float_ranges;
mod floats;
pub mod flow;
mod forward;
mod from_end;
mod fuse;
mod grouped;
mod head;
pub mod index;
mod indexed;
mod inert;
mod inline;
mod inplace;
mod instances;
mod interchange;
mod intrinsic;
mod leaves;
mod lift;
mod list_elements;
pub mod list_flow;
mod model;
mod normalize;
mod numeric;
mod once;
mod optimize;
mod packs;
mod partial;
mod pausing;
mod pieces;
pub mod places;
mod pretty;
mod program;
mod pure;
mod ranges;
mod recognised;
mod returned_lengths;
mod reversed;
mod rewritten;
mod rotation;
mod rules;
mod scoped;
mod seed;
mod sequence;
mod sequence_walk;
mod slice;
mod solve;
mod specialize;
mod split;
mod swap;
mod sweep;
mod symbolic;
mod tags;
mod target;
mod terms;
mod tree;
mod types;
mod unbuilt;
mod unpack;
mod unread;
mod vacate;
mod validate;
mod walk;

pub use affine::{Affine, AffineTerm};
pub use bounds::{BitwiseMerge, Bounds};
pub(crate) use budget::FoldLimits;
pub use const_eval::{ConstEvalError, ConstEvaluator, EvaluatedConstant};

pub use budget::LimitExceeded;
pub use builder::Builder;
use builder::Scope;
pub use calls::rounds;
pub use constant::{
    Constant, ConstantView, ConstructionError, ConstructorView, NaturalView, SpineView, TooWide,
    Value,
};
pub(crate) use ranges::Assumed;

pub use ascii::{ByteKey, Search, SearchKey};
pub use byte_set::{ByteRun, ByteSet};
pub(crate) use constant::Shape;
pub use counting::{BitCount, Count, Counts};
pub use external_bounds::ExternalValueBounds;
pub use facts::{Facts, Operation, SequenceOperation};
pub use filled::{HostRead, ReadApart, ReadPlace};
pub use float_compare::FloatComparison;
pub use float_ranges::{ExactSplit, FloatRanges};
pub use interchange::ROUNDS_WRITTEN;
pub use intrinsic::Intrinsic;
pub use rotation::Rotation;
pub use sequence_walk::{Repeated, SequenceEquality};
pub(crate) use split::Counted;
pub use tags::TagConversion;
pub use target::{RoutineBounds, Target};
pub use tree::TreeRole;

pub(crate) use inline::InlineLimits;
pub use model::{
    Arm, Atom, Body, ConstId, Ctor, CtorId, Definition, Expr, ExprId, Field, FnId, Function, Local,
    Range, Symbol, Type, TypeId,
};
pub(crate) use normalize::canonical;
#[cfg(test)]
pub(crate) use normalize::fold;
#[cfg(test)]
pub(crate) use normalize::normalize_with_limits;
#[cfg(test)]
pub(crate) use normalize::structural;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use optimize::schedule;
pub use optimize::{Optimized, optimize, optimize_watched, pass_names};
pub use pieces::{ResultField, ReturnedPiece};
pub use pretty::{Detail, Rendering};
pub(crate) use program::shape;
pub use program::{
    ConstructorDeclaration, NamedParameter, Program, constructor, parameter, peeled, type_shape,
};
pub use program::{SingleField, single_field, single_field_constant};
pub use types::TypeShape;
pub use validate::ValidationError;
pub(crate) use validate::validate;

/// Tests can run individual optimizer passes through this module.
#[cfg(feature = "test-support")]
pub mod test_support {
    use super::{FnId, InlineLimits, Optimized, Program, Target, ValidationError, normalize};

    /// Validation checks the preconditions of [`optimize`](super::optimize).
    ///
    /// # Errors
    /// Returns an error if the program is invalid.
    pub fn validate(program: &Program) -> Result<(), ValidationError> {
        super::validate(program)
    }

    /// The target rewrites run without the optimizer schedule.
    ///
    /// # Panics
    /// Panics if the program is invalid.
    #[must_use]
    pub fn unoptimized(program: Program, target: &Target) -> Optimized {
        super::optimize::unoptimized(program, target)
    }

    /// Analysis assumes nothing about external values.
    #[must_use]
    pub fn analyze(program: &Program) -> super::Facts {
        program.assuming(&super::Assumed::default())
    }

    /// The [`optimize`](super::optimize) schedule runs without a target.
    pub fn schedule(program: &mut Program) {
        super::schedule(program);
    }

    pub fn canonical(program: &mut Program) {
        normalize::canonical(program);
    }

    /// Float recognition uses this fingerprint for standard routines.
    #[must_use]
    pub fn fingerprint(program: &Program, id: FnId) -> Option<u128> {
        super::fingerprint::fingerprint(program, id)
    }

    pub fn structural(program: &mut Program) {
        normalize::structural(program);
    }

    /// Normalization uses the inline budgets of [`optimize`](super::optimize).
    pub fn normalize(program: &mut Program) {
        normalize::normalize_with_limits(program, InlineLimits::default());
    }

    pub fn fold(program: &mut Program) {
        normalize::fold(program);
    }

    /// Evaluating float bodies allows comparison with the host's arithmetic.
    pub fn walk_floats(program: &mut Program) {
        program.walk_floats();
    }

    /// A call passed more than its callee's parameter bounds hold, where
    /// there is one, said in a line.
    ///
    /// A parameter held to `target`'s longest list is a length the solver
    /// caps there, whatever a call is said to pass. A call said to pass no
    /// greatest value is not checked: an entry also holds what a value's
    /// type bounds, such as a `U16`'s field. Nor is a definition with no
    /// body, or answered as an arithmetic operation, which has bounds of its
    /// own.
    #[must_use]
    pub fn unheld_call(optimized: &Optimized, target: &Target) -> Option<String> {
        let (program, facts) = (optimized.program(), optimized.facts());
        let longest = super::Bounds::new(0, Some(target.longest));
        (0..program.exprs_count()).find_map(|at| {
            let id = super::ExprId::at(at);
            let super::Expr::Call(callee, _) = program.expr(id) else {
                return None;
            };
            if program.function(callee).body().is_none() || facts.operation(callee).is_some() {
                return None;
            }
            let held = facts.parameter_bounds(callee);
            let (at, (passed, held)) = (facts.argument_bounds(id).iter().zip(held))
                .map(|(&passed, &held)| match held.high {
                    Some(high) if high == target.longest => (passed.and(longest), held),
                    _ => (passed, held),
                })
                .enumerate()
                .find(|(_, (passed, held))| passed.high.is_some() && !passed.within(*held))?;
            let name = program.name(program.function(callee).name);
            Some(format!(
                "{name} is passed {passed:?} as parameter {at}, which holds {held:?}"
            ))
        })
    }
}

#[cfg(test)]
use constant::decode;

#[cfg(test)]
mod arithmetic_tests;
#[cfg(test)]
mod bitwise_tests;
#[cfg(test)]
mod constant_tests;
#[cfg(test)]
mod counting_tests;
#[cfg(test)]
mod library_tests;
#[cfg(test)]
mod normalization_tests;
#[cfg(test)]
mod optimization_tests;
#[cfg(test)]
mod tests;
