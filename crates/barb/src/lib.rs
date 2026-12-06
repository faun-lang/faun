//! barb: the first-order core IR.
//!
//! It decides:
//!
//! - The inductive types a program is built from, and their constructors
//! - Which operations run, over which values, in what order
//! - That every function is defined for every input
//!
//! It does not decide:
//!
//! - How a value is represented, how wide it is, or where it is laid out
//! - Where a value is retained, released, or reused in place
//! - Anything a target names
//!
//! Every value is an inductive term, and the term language is in A-normal
//! form: an argument is an [`Atom`], an atom is a local, and anything else
//! is let-bound first. Monomorphisation and defunctionalisation happen above
//! this tier, so a type is a name with constructors and nothing more — no
//! parameters, no arrows, no variables.
//!
//! Deliberately absent, each folding into something simpler:
//!
//! - `If` — a [`Expr::Match`] on `Bool`
//! - tuples and records — single-constructor inductives
//! - blocks — ordered bindings and a tail expression in a [`Body`]
//! - `absurd` — a match with no arms
//! - `Lam`/`App` — first-order; recursion lives between top-level names
//! - primitives — arithmetic is recursion over a constructor, and the
//!   recognizer establishes the arithmetic facts used by lower tiers
//!
//! # What a program has to be
//!
//! [`optimize`] checks most of it before anything else: every call and
//! construction saturated, every name a term reads bound by something above
//! it, every match with an arm per constructor in the order the declaration
//! gave them. A program built rather than written gets these checks too, and
//! one that fails them is a frontend's mistake, so optimizing it panics.
//! Whether a definition stops is not asked; see [`optimize`] for what that
//! allows. This is not a full type checker or a validator for corrupted
//! arenas: frontend typing and the pool-construction invariants remain
//! preconditions.
//!
//! Two other things must come from outside, because nothing here can see them:
//!
//! - **What a name with no body answers.** Such a name is something outside
//!   answers for, and nothing about it can be read, nor about what the entry
//!   is handed: the tier lowering the program says what those values hold,
//!   as a [`Target`]'s [`ExternalValueBounds`], and nothing else of them
//!   is assumed.
//! - **What effects those names perform.** Calls reaching a bodyless name
//!   are observable even if their answers are unused. Their order, path and
//!   multiplicity are preserved without a world-state argument.
//!
//! # What a pass may do
//!
//! Preserve answers and eager evaluation of opaque calls. A bodyless name
//! may perform an effect or exit without returning, even if its result is
//! unused. Without further proof, keep its multiplicity, order and path.
//!
//! A definition with a body may never come back: nothing here asks whether
//! one stops. Where its answer is needed, by a bodyless call, by the entry's
//! answer, or by a match deciding either, a call that never comes back hangs
//! the program there. Where its answer is not needed and it reaches no
//! bodyless name, a pass may leave it out, so whether it would have come
//! back is not observable. That is all the license there is: a pass never
//! concludes that anything stops, and so never derives from a call that it
//! must have answered.
//!
//! The bounded optimizer substitutes already-evaluated ANF atoms, leaves
//! argument bindings in place when applying laws. Cleanup removes aliases and
//! unused pure expressions, including calls reaching no bodyless name and
//! matches with only pure arms. It retains calls and matches with effects.
//! Constant evaluation refuses a whole call or match if any
//! selected eager binding cannot be evaluated, and its budget bounds the
//! work, so a definition that never comes back cannot hang the compiler.
//!
//! Doing less work is the point of a pass rather than a rule over one.
//! Nothing here knows what a branch costs, what a word is, or how often
//! anything runs, so the tier that knows prices is the tier that may trade
//! work for time.
//!
//! # API and pass order
//!
//! Build with [`Program`] and [`Builder`], then [`optimize`] it for a
//! [`Target`]: what comes out is an [`Optimized`] program and its [`Facts`],
//! the recognized operations, value ranges and affine summaries of exactly
//! that program, which is never rewritten again. What is recognized of a
//! definition turns on its code alone; only the values from outside the
//! program, how wide a word is and how long a list can be are read of the
//! target. [`optimize`] documents the ordered rewrite schedule. The adjacent
//! README describes tier responsibilities, recognition and the API in more
//! detail.
//!
//! # Code organization
//!
//! - `model`: terms, declarations, IDs, and their small intrinsic methods.
//! - `program`: [`Program`], its pools, queries, and construction entry points.
//! - `builder`: [`Builder`], the temporary state for scoped body construction.
//! - Other modules own named algorithms: validation, analysis, rendering,
//!   and rewriting. A capability-specific impl may live with its algorithm;
//!   ordinary program queries and mutations stay with the owning type.
//!
//! The machine IR follows the same split. Public types are re-exported here;
//! the file layout is not part of the public API.

mod affine;
mod arithmetic;
mod backward;
mod bounds;
mod budget;
mod builder;
mod calls;
mod cleanup;
mod const_eval;
mod constant;
mod copy;
mod counting;
mod descent;
mod evaluate;
mod external_bounds;
mod facts;
mod fingerprint;
#[cfg(any(test, feature = "test-support"))]
pub mod fixture;
pub mod float;
mod float_compare;
mod floats;
mod forward;
mod fronts;
mod fuse;
mod head;
pub mod index;
mod indexed;
mod inline;
mod inplace;
mod instances;
mod lift;
mod model;
mod normalize;
mod numeric;
mod octagon;
mod once;
mod optimize;
mod packs;
mod pretty;
mod program;
mod ranges;
mod rotation;
mod rules;
mod sequence;
mod sink;
mod solve;
mod specialize;
mod split;
mod sweep;
mod target;
mod terms;
mod tree;
mod types;
mod unbuilt;
mod unread;
mod validate;
mod walk;

pub use affine::{Affine, AffineTerm};
pub use bounds::{BitwiseMerge, Bounds};
pub(crate) use budget::FoldLimits;
pub use const_eval::{ConstEvalError, ConstEvaluator, EvaluatedConstant};
// A constant too large to build says so through `ConstructionError`.
pub use budget::LimitExceeded;
pub use builder::Builder;
pub use constant::{
    Constant, ConstantView, ConstructionError, ConstructorView, NaturalView, SpineView, TooWide,
    Value,
};
pub(crate) use ranges::Assumed;
// `Shape` is how the constant codec reads an encoding, which is a different
// question from how a value is held. Representation selection asks
// `TypeShape`, so nothing outside this tier needs this one.
pub(crate) use constant::Shape;
pub use counting::{BitCount, Count, Counts};
pub use external_bounds::ExternalValueBounds;
pub use facts::{Facts, Operation, SequenceOperation};
pub use float_compare::FloatComparison;
pub use rotation::Rotation;
pub(crate) use split::Counted;
pub use split::{AS_LENGTH, TOO_LONG};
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
pub(crate) use normalize::structural;
#[cfg(any(test, feature = "test-support"))]
pub(crate) use optimize::schedule;
pub use optimize::{Optimized, optimize};
pub(crate) use program::shape;
pub use program::{
    ConstructorDeclaration, NamedParameter, Program, constructor, parameter, type_shape,
};
pub use program::{SingleField, single_field, single_field_constant};
pub use types::TypeShape;
pub use validate::ValidationError;
pub(crate) use validate::validate;

/// Individual optimizer steps, for the tests of the tiers below to build
/// their inputs with, and what writing the table of the standard's float
/// code takes.
#[cfg(feature = "test-support")]
pub mod test_support {
    use super::{FnId, InlineLimits, Optimized, Program, Target, ValidationError, normalize};

    /// Check `program` as [`optimize`](super::optimize) does first.
    ///
    /// # Errors
    /// Where it is not a valid Barb program.
    pub fn validate(program: &Program) -> Result<(), ValidationError> {
        super::validate(program)
    }

    /// `program` as [`optimize`](super::optimize) makes it for `target`, but
    /// for the schedule: what is lowered of shapes the schedule would have
    /// rewritten, and is known of them there.
    ///
    /// # Panics
    /// Where `program` is not a valid Barb program.
    #[must_use]
    pub fn unoptimized(program: Program, target: &Target) -> Optimized {
        super::optimize::unoptimized(program, target)
    }

    /// What is known of `program` as it stands, with nothing known of any
    /// value from outside it: for a test reading what analysis makes of a
    /// shape, which no target need be named for.
    #[must_use]
    pub fn analyze(program: &Program) -> super::Facts {
        program.assuming(&super::Assumed::default())
    }

    /// Run the schedule of [`optimize`](super::optimize) on `program` and
    /// nothing else: no target is read.
    pub fn schedule(program: &mut Program) {
        super::schedule(program);
    }

    /// Rewrite every body alone, as Barb does before it recognizes floats.
    pub fn canonical(program: &mut Program) {
        normalize::canonical(program);
    }

    /// `id`'s fingerprint, as Barb knows a standard float routine by, or
    /// nothing where it has none.
    #[must_use]
    pub fn fingerprint(program: &Program, id: FnId) -> Option<u128> {
        super::fingerprint::fingerprint(program, id)
    }

    pub fn structural(program: &mut Program) {
        normalize::structural(program);
    }

    /// Normalize with the budgets [`optimize`](super::optimize) inlines
    /// within.
    pub fn normalize(program: &mut Program) {
        normalize::normalize_with_limits(program, InlineLimits::default());
    }

    pub fn fold(program: &mut Program) {
        normalize::fold(program);
    }

    /// Recognize no float operation in `program`, so that each is answered
    /// by its body wherever it is worked out: how the standard's float
    /// routines are checked against the host's arithmetic.
    pub fn walk_floats(program: &mut Program) {
        program.walk_floats();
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
