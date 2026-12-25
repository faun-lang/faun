//! The first-order program that resource checking and pattern compilation read.
//!
//! [`crate::callbacks`] turns each callback into code of the definition it is
//! passed to, and each call of a callback into a direct call. After that, only
//! data passes between definitions.
//!
//! These types are the types of specialization with the phase [`FirstOrder`].
//! That phase has no values, so an expression that contains a function value
//! can't be built. Function signatures are kept, and so is the difference
//! between an external provider and a defined body.

use crate::specialize::{self as s, FirstOrder};

/// A specialized program whose values are all data.
pub(crate) type Program = s::Program<FirstOrder>;
pub(crate) type Function = s::Function<FirstOrder>;
pub(crate) type Definition = s::Definition<FirstOrder>;
pub(crate) type Clause = s::Clause<FirstOrder>;
pub(crate) type Body = s::Body<FirstOrder>;
pub(crate) type Binding = s::Binding<FirstOrder>;
pub(crate) type Expr = s::Expr<FirstOrder>;
pub(crate) type ExprKind = s::ExprKind<FirstOrder>;
pub(crate) type Arm = s::Arm<FirstOrder>;
pub(crate) type GuardedPattern = s::GuardedPattern<FirstOrder>;
