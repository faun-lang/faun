//! Make the program faster, for `--release`.
//!
//! Every pass reads the whole program as SSA and leaves SSA that the rest of
//! the compiler could have received without it, so any of them can be left out.
//! No function has ownership operations yet.
use crate::Ssa;

/// Optimize a program. The functions come with their numbers, and those that
/// compute constants are in the order in which they run.
pub(crate) const fn optimize(_program: &mut [(usize, Ssa)]) {}
