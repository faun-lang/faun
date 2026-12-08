//! Fits the shared planner of simultaneous moves to this target's registers.

use super::machine::Reg;

pub(crate) use faun_regalloc::parallel_copy::{CopySource, MovePlan};

pub(crate) type Place = faun_regalloc::parallel_copy::Place<Reg>;
pub(crate) type Move = faun_regalloc::parallel_copy::Move<Reg>;
