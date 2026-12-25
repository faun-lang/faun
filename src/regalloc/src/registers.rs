//! Register allocation for a machine with a file of registers.
//!
//! A target describes its code as [`Code`], which can use any number of
//! values. [`allocate`] returns an [`Allocation`]. It gives the register or
//! stack slot of each operand and result, and the moves to insert between
//! instructions. For example, on a machine with two registers, code that
//! computes three values and then reads them all gets a store of one value
//! and a load before its read.
//!
//! Each operand has a set of registers that it may use. A target with
//! separate integer and float registers gives float operands the set of float
//! registers, so this module needs no register classes.
//!
//! When there are more live values than registers, the allocator spills the
//! value whose next read is furthest away. Leaving a loop adds a large
//! distance, so a value that is only read after a loop is spilled before the
//! values that the loop reads.
//!
//! A value can be in different places at different times. For example, it can
//! be in memory during a loop that doesn't read it and in a register
//! afterward. Each block starts with its values where an allocated
//! predecessor left them.
//!
//! [`allocate`] runs these phases. Each one reads the results of the earlier
//! ones:
//!
//! 1. `flow` finds predecessors and loops, and `liveness` finds the live
//!    values at each point.
//! 2. `scan` goes through the blocks and chooses a register or memory for
//!    every live value at every point.
//! 3. `spills` chooses where to store each spilled value.
//! 4. `slots` assigns stack slots. Values that are never live together can
//!    share one.
//! 5. `edges` plans the moves between blocks. `slots` then renumbers the
//!    slots so that the most used ones come first.
//! 6. `allocation` combines the results for the target.
//!
//! Debug builds check the result with `verify`.

mod allocation;
#[cfg(test)]
mod banks_tests;
mod called;
mod code;
mod distance;
mod edges;
mod flow;
mod liveness;
mod numbers;
mod order;
mod preferences;
#[cfg(test)]
mod random_tests;
mod scan;
mod slots;
mod spills;
mod states;
#[cfg(test)]
mod tests;
mod verify;

pub use allocation::{Allocation, Location, SpillSlot, Store, Transition, place};
pub use code::{
    Block, Code, Constraint, Function, Inst, OperandSpec, Rounds, Terminator, successors,
};
pub use edges::EdgeMoves;
pub use liveness::{BlockPoints, InstPoints, Liveness, Point};

use barb::index::index;

use crate::Register;
use flow::Flow;
use scan::Scanned;
use slots::Ordered;

index!(pub VReg, BlockId, InstId);

/// The input of every phase after `flow` and `liveness`.
struct Input<'a, R: 'static> {
    code: &'a Code<R>,
    flow: &'a Flow,
    liveness: &'a Liveness,
}

impl<R> Clone for Input<'_, R> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<R> Copy for Input<'_, R> {}

/// Returns the allocation and the points that it refers to.
///
/// # Errors
///
/// Returns an error when `code` is malformed or an instruction needs more
/// registers than there are.
pub fn allocate<R: Register>(code: &Code<R>) -> Result<(Liveness, Allocation<R>), String> {
    code.verify()?;
    let flow = Flow::new(code);
    let liveness = Liveness::build(code, &flow)?;
    let input = Input {
        code,
        flow: &flow,
        liveness: &liveness,
    };
    let (_, allocation) = run(input)?;
    Ok((liveness, allocation))
}

/// Returns the scan's result too, for tests.
fn run<R: Register>(input: Input<'_, R>) -> Result<(Scanned<R>, Allocation<R>), String> {
    let scanned = scan::scan(input)?;
    let stores = spills::place_stores(input, &scanned);
    let shared = slots::share(input, &scanned.spilled);
    let edges = edges::plan(input, &scanned.states, &stores, &shared.slots)?;
    let Ordered {
        slots,
        edges,
        frames,
    } = shared.put_in_order(input, &scanned, &stores, edges);
    let allocation = allocation::assemble(input, &scanned, &stores, &slots, edges, frames);
    if cfg!(debug_assertions) {
        verify::verify(input, &scanned, &slots, &allocation)?;
    }
    Ok((scanned, allocation))
}
