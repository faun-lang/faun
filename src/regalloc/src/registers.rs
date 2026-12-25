//! Register allocation for a machine with a file of registers.
//!
//! A target passes its code as [`Code`], whose values are unlimited in
//! number, and gets back an [`Allocation`]: the register or stack slot each
//! instruction finds and leaves its values in, and the moves between them.
//! Register requirements are sets, which can describe banks, so this module
//! does not need to know target-specific register classes, aliases,
//! encodings or ABI rules.
//!
//! When the registers run out, the value whose next read is furthest ahead,
//! counting loops, goes to memory. A block starts with its values where an
//! already allocated predecessor left them, so an edge moves only what
//! changed. Giving each value one place for its whole life would be simpler,
//! and a loop would then pay for registers that only the code around it
//! needs.
//!
//! [`allocate`] runs these phases, each of which reads what the earlier ones
//! returned:
//!
//! 1. [`flow`] and [`liveness`] say where control and values go.
//! 2. [`scan`] walks the blocks and keeps each value in a register or in
//!    memory at every point. It decides nothing about slots.
//! 3. [`spills`] chooses where each value in memory is written there.
//! 4. [`slots`] gives values that are never in use at once one slot.
//! 5. [`edges`] plans the moves between blocks, and [`slots`] then numbers
//!    the slots again, the busiest first.
//! 6. [`allocation`] puts together what the target reads.
//!
//! [`verify`] checks the result in debug builds.

mod allocation;
#[cfg(test)]
mod banks_tests;
mod called;
mod code;
mod distance;
mod edges;
mod flow;
mod liveness;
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

index!(pub VReg, BlockId, InstId);

/// The code and where its control and values go, which every phase reads.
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

/// Returns the allocation and the points at which it was computed.
///
/// # Errors
///
/// Returns an error when `code` contradicts itself or an instruction needs
/// more registers than there are.
pub fn allocate<R: Register>(code: &Code<R>) -> Result<(Liveness, Allocation<R>), String> {
    let allocated = allocate_recording(code)?;
    Ok((allocated.liveness, allocated.allocation))
}

/// An allocation, and the walk's record that the tests look into.
struct Recorded<R> {
    liveness: Liveness,
    allocation: Allocation<R>,
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "only tests look at every point")
    )]
    states: states::States<R>,
}

fn allocate_recording<R: Register>(code: &Code<R>) -> Result<Recorded<R>, String> {
    code.verify()?;
    let flow = Flow::new(code);
    let liveness = Liveness::build(code, &flow)?;
    let input = Input {
        code,
        flow: &flow,
        liveness: &liveness,
    };
    let scanned = scan::scan(input)?;
    let stores = spills::place_stores(input, &scanned);
    let mut slots = slots::share(input, &scanned.spilled);
    let mut edges = edges::plan(input, &scanned.states, &stores, &slots)?;
    let frames = slots::put_busiest_first(input, &scanned, &stores, &mut slots, &mut edges)?;
    let allocation = allocation::assemble(input, &scanned, &stores, &slots, edges, frames);
    if cfg!(debug_assertions) {
        verify::verify(input, &scanned, &slots, &allocation)?;
    }
    let Scanned { states, .. } = scanned;
    Ok(Recorded {
        liveness,
        allocation,
        states,
    })
}
