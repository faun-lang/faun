//! Chooses where to store each spilled value.
//!
//! A value never changes, so it only needs to be stored once on any path.
//! Storing it where it is defined is always correct, but wastes a store if
//! the value is only spilled on a path that rarely runs. Storing it at each
//! spill only runs when needed, but a spill in a loop would store the same
//! value on every iteration.
//!
//! [`ahead`] chooses values to store before they are spilled. [`unwritten`]
//! then finds stores that can be left out because every path to them has
//! already stored the value.

mod ahead;
mod unwritten;

use super::scan::{Scanned, Shift};
use super::states::Spot;
use super::{BlockId, Input, Point, VReg};
use crate::Register;
use ahead::Ahead;
use unwritten::Unwritten;

/// The stores of values to their slots.
pub(super) struct Stores<R> {
    /// The stores that [`ahead`] chose, sorted by point.
    pub(super) writes: Vec<Write<R>>,
    /// The scan's moves, without moves to memory of values that are already
    /// stored.
    pub(super) shifts: Vec<Shift<R>>,
    at_definition: Vec<bool>,
    unwritten: Unwritten,
}

/// A store of `value` from the register it is in at a point.
#[derive(Clone, Copy, Debug)]
pub(super) struct Write<R> {
    pub(super) at: Point,
    pub(super) value: VReg,
    pub(super) register: R,
}

impl<R> Stores<R> {
    /// Whether every path to the end of `from` has stored `value`.
    pub(super) fn is_written(&self, from: BlockId, value: VReg) -> bool {
        self.at_definition[value.index()] || self.unwritten.is_written(from, value)
    }
}

pub(super) fn place_stores<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>) -> Stores<R> {
    let mut ahead = ahead::choose(input, scanned);
    let unwritten = Unwritten::solve(input, scanned, &ahead);
    let shifts = unwritten.leave_out_repeats(input, scanned, &mut ahead.at_entry);
    Stores {
        writes: writes(input, scanned, &ahead),
        shifts,
        at_definition: ahead.at_definition,
        unwritten,
    }
}

fn writes<R: Register>(input: Input<'_, R>, scanned: &Scanned<R>, ahead: &Ahead) -> Vec<Write<R>> {
    let Input { code, liveness, .. } = input;
    let mut writes = Vec::new();
    // A parameter that starts in memory needs no store.
    let mut write = |at, value, spot| {
        if let Some(Spot::Register(register)) = spot {
            writes.push(Write {
                at,
                value,
                register,
            });
        }
    };
    let is_written_defined = |value: VReg| ahead.at_definition[value.index()];
    for block in &liveness.blocks {
        let entering = scanned.states.entering(liveness, block.block);
        let params = code.params(block.block).iter();
        let defined = params.filter(|&&param| is_written_defined(param));
        for &value in defined.chain(&ahead.at_entry[block.block.index()]) {
            write(block.entry, value, entering.spot(value));
        }
        for points in &block.instructions {
            if let Some(result) = code.instructions[points.instruction].result
                && is_written_defined(result)
            {
                let spot = scanned.results[points.instruction.index()];
                write(points.late, result, spot);
            }
        }
    }
    writes
}
