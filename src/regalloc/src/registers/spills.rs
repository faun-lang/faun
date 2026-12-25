//! Decides where each spilled value is written to its slot.
//!
//! A value never changes, so along any path only its first spill needs a
//! store. A store at the definition covers every path, but runs each time
//! the value is defined, even if the value is spilled only on a cold path.
//! A store at the spill runs only there, but repeats on each iteration of a
//! loop that contains the spill and not the definition, and several of them
//! are more code.
//!
//! [`ahead`] chooses the stores worth making before the spills. A store is
//! then left out where every path to it has written the value already
//! ([`unwritten`]).

mod ahead;
mod unwritten;

use super::scan::{Scanned, Shift};
use super::states::Spot;
use super::{BlockId, Input, Point, VReg};
use crate::Register;
use ahead::Ahead;
use unwritten::Unwritten;

/// Where values are written to their slots.
pub(super) struct Stores<R> {
    /// Those made apart from moving the value to memory, in order of point.
    pub(super) writes: Vec<Write<R>>,
    /// The walk's shifts, but for those that take a value to a slot that
    /// already contains it.
    pub(super) shifts: Vec<Shift<R>>,
    at_definition: Vec<bool>,
    unwritten: Unwritten,
}

/// A value is written to its slot from the register it is in at a point.
#[derive(Clone, Copy, Debug)]
pub(super) struct Write<R> {
    pub(super) at: Point,
    pub(super) value: VReg,
    pub(super) register: R,
}

impl<R> Stores<R> {
    /// Whether the slot of `value` contains it at the end of `from`.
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
    // A parameter may start in its slot.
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
