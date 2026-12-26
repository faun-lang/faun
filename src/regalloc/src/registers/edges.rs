//! Plans the moves on each edge between blocks.
//!
//! Blocks are allocated one at a time, so the end of one block and the start
//! of the next may disagree about where a value is. For example, a value may
//! be in a register at the end of an arm and in memory where the arms join.
//! The edge then stores it. An edge also copies its arguments to the
//! parameters of its target. All of these copies happen at once.

use super::code::Edge;
use super::slots::Slots;
use super::spills::Stores;
use super::states::States;
use super::{BlockId, Input};
use crate::Register;
use crate::parallel_copy::{self, Move, PlanError};

#[derive(Debug)]
pub struct EdgeMoves<R> {
    pub from: BlockId,
    pub target: BlockId,
    pub moves: Vec<Move<R>>,
}

/// Returns one entry for each edge, in order of the block it comes from.
pub(super) fn plan<R: Register>(
    input: Input<'_, R>,
    states: &States<R>,
    stores: &Stores<R>,
    slots: &Slots,
) -> Result<Vec<EdgeMoves<R>>, PlanError<R>> {
    let mut planned = Vec::new();
    let mut copies = Vec::new();
    for (from, block) in input.code.blocks.iter_enumerated() {
        for edge in block.terminator.edges() {
            copies.clear();
            collect(input, states, stores, slots, from, edge, &mut copies);
            planned.push(EdgeMoves {
                from,
                target: edge.target,
                moves: parallel_copy::plan(&copies, input.code.copy_scratch)?.into_moves(),
            });
        }
    }
    Ok(planned)
}

fn collect<R: Register>(
    input: Input<'_, R>,
    states: &States<R>,
    stores: &Stores<R>,
    slots: &Slots,
    from: BlockId,
    Edge { target, args }: Edge,
    copies: &mut Vec<Move<R>>,
) {
    let Input { code, liveness, .. } = input;
    let leaving = states.leaving(liveness, from);
    let entering = states.entering(liveness, target);
    copies.extend(
        code.args(args)
            .iter()
            .zip(code.params(target))
            .map(|(&arg, &param)| {
                let source = leaving.spot(arg).expect("an argument is live");
                let destination = entering.spot(param).expect("a parameter has a place");
                Move::between(slots.place(arg, source), slots.place(param, destination))
            }),
    );
    for carried in states.carried(input, from, target) {
        // The value's slot may already contain it from an earlier store.
        let is_there = carried.from == carried.to
            || carried.is_to_memory() && stores.is_written(from, carried.value);
        if is_there {
            continue;
        }
        let copy = Move::between(
            slots.place(carried.value, carried.from),
            slots.place(carried.value, carried.to),
        );
        copies.push(copy);
    }
}
