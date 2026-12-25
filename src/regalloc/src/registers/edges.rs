//! Plans the moves on each edge between blocks.
//!
//! Blocks are allocated one at a time, so a block may start with a value in
//! another place than the one before it left it in, even a value that is not
//! a parameter. All of an edge's transfers happen at once.

use super::code::Edge;
use super::slots::Slots;
use super::spills::Stores;
use super::states::States;
use super::{BlockId, Input};
use crate::Register;
use crate::parallel_copy::{self, Distinct, Move, PlanError};

#[derive(Debug)]
pub struct EdgeMoves<R> {
    pub from: BlockId,
    pub target: BlockId,
    pub moves: Vec<Move<R>>,
}

/// Returns the moves in order of the blocks they come from.
pub(super) fn plan<R: Register>(
    input: Input<'_, R>,
    states: &States<R>,
    stores: &Stores<R>,
    slots: &Slots,
) -> Result<Vec<EdgeMoves<R>>, PlanError<R>> {
    let mut planned = Vec::new();
    for (from, block) in input.code.blocks.iter_enumerated() {
        for edge in block.terminator.edges() {
            let copies = copies(input, states, stores, slots, from, edge);
            planned.push(EdgeMoves {
                from,
                target: edge.target,
                moves: parallel_copy::plan(&copies, input.code.copy_scratch)?.into_moves(),
            });
        }
    }
    Ok(planned)
}

fn copies<R: Register>(
    input: Input<'_, R>,
    states: &States<R>,
    stores: &Stores<R>,
    slots: &Slots,
    from: BlockId,
    Edge { target, args }: Edge,
) -> Vec<Move<R>> {
    let Input { code, liveness, .. } = input;
    let leaving = states.leaving(liveness, from);
    let entering = states.entering(liveness, target);
    let mut copies: Vec<_> = (code.args(args).iter().zip(code.params(target)))
        .map(|(&arg, &param)| {
            let source = leaving.spot(arg).expect("an argument is live");
            let destination = entering.spot(param).expect("a parameter has a place");
            Move::between(slots.place(arg, source), slots.place(param, destination))
        })
        .collect();
    let mut distinct = Distinct::default();
    for carried in states.carried(input, from, target) {
        // A slot that already contains the value needs no move into it.
        let is_there = carried.from == carried.to
            || carried.is_to_memory() && stores.is_written(from, carried.value);
        if is_there {
            continue;
        }
        let copy = Move::between(
            slots.place(carried.value, carried.from),
            slots.place(carried.value, carried.to),
        );
        if distinct.new_copy(&copies, copy) {
            copies.push(copy);
        }
    }
    copies
}
