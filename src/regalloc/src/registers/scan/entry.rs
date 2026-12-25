//! Where a block's values are as it starts.

use barb::index::Range;

use super::super::flow::Predecessor;
use super::super::states::{PointState, Spot};
use super::super::{BlockId, BlockPoints, Constraint, VReg};
use super::Walk;
use crate::{RegSet, Register};

/// How near its next read is when a value is worth having in a register as a
/// block starts. It is chosen by hand, and nothing has measured others.
pub(in crate::registers) const SOON: u32 = 64;

/// An edge from a block already allocated.
#[derive(Clone, Copy, Debug)]
struct Incoming<'a, R> {
    /// The state at the end of that block.
    state: PointState<'a, R>,
    args: Range,
    heavy: bool,
}

struct Start<R> {
    value: VReg,
    spot: Spot<R>,
}

impl<R: Register> Walk<'_, R> {
    /// Starts the block's values where a predecessor left them. A block
    /// started from scratch would make every edge into it move everything
    /// back.
    pub(super) fn inherit(&mut self, layout: &BlockPoints) {
        for Start { value, spot } in self.inherited(layout) {
            let free = match spot {
                Spot::Register(reg) => self.placement.occupant(reg).is_none(),
                Spot::Memory => true,
            };
            if free && self.placement.get(value).is_none() {
                match spot {
                    Spot::Register(_) => self.placement.set(value, spot),
                    Spot::Memory => self.spill(value),
                }
            }
        }
    }

    fn inherited(&self, layout: &BlockPoints) -> Vec<Start<R>> {
        let incoming = self.incoming(layout.block);
        // A predecessor that is neither rare nor makes a call comes first, so
        // that a value that lived across a call is brought back on the call's
        // path, where the call costs far more than the reload.
        let Some(first) = (incoming.iter().find(|edge| !edge.heavy)).or_else(|| incoming.first())
        else {
            return Vec::new();
        };
        let params = self.input.code.params(layout.block);
        let mut starts: Vec<_> = (self.input.liveness.live(layout.entry).iter())
            .filter(|value| !params.contains(value))
            .filter_map(|value| {
                let left = first.state.spot(value)?;
                let spot = self.carried_start(layout, &incoming, value, left);
                Some(Start { value, spot })
            })
            .collect();
        starts.extend(self.parameter_starts(layout.block, first, &incoming));
        starts
    }

    fn incoming(&self, block: BlockId) -> Vec<Incoming<'_, R>> {
        let liveness = self.input.liveness;
        (self.input.flow.incoming[block.index()].iter())
            .filter_map(|&Predecessor { from, args }| {
                let end = liveness.blocks[from.index()].terminator;
                Some(Incoming {
                    state: self.scanned.states.at(liveness, end)?,
                    args,
                    heavy: self.wishes.heavy[from.index()],
                })
            })
            .collect()
    }

    /// A value another edge left in memory starts there unless the block reads
    /// it soon. Reloading it on that edge only to wait would be for nothing.
    /// A heavy edge into a loop with a register to spare reloads it all the
    /// same, or the loop would reload it on every iteration for its head.
    fn carried_start(
        &self,
        layout: &BlockPoints,
        incoming: &[Incoming<'_, R>],
        value: VReg,
        left: Spot<R>,
    ) -> Spot<R> {
        if left == Spot::Memory || self.distances.next(layout.entry, value) < SOON {
            return left;
        }
        let spare = self.input.flow.loops.is_in_loop(layout.block)
            && self.wishes.pressure[layout.block.index()] < self.room_in(self.home(value));
        let in_memory = incoming
            .iter()
            .filter(|edge| !(edge.heavy && spare))
            .any(|edge| edge.state.spot(value) == Some(Spot::Memory));
        if in_memory { Spot::Memory } else { left }
    }

    /// A parameter starts in its argument's register only in its best bank,
    /// or every loop iteration would move it. One already in its expected
    /// register stays, or edges out of nested arms would move it to and fro.
    fn parameter_starts(
        &self,
        block: BlockId,
        first: &Incoming<'_, R>,
        incoming: &[Incoming<'_, R>],
    ) -> Vec<Start<R>> {
        let code = self.input.code;
        let mut starts = Vec::new();
        for (position, (&param, spec)) in
            (code.params(block).iter().zip(code.param_specs(block))).enumerate()
        {
            let passed =
                |edge: &Incoming<'_, R>| match edge.state.spot(code.args(edge.args)[position]) {
                    Some(Spot::Register(reg)) => Some(reg),
                    _ => None,
                };
            let expected = self
                .expected_register(block, param)
                .filter(|&reg| incoming.iter().any(|edge| passed(edge) == Some(reg)));
            if let Some(reg) = expected.or_else(|| passed(first))
                && spec.constraint == Constraint::Any
                && spec.allowed.intersection(self.home(param)).contains(reg)
            {
                starts.push(Start {
                    value: param,
                    spot: Spot::Register(reg),
                });
            }
        }
        starts
    }

    /// A parameter that goes around a loop starts in the register the loop's
    /// start keeps, where an edge has it there already. Any other in a loop
    /// stays where the incoming edge left it, because that edge is taken on
    /// every iteration and the return only once.
    fn expected_register(&self, block: BlockId, param: VReg) -> Option<R> {
        match self.destinations(param).loop_head {
            Some(head) => Some(head),
            None if self.input.flow.loops.is_in_loop(block) => None,
            None => self.wishes.preferences.registers[param.index()],
        }
    }

    /// Places every value live as the block starts that has no place yet,
    /// those read soonest first.
    pub(super) fn place_entry(&mut self, layout: &BlockPoints) -> Result<(), String> {
        let code = self.input.code;
        let params = code.params(layout.block);
        let specs = code.param_specs(layout.block);
        let mut protected = Vec::new();
        for (&param, spec) in params.iter().zip(specs) {
            if let Constraint::Fixed(reg) = spec.constraint {
                self.put_in_register(param, reg, &protected)?;
                protected.push(param);
            }
        }
        for (&param, spec) in params.iter().zip(specs) {
            if self.placement.get(param).is_none() {
                self.put_anywhere(param, &protected, spec.allowed)?;
                protected.push(param);
            }
        }
        let mut unplaced: Vec<_> = (self.input.liveness.live(layout.entry).iter())
            .filter(|&value| self.placement.get(value).is_none())
            .collect();
        unplaced.sort_by_cached_key(|&value| self.ahead(value));
        for value in unplaced {
            self.put_anywhere(value, &protected, RegSet::ALL)?;
        }
        self.placement.forget_moves();
        self.record_boundary(layout.entry);
        Ok(())
    }
}
