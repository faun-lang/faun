//! Chooses where each value is at the start of a block.

use barb::index::Range;

use super::super::flow::Predecessor;
use super::super::states::{PointState, Spot};
use super::super::{BlockId, BlockPoints, Constraint, VReg};
use super::Walk;
use super::choose::Avoid;
use crate::{RegSet, Register};

/// A value that is read within this many points is worth having in a register
/// at the start of a block. This number was picked by hand, and no others
/// have been measured.
pub(in crate::registers) const SOON: u32 = 64;

/// An edge from an allocated block.
#[derive(Clone, Copy, Debug)]
struct Incoming<'a, R> {
    /// The state at the end of the block it comes from.
    state: PointState<'a, R>,
    args: Range,
    heavy: bool,
}

/// Reused across all block entries in the scan. Collecting the initial
/// placements before installing them keeps the incoming states immutable.
pub(super) struct Entry<R> {
    starts: Vec<Start<R>>,
    unplaced: Vec<(u32, VReg)>,
}

impl<R> Entry<R> {
    pub(super) const fn new() -> Self {
        Self {
            starts: Vec::new(),
            unplaced: Vec::new(),
        }
    }
}

struct Start<R> {
    value: VReg,
    spot: Spot<R>,
}

impl<R: Register> Walk<'_, R> {
    /// Starts the block's values where a predecessor left them, so that the
    /// edge from that predecessor needs few moves.
    pub(super) fn inherit(&mut self, layout: &BlockPoints, entry: &mut Entry<R>) {
        self.inherited(layout, &mut entry.starts);
        for Start { value, spot } in entry.starts.drain(..) {
            match spot {
                Spot::Register(reg) if self.placement.occupant(reg).is_none() => {
                    self.placement.set(value, spot);
                }
                // Another value already starts in this register.
                Spot::Register(_) => {}
                Spot::Memory => self.spill(value),
            }
        }
    }

    fn inherited(&self, layout: &BlockPoints, starts: &mut Vec<Start<R>>) {
        // Prefer a predecessor without a call, because most values are in
        // memory after one. Reloading them on the edge from the call costs
        // little compared to the call itself.
        let Some(first) = self.incoming(layout.block).min_by_key(|edge| edge.heavy) else {
            return;
        };
        // Live sets are sorted. Each carried value must be live at the
        // predecessor's exit, so one merge replaces a search per value.
        let mut leaving = first.state.values();
        starts.extend(
            self.input
                .liveness
                .live(layout.entry)
                .iter()
                .filter(|&value| !self.input.flow.is_param_of(value, layout.block))
                .map(|value| {
                    let (_, left) = leaving
                        .find(|&(from, _)| from == value)
                        .expect("a carried value is live out of its predecessor");
                    let spot = self.carried_start(layout, value, left);
                    Start { value, spot }
                }),
        );
        self.parameter_starts(layout.block, &first, starts);
    }

    fn incoming(&self, block: BlockId) -> impl Iterator<Item = Incoming<'_, R>> {
        let liveness = self.input.liveness;
        (self.input.flow.incoming[block.index()].iter()).filter_map(
            move |&Predecessor { from, args, .. }| {
                let end = liveness.blocks[from.index()].terminator;
                Some(Incoming {
                    state: self.scanned.states.at(liveness, end)?,
                    args,
                    heavy: self.wishes.heavy[from.index()],
                })
            },
        )
    }

    /// Returns where `value` starts, if the chosen predecessor left it in
    /// `left`. A value that another edge has in memory, and that isn't read
    /// soon, starts in memory. That saves a reload on the edge.
    fn carried_start(&self, layout: &BlockPoints, value: VReg, left: Spot<R>) -> Spot<R> {
        if left == Spot::Memory
            || self.input.flow.incoming[layout.block.index()].len() == 1
            || self.distances.next(layout.entry, value) < SOON
        {
            return left;
        }
        let spare = self.input.flow.loops.is_in_loop(layout.block)
            && self.wishes.pressure[layout.block.index()] < self.room_in(self.home(value));
        let in_memory = self
            .incoming(layout.block)
            .filter(|edge| !(edge.heavy && spare))
            .any(|edge| edge.state.spot(value) == Some(Spot::Memory));
        if in_memory { Spot::Memory } else { left }
    }

    /// The parameters that start in the register of an argument. If some
    /// argument is in the register that the parameter should have, that one
    /// is used, and otherwise the chosen predecessor's.
    fn parameter_starts(
        &self,
        block: BlockId,
        first: &Incoming<'_, R>,
        starts: &mut Vec<Start<R>>,
    ) {
        let code = self.input.code;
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
                .filter(|&reg| self.incoming(block).any(|edge| passed(&edge) == Some(reg)));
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
    }

    /// The register that a parameter should start in. In a loop, only the
    /// register of a loop head's parameter counts, because any other may only
    /// be needed after the loop.
    fn expected_register(&self, block: BlockId, param: VReg) -> Option<R> {
        match self.destinations(param).loop_head {
            Some(head) => Some(head),
            None if self.input.flow.loops.is_in_loop(block) => None,
            None => self.wishes.preferences.registers[param.index()],
        }
    }

    /// Gives a place to each value that is live at the start of the block and
    /// has none yet. Parameters come first, then the values that are read
    /// soonest.
    pub(super) fn place_entry(
        &mut self,
        layout: &BlockPoints,
        entry: &mut Entry<R>,
    ) -> Result<(), String> {
        let code = self.input.code;
        let params = code.params(layout.block);
        let specs = code.param_specs(layout.block);
        let mut avoid = Avoid::default();
        for (&param, spec) in params.iter().zip(specs) {
            if let Constraint::Fixed(reg) = spec.constraint {
                self.put_in_register(param, reg, avoid)?;
                avoid.kept.insert(reg);
            }
        }
        for (&param, spec) in params.iter().zip(specs) {
            if self.placement.get(param).is_none() {
                self.put_anywhere(param, spec.allowed, avoid)?;
                avoid.kept |= self.placement.register(param).into_iter().collect();
            }
        }
        // Live values are in value order, so the value breaks distance
        // ties in the same order as the live set.
        entry.unplaced.extend(
            self.input
                .liveness
                .live(layout.entry)
                .iter()
                .filter(|&value| self.placement.get(value).is_none())
                .map(|value| (self.ahead(value), value)),
        );
        entry.unplaced.sort_unstable();
        for (_, value) in entry.unplaced.drain(..) {
            self.put_anywhere(value, RegSet::ALL, avoid)?;
        }
        self.placement.forget_moves();
        self.record_boundary(layout.entry);
        Ok(())
    }
}
