use super::*;

/// See [`Allocator::entry_location`].
pub(super) const ENTRY_RELOAD_DISTANCE: u32 = 64;

#[derive(Clone, Copy, Debug)]
pub(super) struct Incoming<'a, R> {
    pub(super) state: PointState<'a, R>,
    pub(super) args: Range,
    pub(super) heavy: bool,
}

pub(super) struct EntryLocation<R> {
    pub(super) value: VReg,
    pub(super) location: Location<R>,
}

impl<R: Register> Allocator<'_, R> {
    /// A block started from scratch would make every edge into it move
    /// everything back.
    pub(super) fn inherit(&mut self, layout: &BlockPoints, predecessors: &[Predecessor]) {
        for EntryLocation { value, location } in self.predecessor_locations(layout, predecessors) {
            let free = match location {
                Location::Register(reg) => self.placement.occupant(reg).is_none(),
                Location::Spill(_) => true,
            };
            if free && self.placement.get(value).is_none() {
                self.placement.set(value, location);
            }
        }
    }

    pub(super) fn predecessor_locations(
        &self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
    ) -> Vec<EntryLocation<R>> {
        // A predecessor that is neither rare nor makes a call comes first, so
        // that a value that lived across a call is brought back on the call's
        // path, where the call costs far more than the reload.
        let incoming: Vec<_> = predecessors
            .iter()
            .filter_map(|&Predecessor { from, args }| {
                let exit = self.liveness.blocks[from.index()].terminator;
                Some(Incoming {
                    state: self.state(exit)?,
                    args,
                    heavy: self.is_heavy(from),
                })
            })
            .collect();
        let Some(first) = incoming
            .iter()
            .find(|edge| !edge.heavy)
            .or_else(|| incoming.first())
        else {
            return Vec::new();
        };
        let location_of = |value: VReg| first.state.location(value);
        let block = self.code.blocks[layout.block];
        let params = &self.code.block_params[block.params.range()];
        let mut locations: Vec<_> = self
            .liveness
            .live(layout.entry)
            .iter()
            .filter(|value| !params.contains(value))
            .filter_map(|value| {
                let from = location_of(value)?;
                let location = self.entry_location(layout, &incoming, value, from);
                Some(EntryLocation { value, location })
            })
            .collect();
        let args = &self.code.operands[first.args.range()];
        locations.extend(self.parameter_locations(layout.block, args, location_of, &incoming));
        locations
    }

    /// A parameter starts in its argument's register only in its best bank,
    /// or every loop iteration would move it. One already in its expected
    /// register stays, or edges out of nested arms would move it to and fro.
    pub(super) fn parameter_locations(
        &self,
        block: BlockId,
        args: &[VReg],
        location_of: impl Fn(VReg) -> Option<Location<R>>,
        incoming: &[Incoming<'_, R>],
    ) -> Vec<EntryLocation<R>> {
        let id = block;
        let block = self.code.blocks[block];
        let params = &self.code.block_params[block.params.range()];
        let specs = &self.code.block_param_specs[block.params.range()];
        let mut locations = Vec::new();
        for (position, ((&param, &arg), spec)) in params.iter().zip(args).zip(specs).enumerate() {
            let inherited = match location_of(arg) {
                Some(Location::Register(reg)) => Some(reg),
                _ => None,
            };
            let start = self
                .expected_register_on_edge(id, param, position, incoming)
                .or(inherited);
            if let (Some(reg), Constraint::Any) = (start, spec.constraint)
                && spec.allowed.contains(reg)
                && self.homes[param.index()].contains(reg)
            {
                locations.push(EntryLocation {
                    value: param,
                    location: Location::Register(reg),
                });
            }
        }
        locations
    }

    /// A parameter that goes around a loop starts in the register the loop's
    /// start keeps, where an edge has it there already. Any other in a loop
    /// stays where the incoming edge left it, because that edge is taken on
    /// every iteration and the return only once.
    pub(super) fn expected_register_on_edge(
        &self,
        block: BlockId,
        param: VReg,
        position: usize,
        incoming: &[Incoming<'_, R>],
    ) -> Option<R> {
        let expected = match self.destination_registers(param).loop_head {
            Some(head) => head,
            None if self.distances.is_in_loop(block) => return None,
            None => self.preferred[param.index()]?,
        };
        incoming
            .iter()
            .any(|incoming| {
                self.code.operands[incoming.args.range()]
                    .get(position)
                    .is_some_and(|&arg| {
                        incoming.state.location(arg) == Some(Location::Register(expected))
                    })
            })
            .then_some(expected)
    }

    /// A value another edge left in memory starts there unless the block reads
    /// it soon. Reloading it on that edge only to wait would be for nothing.
    /// A heavy edge into a loop with a register to spare reloads it all the
    /// same, or the loop would reload it on every iteration for its head.
    pub(super) fn entry_location(
        &self,
        layout: &BlockPoints,
        incoming: &[Incoming<'_, R>],
        value: VReg,
        inherited: Location<R>,
    ) -> Location<R> {
        let soon = self.distances.next(layout.entry, value) < ENTRY_RELOAD_DISTANCE;
        if soon || matches!(inherited, Location::Spill(_)) {
            return inherited;
        }
        let spare = self.distances.is_in_loop(layout.block)
            && self.pressure[layout.block.index()] < self.registers_for(value);
        incoming
            .iter()
            .filter(|edge| !(edge.heavy && spare))
            .find_map(|edge| match edge.state.location(value) {
                Some(slot @ Location::Spill(_)) => Some(slot),
                _ => None,
            })
            .unwrap_or(inherited)
    }

    pub(super) fn allocate_entry(&mut self, layout: &BlockPoints) -> Result<(), String> {
        let block = self.code.blocks[layout.block];
        self.now = Position {
            block: layout.block,
            point: layout.entry,
        };
        let params = &self.code.block_params[block.params.range()];
        let specs = &self.code.block_param_specs[block.params.range()];
        let mut protected = Vec::new();
        for (&value, &spec) in params.iter().zip(specs) {
            if let Constraint::Fixed(reg) = spec.constraint {
                self.put_in_register(value, reg, &protected)?;
                protected.push(value);
            }
        }
        for (&value, spec) in params.iter().zip(specs) {
            if self.placement.get(value).is_none() {
                self.put_anywhere(value, &protected, spec.allowed)?;
                protected.push(value);
            }
        }
        self.fill_live(layout.entry, &protected)?;
        self.placement.changes.clear();
        self.record(layout.entry);
        Ok(())
    }

    pub(super) fn fill_live(&mut self, point: Point, protected: &[VReg]) -> Result<(), String> {
        let live = &self.liveness.live(point);
        if live.iter().all(|value| self.placement.get(value).is_some()) {
            return Ok(());
        }
        let mut unplaced: Vec<_> = live
            .iter()
            .filter(|&value| self.placement.get(value).is_none())
            .collect();
        unplaced.sort_by_cached_key(|&value| self.ahead(value));
        for value in unplaced {
            self.put_anywhere(value, protected, RegSet::ALL)?;
        }
        Ok(())
    }

    pub(super) fn registers_for(&self, value: VReg) -> usize {
        let home = self.homes[value.index()];
        self.code
            .registers
            .iter()
            .filter(|&&reg| home.contains(reg))
            .count()
    }
}
