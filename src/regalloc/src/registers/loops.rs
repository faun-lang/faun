use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) struct BankPressure {
    pub(super) bank: RegSet,
    pub(super) most: usize,
}

#[derive(PartialEq, Eq)]
pub(super) struct FixedRead<R> {
    pub(super) value: VReg,
    pub(super) register: R,
}

pub(super) struct LoopClobbers<R> {
    pub(super) disturbed: RegSet,
    pub(super) fixed_reads: Vec<FixedRead<R>>,
}

pub(super) struct UsedBanks {
    pub(super) pressures: Vec<BankPressure>,
    pub(super) seen: Vec<VReg>,
}

impl<R: Register> Allocator<'_, R> {
    /// Spills at the head of a loop as Braun and Hack do. Registers are
    /// counted bank by bank: counting the whole file would leave the loop to
    /// spill on every iteration and the back edge to reload.
    pub(super) fn spill_across_loop(
        &mut self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
    ) -> Result<(), String> {
        let Some(last) = self.loop_end(predecessors) else {
            return Ok(());
        };
        let mut candidates = self.unread_in_loop(layout);
        if candidates.is_empty() || !self.can_run_short(last, layout) {
            return Ok(());
        }
        let pressures = self.pressures(&candidates, layout, last);
        let mut sorted = false;
        for BankPressure { bank, most } in pressures {
            let over = self.over_in_bank(layout, bank, most);
            if over == 0 {
                continue;
            }
            if !sorted {
                candidates.sort_by_cached_key(|&value| {
                    std::cmp::Reverse(self.distances.next(layout.entry, value))
                });
                sorted = true;
            }
            let chosen: Vec<_> = candidates
                .iter()
                .copied()
                .filter(|&value| self.takes_room_in(value, bank))
                .take(over)
                .collect();
            for &value in &chosen {
                let slot = self.spill(value)?;
                self.placement.set(value, slot);
            }
            candidates.retain(|value| !chosen.contains(value));
        }
        Ok(())
    }

    pub(super) fn pressures(
        &mut self,
        candidates: &[VReg],
        layout: &BlockPoints,
        last: usize,
    ) -> Vec<BankPressure> {
        match self.one_bank(candidates, layout) {
            Some(bank) => {
                // A value in memory, from any bank, provides its own room,
                // because it is counted among everything live, unless the loop
                // reads it and so needs a register for it there.
                let elsewhere = self
                    .liveness
                    .live(layout.entry)
                    .iter()
                    .filter(|&value| matches!(self.placement.get(value), Some(Location::Spill(_))))
                    .filter(|&value| !self.takes_room_in(value, bank))
                    .filter(|&value| self.is_unread_in_loop(layout, value))
                    .count();
                vec![BankPressure {
                    bank,
                    most: self.most_live(layout, last).saturating_sub(elsewhere),
                }]
            }
            None => self.loop_pressures(layout, last),
        }
    }

    pub(super) fn can_run_short(&self, last: usize, layout: &BlockPoints) -> bool {
        let narrowest = self
            .liveness
            .live(layout.entry)
            .iter()
            .map(|value| self.registers_for(value))
            .min();
        narrowest.is_some_and(|room| self.most_live(layout, last) > room)
    }

    pub(super) fn most_live(&self, layout: &BlockPoints, last: usize) -> usize {
        self.pressure[layout.block.index()..=last]
            .iter()
            .copied()
            .max()
            .unwrap_or(0)
    }

    /// Counting everything live as taking room in this bank is close enough,
    /// and much cheaper than counting bank by bank.
    pub(super) fn one_bank(&self, candidates: &[VReg], layout: &BlockPoints) -> Option<RegSet> {
        let bank = self.homes[candidates.first()?.index()];
        let narrowest = self
            .liveness
            .live(layout.entry)
            .iter()
            .all(|value| self.homes[value.index()].len() >= bank.len());
        let shared = candidates
            .iter()
            .all(|value| self.homes[value.index()] == bank);
        (narrowest && shared).then_some(bank)
    }

    pub(super) fn over_in_bank(&self, layout: &BlockPoints, bank: RegSet, most: usize) -> usize {
        let room = self
            .code
            .registers
            .iter()
            .filter(|&&reg| bank.contains(reg))
            .count();
        let spilled = self
            .liveness
            .live(layout.entry)
            .iter()
            .filter(|&value| matches!(self.placement.get(value), Some(Location::Spill(_))))
            .filter(|&value| self.takes_room_in(value, bank))
            .filter(|&value| self.is_unread_in_loop(layout, value))
            .count();
        most.saturating_sub(room + spilled)
    }

    /// A value in memory is reloaded into a register of `bank` only when it
    /// can go nowhere else.
    pub(super) fn takes_room_in(&self, value: VReg, bank: RegSet) -> bool {
        let home = self.homes[value.index()];
        match self.placement.get(value) {
            Some(Location::Register(reg)) => bank.contains(reg),
            Some(Location::Spill(_)) => home.is_subset(bank),
            None => home.intersects(bank),
        }
    }

    /// A loop expected to run many rounds loads on entry what it reads soon,
    /// rather than on every round. Loading for a loop that runs about once
    /// saves nothing, and the registers taken move what follows the loop.
    pub(super) fn load_for_loop(&mut self, layout: &BlockPoints, predecessors: &[Predecessor]) {
        if self.code.rounds.get(layout.block.index()) != Some(&Rounds::Many) {
            return;
        }
        let Some(last) = self.loop_end(predecessors) else {
            return;
        };
        let next = |value| self.distances.next(layout.entry, value);
        let mut read: Vec<_> = self
            .liveness
            .live(layout.entry)
            .iter()
            .filter(|&value| matches!(self.placement.get(value), Some(Location::Spill(_))))
            .filter(|&value| next(value) < ENTRY_RELOAD_DISTANCE)
            .collect();
        if read.is_empty() {
            return;
        }
        read.sort_by_cached_key(|&value| next(value));
        let disturbed = self.disturbed_in_loop(layout, last).disturbed;
        for value in read {
            let undisturbed = self.homes[value.index()].without(disturbed);
            if let Some(free) = self.free_register(undisturbed) {
                self.placement.set(value, Location::Register(free));
            }
        }
    }

    /// The move happens once, on entry, instead of out of the way and back on
    /// every iteration. With no register to move to, a value the loop never
    /// reads goes to memory.
    pub(super) fn settle_for_loop(
        &mut self,
        layout: &BlockPoints,
        predecessors: &[Predecessor],
    ) -> Result<(), String> {
        let Some(last) = self.loop_end(predecessors) else {
            return Ok(());
        };
        let LoopClobbers {
            disturbed,
            fixed_reads,
        } = self.disturbed_in_loop(layout, last);
        let crossing = self.crossing_in_loop(layout);
        if !crossing.is_empty() {
            self.find_loop_uses(layout, last, &crossing);
        }
        for value in self.liveness.live(layout.entry).iter() {
            let Some(Location::Register(current)) = self.placement.get(value) else {
                continue;
            };
            if crossing.contains(&value)
                && let uses = self.loop_uses[value.index()]
                && !uses.contains(current)
                && let Some(free) = self.free_register(uses.without(disturbed))
            {
                self.placement.set(value, Location::Register(free));
                continue;
            }
            if !disturbed.contains(current)
                || fixed_reads.contains(&FixedRead {
                    value,
                    register: current,
                })
            {
                continue;
            }
            let undisturbed = self.homes[value.index()].without(disturbed);
            if let Some(free) = self.free_register(undisturbed) {
                self.placement.set(value, Location::Register(free));
            } else if self.is_unread_in_loop(layout, value) {
                let slot = self.spill(value)?;
                self.placement.set(value, slot);
            }
        }
        Ok(())
    }

    /// The values that the loop `layout` heads reads, if at all in a
    /// register, where they are not kept: they may cross over every round.
    /// A parameter crosses over on the edges instead.
    pub(super) fn crossing_in_loop(&self, layout: &BlockPoints) -> Vec<VReg> {
        let params = self.code.blocks[layout.block].params;
        let params = &self.code.block_params[params.range()];
        (self.liveness.live(layout.entry).iter())
            .filter(|value| !params.contains(value))
            .filter(|&value| match self.placement.get(value) {
                Some(Location::Register(reg)) => !self.uses[value.index()].contains(reg),
                _ => false,
            })
            .filter(|&value| !self.is_unread_in_loop(layout, value))
            .collect()
    }

    /// A predecessor that is not yet allocated branches back to the head, or
    /// is an arm laid out after a join that is allocated first.
    pub(super) fn loop_end(&self, predecessors: &[Predecessor]) -> Option<usize> {
        predecessors
            .iter()
            .filter(|predecessor| {
                self.state(self.liveness.blocks[predecessor.from.index()].terminator)
                    .is_none()
            })
            .map(|predecessor| predecessor.from.index())
            .max()
    }

    pub(super) fn disturbed_in_loop(&self, layout: &BlockPoints, last: usize) -> LoopClobbers<R> {
        let mut disturbed = RegSet::EMPTY;
        let mut fixed_reads = Vec::new();
        for id in self.instructions_in_loop(layout, last) {
            let inst = self.code.instructions[id];
            let clobbers = self.called.clobbers(id);
            disturbed = disturbed.union(clobbers).union(inst.scratch);
            let offset = usize::from(inst.result.is_some());
            if inst.result.is_some()
                && let Some(Constraint::Fixed(reg)) =
                    self.code.spec(&inst, 0).map(|spec| spec.constraint)
            {
                disturbed.insert(reg);
            }
            for (at, &operand) in self.code.operands[inst.operands.range()].iter().enumerate() {
                if let Some(Constraint::Fixed(reg)) = self
                    .code
                    .spec(&inst, offset + at)
                    .map(|spec| spec.constraint)
                {
                    fixed_reads.push(FixedRead {
                        value: operand,
                        register: reg,
                    });
                }
            }
        }
        LoopClobbers {
            disturbed,
            fixed_reads,
        }
    }

    pub(super) fn instructions_in_loop(
        &self,
        layout: &BlockPoints,
        last: usize,
    ) -> impl Iterator<Item = InstId> {
        // number_points emits blocks in BlockId order.
        let start = layout.block.index();
        debug_assert_eq!(self.liveness.blocks[start].block, layout.block);
        self.liveness.blocks[start..]
            .iter()
            .take_while(move |inner| inner.block.index() <= last)
            .flat_map(|inner| &inner.instructions)
            .map(|points| points.instruction)
    }

    /// Find the registers that every read of each of `values` in a loop takes.
    /// The entries of other values are left holding nothing of use.
    pub(super) fn find_loop_uses(&mut self, layout: &BlockPoints, last: usize, values: &[VReg]) {
        let mut uses = std::mem::take(&mut self.loop_uses);
        for value in values {
            uses[value.index()] = self.uses[value.index()];
        }
        // Where reads disagree, those in the loop may not. An inner loop
        // settles its own, so each instruction is looked at once.
        let disagreed: Vec<_> = (values.iter().map(|value| value.index()))
            .filter(|&value| uses[value].is_empty())
            .collect();
        let innermost = !self.loop_heads[layout.block.index() + 1..=last].contains(&true);
        if innermost && !disagreed.is_empty() {
            for value in disagreed {
                uses[value] = RegSet::ALL;
            }
            for id in self.instructions_in_loop(layout, last) {
                let inst = &self.code.instructions[id];
                let specs = &self.code.specs[inst.specs.range()];
                let specs = &specs[usize::from(inst.result.is_some())..];
                let operands = &self.code.operands[inst.operands.range()];
                for (operand, spec) in operands.iter().zip(specs) {
                    let uses = &mut uses[operand.index()];
                    *uses = uses.intersection(spec.allowed);
                }
            }
        }
        self.loop_uses = uses;
    }

    pub(super) fn is_unread_in_loop(&self, layout: &BlockPoints, value: VReg) -> bool {
        self.distances.next(layout.entry, value) >= distance::LOOP_EXIT_COST
    }

    pub(super) fn unread_in_loop(&self, layout: &BlockPoints) -> Vec<VReg> {
        let block = self.code.blocks[layout.block];
        let params = &self.code.block_params[block.params.range()];
        self.liveness
            .live(layout.entry)
            .iter()
            .filter(|value| !params.contains(value))
            .filter(|&value| matches!(self.placement.get(value), Some(Location::Register(_))))
            .filter(|&value| self.is_unread_in_loop(layout, value))
            .collect()
    }

    /// The banks are ordered narrowest first, so that values spilled to make
    /// room in one bank leave the count of every bank they take room in.
    pub(super) fn loop_pressures(
        &mut self,
        layout: &BlockPoints,
        last: usize,
    ) -> Vec<BankPressure> {
        let start = self
            .liveness
            .blocks
            .iter()
            .position(|other| other.block == layout.block)
            .expect("a block laid out");
        // No bank is short where all that is live fits the narrowest.
        let points: Vec<_> = self.liveness.blocks[start..]
            .iter()
            .take_while(|inner| inner.block.index() <= last)
            .filter(|inner| self.pressure[inner.block.index()] > self.narrowest)
            .flat_map(|inner| inner.entry.index()..=inner.terminator.index())
            .filter(|&at| self.liveness.live_at(at).0.len() > self.narrowest)
            .collect();
        let mut value_banks = std::mem::take(&mut self.value_banks);
        let UsedBanks {
            mut pressures,
            seen,
        } = self.banks_used(&points, &mut value_banks);
        let mut counts = vec![0; pressures.len()];
        for at in points {
            counts.fill(0);
            for value in self.liveness.live_at(at).iter() {
                let bits = value_banks[value.index()];
                for (bank, count) in counts.iter_mut().enumerate() {
                    *count += usize::from(bits >> bank & 1 == 1);
                }
            }
            for (&count, pressure) in counts.iter().zip(&mut pressures) {
                pressure.most = pressure.most.max(count);
            }
        }
        for value in seen {
            value_banks[value.index()] = 0;
        }
        self.value_banks = value_banks;
        pressures
    }

    pub(super) fn banks_used(&self, points: &[usize], value_banks: &mut [u64]) -> UsedBanks {
        let mut seen = Vec::new();
        let mut pressures: Vec<BankPressure> = Vec::new();
        for &at in points {
            for value in self.liveness.live_at(at).iter() {
                if value_banks[value.index()] == 0 {
                    value_banks[value.index()] = 1;
                    seen.push(value);
                    let home = self.homes[value.index()];
                    if !pressures.iter().any(|pressure| pressure.bank == home) {
                        pressures.push(BankPressure {
                            bank: home,
                            most: 0,
                        });
                    }
                }
            }
        }
        pressures.sort_by_key(|pressure| pressure.bank.len());
        pressures.truncate(64);
        for &value in &seen {
            value_banks[value.index()] = pressures
                .iter()
                .enumerate()
                .filter(|(_, pressure)| self.takes_room_in(value, pressure.bank))
                .fold(0, |bits, (at, _)| bits | 1 << at);
        }
        UsedBanks { pressures, seen }
    }
}
