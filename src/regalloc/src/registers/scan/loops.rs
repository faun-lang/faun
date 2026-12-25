//! Moves values at the start of a loop, so that the loop doesn't move them on
//! every iteration.
//!
//! If the loop needs more registers than there are, values that it doesn't
//! read are spilled. A value in a register that the loop overwrites, or can't
//! read it from, moves to another register. If none is free and the loop
//! doesn't read the value, it goes to memory. If the loop is expected to
//! repeat many times, values in memory that it reads soon are loaded.

use std::cmp::Reverse;

use super::super::distance::LOOP_EXIT_COST;
use super::super::flow::{Loops, Predecessor};
use super::super::liveness::LiveSet;
use super::super::states::Spot;
use super::super::{BlockPoints, Constraint, Input, InstId, Rounds, VReg};
use super::Walk;
use super::entry::SOON;
use crate::{RegSet, Register};

/// The blocks of a loop, or if `head` is only where branches join, the blocks
/// from there to its last predecessor.
#[derive(Clone, Copy)]
struct Span<'a> {
    head: &'a BlockPoints,
    /// The blocks from the head to the last one. Some may not be in the loop.
    range: &'a [BlockPoints],
    loops: &'a Loops,
}

impl<'a> Span<'a> {
    fn blocks(self) -> impl Iterator<Item = &'a BlockPoints> {
        let is_loop = self.loops.is_head(self.head.block);
        (self.range.iter())
            .filter(move |block| !is_loop || self.loops.contains(self.head.block, block.block))
    }

    fn instructions(self) -> impl Iterator<Item = InstId> + 'a {
        (self.blocks().flat_map(|block| &block.instructions)).map(|points| points.instruction)
    }
}

/// The greatest number of values in `bank` that are live at once. A bank is a
/// set of registers that some value can be kept in, such as the float
/// registers.
#[derive(Clone, Copy, Debug)]
struct BankPressure {
    bank: RegSet,
    most: usize,
}

/// A value that the loop reads, in a register that some instruction can't
/// read it from. An example is an integer register for a value that is read
/// by a float instruction. It might be copied on every iteration.
struct Crossing {
    value: VReg,
    /// The registers that every read of the value allows. If there are none
    /// and the loop contains no other loop, this only counts the reads in the
    /// loop.
    uses: RegSet,
}

impl<'a, R: Register> Walk<'a, R> {
    /// Moves values at the start of `head`, if it has a predecessor that
    /// isn't allocated yet. Such a block usually starts a loop. If it
    /// doesn't, values may be spilled, but nothing else is moved.
    pub(super) fn prepare_loop(&mut self, head: &'a BlockPoints) {
        let Some(spanned) = self.span_from(head) else {
            return;
        };
        self.spill_across_loop(spanned);
        // A block where branches join runs as often as the code after it, so
        // moving a value there saves nothing.
        if !self.input.flow.loops.is_head(head.block) {
            return;
        }
        let overwritten = self.overwritten_in(spanned);
        self.settle_for_loop(spanned, overwritten);
        // Loading ahead of a loop that runs about once saves nothing, and
        // uses registers that the code after it may need.
        if self.input.code.rounds.get(head.block.index()) == Some(&Rounds::Many) {
            self.load_for_loop(spanned, overwritten);
        }
    }

    /// Returns the blocks from `head` to its last predecessor that isn't
    /// allocated yet. That is usually the end of the loop, but can be an arm
    /// of a branch if `head` is where the arms join.
    fn span_from(&self, head: &'a BlockPoints) -> Option<Span<'a>> {
        let last = (self.input.flow.incoming[head.block.index()].iter())
            .filter(|edge| !self.is_allocated(edge.from))
            .map(|&Predecessor { from, .. }| from.index())
            .max()?;
        // Blocks are laid out in order of their numbers.
        let range = self.input.liveness.blocks.get(head.block.index()..=last)?;
        (!range.is_empty()).then_some(Span {
            head,
            range,
            loops: &self.input.flow.loops,
        })
    }

    /// Spills values that the loop doesn't read, if the loop needs their
    /// registers. This follows Braun and Hack, "Register Spilling and
    /// Live-Range Splitting for SSA-Form Programs", but counts each bank
    /// separately. A loop can run out of float registers while integer
    /// registers are free.
    fn spill_across_loop(&mut self, spanned: Span<'a>) {
        let mut candidates: Vec<_> = (self.live_at_head(spanned).iter())
            .filter(|&value| self.placement.register(value).is_some())
            .filter(|&value| self.is_unread_in_loop(value) && !self.is_param(value, spanned))
            .collect();
        if candidates.is_empty() || !self.can_run_short(spanned) {
            return;
        }
        candidates.sort_by_cached_key(|&value| Reverse(self.ahead(value)));
        for pressure in self.pressures(&candidates, spanned) {
            let mut over = self.over_in_bank(spanned, pressure);
            candidates.retain(|&value| {
                let chosen = over > 0 && self.takes_room_in(value, pressure.bank);
                if chosen {
                    over -= 1;
                    self.spill(value);
                }
                !chosen
            });
        }
    }

    fn live_at_head(&self, spanned: Span<'a>) -> LiveSet<'a> {
        self.input.liveness.live(spanned.head.entry)
    }

    /// Whether the next read of `value` is probably after a loop. Leaving a
    /// loop adds [`LOOP_EXIT_COST`] to the distance. A read that far away in
    /// the same loop also counts.
    fn is_unread_in_loop(&self, value: VReg) -> bool {
        self.ahead(value) >= LOOP_EXIT_COST
    }

    fn can_run_short(&self, spanned: Span<'a>) -> bool {
        let narrowest = (self.live_at_head(spanned).iter())
            .map(|value| self.room_in(self.home(value)))
            .min();
        narrowest.is_some_and(|room| self.most_live(spanned) > room)
    }

    fn is_param(&self, value: VReg, spanned: Span<'a>) -> bool {
        (self.input.flow).is_param_of(value, spanned.head.block)
    }

    /// The number of allocatable registers in `bank`.
    pub(super) fn room_in(&self, bank: RegSet) -> usize {
        bank.intersection(self.wishes.file).len()
    }

    fn most_live(&self, spanned: Span<'a>) -> usize {
        spanned
            .blocks()
            .map(|block| self.wishes.pressure[block.block.index()])
            .max()
            .unwrap_or(0)
    }

    fn pressures(&self, candidates: &[VReg], spanned: Span<'a>) -> Vec<BankPressure> {
        let Some(bank) = self.one_bank(candidates, spanned) else {
            return self.loop_pressures(spanned);
        };
        // `most_live` counts every live value, whatever its bank. Values of
        // other banks that are in memory take no register, so they are
        // subtracted, unless the loop reads them.
        let elsewhere = (self.live_at_head(spanned).iter())
            .filter(|&value| self.placement.is_in_memory(value))
            .filter(|&value| !self.takes_room_in(value, bank) && self.is_unread_in_loop(value))
            .count();
        vec![BankPressure {
            bank,
            most: self.most_live(spanned).saturating_sub(elsewhere),
        }]
    }

    /// The bank of all `candidates`, if they share one and no live value has
    /// a smaller one. Then the bank's registers are the ones that run out
    /// first, and counting every live value is close enough. This is much
    /// cheaper than counting each bank.
    fn one_bank(&self, candidates: &[VReg], spanned: Span<'a>) -> Option<RegSet> {
        let bank = self.home(*candidates.first()?);
        let shared = candidates.iter().all(|&value| self.home(value) == bank);
        let narrowest =
            (self.live_at_head(spanned).iter()).all(|value| self.home(value).len() >= bank.len());
        (shared && narrowest).then_some(bank)
    }

    /// Returns the pressure on each bank, smallest bank first. A value that
    /// is spilled for a small bank then also counts as spilled for the larger
    /// ones that contain it.
    fn loop_pressures(&self, spanned: Span<'a>) -> Vec<BankPressure> {
        let liveness = self.input.liveness;
        // A bank can only run out at a point where more values are live than
        // fit the smallest one.
        let narrowest = self.wishes.narrowest;
        let mut crowded: Vec<_> = spanned
            .blocks()
            .filter(|block| self.wishes.pressure[block.block.index()] > narrowest)
            .flat_map(|block| block.entry.index()..=block.terminator.index())
            .map(|at| liveness.live_at(at))
            .filter(|live| live.len() > narrowest)
            .collect();
        // Points with the same live values often share one slice.
        crowded.dedup_by(|left, right| std::ptr::eq(left.0, right.0));
        let mut banks = Vec::new();
        for value in crowded.iter().flat_map(|live| live.iter()) {
            let home = self.home(value);
            if !banks.contains(&home) {
                banks.push(home);
            }
        }
        banks.sort_by_key(|bank| bank.len());
        let most = |bank| {
            let taking = |live: &LiveSet<'_>| {
                (live.iter().filter(|&value| self.takes_room_in(value, bank))).count()
            };
            crowded.iter().map(taking).max().unwrap_or(0)
        };
        (banks.into_iter())
            .map(|bank| BankPressure {
                bank,
                most: most(bank),
            })
            .collect()
    }

    /// The number of values in registers of the bank that have to be spilled.
    fn over_in_bank(&self, spanned: Span<'a>, BankPressure { bank, most }: BankPressure) -> usize {
        let spilled = (self.live_at_head(spanned).iter())
            .filter(|&value| self.placement.is_in_memory(value))
            .filter(|&value| self.takes_room_in(value, bank) && self.is_unread_in_loop(value))
            .count();
        most.saturating_sub(self.room_in(bank) + spilled)
    }

    /// Whether `value` takes a register of `bank`. A value in memory only
    /// counts if all of the registers that suit it are in `bank`.
    fn takes_room_in(&self, value: VReg, bank: RegSet) -> bool {
        match self.placement.register(value) {
            Some(reg) => bank.contains(reg),
            None if self.placement.is_in_memory(value) => self.home(value).is_subset(bank),
            None => self.home(value).intersects(bank),
        }
    }

    /// Moves values out of registers that the loop overwrites or can't read
    /// them from. If there is no free register for one that the loop doesn't
    /// read, it goes to memory.
    fn settle_for_loop(&mut self, spanned: Span<'a>, overwritten: RegSet) {
        let crossing = self.crossing_in(spanned);
        let wanted = self.wanted_in(spanned, overwritten);
        for value in self.live_at_head(spanned).iter() {
            let Some(current) = self.placement.register(value) else {
                continue;
            };
            if let Ok(at) = crossing.binary_search_by_key(&value, |crossing| crossing.value)
                && let uses = crossing[at].uses
                && !uses.contains(current)
                && let Some(free) = self.free_register(uses.without(overwritten))
            {
                self.placement.set(value, Spot::Register(free));
                continue;
            }
            let disturbed = overwritten.intersection(self.disturbing(value, spanned));
            if !disturbed.contains(current) || wanted.contains(current) {
                continue;
            }
            if let Some(free) = self.free_register(self.home(value).without(overwritten)) {
                self.placement.set(value, Spot::Register(free));
            } else if self.is_unread_in_loop(value) {
                self.spill(value);
            }
        }
    }

    /// The registers that are overwritten while `value` is live. For a
    /// parameter of the loop's head, this includes the registers that are
    /// overwritten while its value for the next iteration is live.
    fn disturbing(&self, value: VReg, spanned: Span<'a>) -> RegSet {
        let Input { code, flow, .. } = self.input;
        let head = spanned.head.block;
        let mut disturbing = self.hazards[value.index()];
        if let Some(at) = code.params(head).iter().position(|&param| param == value) {
            for edge in flow.incoming[head.index()]
                .iter()
                .filter(|edge| edge.closes_loop)
            {
                disturbing |= self.hazards[code.args(edge.args)[at].index()];
            }
        }
        disturbing
    }

    /// The registers that the loop's instructions overwrite: those of calls,
    /// scratch registers, and fixed operand and result registers.
    fn overwritten_in(&self, spanned: Span<'a>) -> RegSet {
        let code = self.input.code;
        let mut overwritten = RegSet::EMPTY;
        for id in spanned.instructions() {
            let inst = &code.instructions[id];
            overwritten |= self.called.clobbers()[id]
                .union(inst.scratch)
                .union(code.fixed_registers(inst));
        }
        overwritten
    }

    /// The registers that some instruction of the loop has to read their
    /// current value from. These values stay where they are, even if the loop
    /// overwrites the register.
    fn wanted_in(&self, spanned: Span<'a>, overwritten: RegSet) -> RegSet {
        let code = self.input.code;
        let mut wanted = RegSet::EMPTY;
        if !overwritten.intersects(self.placement.occupied()) {
            return wanted;
        }
        for id in spanned.instructions() {
            let inst = &code.instructions[id];
            for (&value, spec) in code.reads(inst).iter().zip(code.read_specs(inst)) {
                if let Constraint::Fixed(reg) = spec.constraint
                    && self.placement.occupant(reg) == Some(value)
                {
                    wanted.insert(reg);
                }
            }
        }
        wanted
    }

    /// The [`Crossing`] values, in order. Parameters are left out, because
    /// edges move them.
    fn crossing_in(&self, spanned: Span<'a>) -> Vec<Crossing> {
        let all_uses = &self.wishes.banks.uses;
        let mut crossing: Vec<_> = (self.live_at_head(spanned).iter())
            .filter(|&value| {
                (self.placement.register(value))
                    .is_some_and(|reg| !all_uses[value.index()].contains(reg))
            })
            .filter(|&value| !self.is_param(value, spanned) && !self.is_unread_in_loop(value))
            .map(|value| Crossing {
                value,
                uses: all_uses[value.index()],
            })
            .collect();
        // Reads that disagree over the whole program may agree in the loop.
        // This only looks at innermost loops, so that each instruction is
        // visited once.
        let is_innermost =
            !(spanned.blocks().skip(1)).any(|block| self.input.flow.loops.is_head(block.block));
        if is_innermost && crossing.iter().any(|crossing| crossing.uses.is_empty()) {
            self.narrow_to_loop(&mut crossing, spanned);
        }
        crossing
    }

    /// For the values whose reads disagree, sets `uses` to the registers that
    /// every read in the loop allows.
    fn narrow_to_loop(&self, crossing: &mut [Crossing], spanned: Span<'a>) {
        let code = self.input.code;
        for crossing in &mut *crossing {
            if crossing.uses.is_empty() {
                crossing.uses = RegSet::ALL;
            }
        }
        for id in spanned.instructions() {
            let inst = &code.instructions[id];
            for (value, spec) in code.reads(inst).iter().zip(code.read_specs(inst)) {
                if let Ok(at) = crossing.binary_search_by_key(value, |crossing| crossing.value) {
                    crossing[at].uses &= spec.allowed;
                }
            }
        }
    }

    /// Loads values that the loop reads soon, if registers are free.
    fn load_for_loop(&mut self, spanned: Span<'a>, overwritten: RegSet) {
        let mut read: Vec<_> = (self.live_at_head(spanned).iter())
            .filter(|&value| self.placement.is_in_memory(value) && self.ahead(value) < SOON)
            .collect();
        read.sort_by_cached_key(|&value| self.ahead(value));
        for value in read {
            if let Some(free) = self.free_register(self.home(value).without(overwritten)) {
                self.placement.set(value, Spot::Register(free));
            }
        }
    }
}
