//! Where values are kept as a loop starts.
//!
//! What the walk does to the values at a loop's head is undone or repeated
//! on every round, so a move made once, on the way in, pays for many. Before
//! the head is allocated its values are moved three ways: those the loop
//! never reads go to memory where registers run short, those in registers
//! the loop overwrites go to others, and those in memory that it reads soon
//! are loaded.

use std::cmp::Reverse;

use super::super::distance::LOOP_EXIT_COST;
use super::super::flow::Predecessor;
use super::super::liveness::LiveSet;
use super::super::states::Spot;
use super::super::{BlockPoints, Constraint, InstId, Rounds, VReg};
use super::Walk;
use super::entry::SOON;
use crate::{RegSet, Register};

/// The blocks from a head to the last that goes to it and is not allocated
/// yet, in the order they are laid out. They stand for the loop, and are not
/// quite it: a block after the loop that is laid out within counts as in it.
#[derive(Clone, Copy)]
struct Span<'a> {
    head: &'a BlockPoints,
    blocks: &'a [BlockPoints],
}

impl<'a> Span<'a> {
    fn instructions(self) -> impl Iterator<Item = InstId> + 'a {
        (self.blocks.iter().flat_map(|block| &block.instructions)).map(|points| points.instruction)
    }
}

/// The most values live at once that take room in `bank`.
#[derive(Clone, Copy, Debug)]
struct BankPressure {
    bank: RegSet,
    most: usize,
}

/// A value the loop reads in other registers than the one it is in, so that
/// it may cross over on every round.
struct Crossing {
    value: VReg,
    /// The registers that every read of it takes, or where those have none
    /// in common, that every read by an instruction of the loop does.
    uses: RegSet,
}

impl<'a, R: Register> Walk<'a, R> {
    /// Moves the values that are live as `head` starts, where it starts a
    /// loop.
    pub(super) fn prepare_loop(&mut self, head: &'a BlockPoints) {
        let Some(spanned) = self.span_from(head) else {
            return;
        };
        self.spill_across_loop(spanned);
        // A join is entered as often as what follows it, so a value moved
        // there saves nothing and is often wanted back where it was.
        if !self.input.flow.loops.is_head(head.block) {
            return;
        }
        let overwritten = self.overwritten_in(spanned);
        self.settle_for_loop(spanned, overwritten);
        // Loading for a loop that runs about once saves nothing, and the
        // registers taken move what follows the loop.
        if self.input.code.rounds.get(head.block.index()) == Some(&Rounds::Many) {
            self.load_for_loop(spanned, overwritten);
        }
    }

    /// A predecessor that is not yet allocated goes back to the head, or is
    /// an arm laid out after a join that is allocated first.
    fn span_from(&self, head: &'a BlockPoints) -> Option<Span<'a>> {
        let last = (self.input.flow.incoming[head.block.index()].iter())
            .filter(|edge| !self.is_allocated(edge.from))
            .map(|&Predecessor { from, .. }| from.index())
            .max()?;
        // A block's place in the layout is its number.
        let blocks = self.input.liveness.blocks.get(head.block.index()..=last)?;
        (!blocks.is_empty()).then_some(Span { head, blocks })
    }

    /// Spills at the head of a loop as Braun and Hack do. Registers are
    /// counted bank by bank: counting the whole file would leave the loop to
    /// spill on every iteration and the back edge to reload.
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

    /// Whether each path to a read of `value` leaves a loop, either the one
    /// that starts here or one within it.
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

    /// How many of the registers to assign are in `bank`.
    pub(super) fn room_in(&self, bank: RegSet) -> usize {
        bank.intersection(self.wishes.file).len()
    }

    fn most_live(&self, spanned: Span<'a>) -> usize {
        (spanned.blocks.iter())
            .map(|block| self.wishes.pressure[block.block.index()])
            .max()
            .unwrap_or(0)
    }

    fn pressures(&self, candidates: &[VReg], spanned: Span<'a>) -> Vec<BankPressure> {
        let Some(bank) = self.one_bank(candidates, spanned) else {
            return self.loop_pressures(spanned);
        };
        // Everything live is counted as taking room in the bank, and a value
        // in memory from another provides its own, unless the loop reads it
        // and so needs a register for it there.
        let elsewhere = (self.live_at_head(spanned).iter())
            .filter(|&value| self.placement.is_in_memory(value))
            .filter(|&value| !self.takes_room_in(value, bank) && self.is_unread_in_loop(value))
            .count();
        vec![BankPressure {
            bank,
            most: self.most_live(spanned).saturating_sub(elsewhere),
        }]
    }

    /// The bank of all `candidates`, if no live value has a narrower one.
    /// Counting everything live as taking room in it is close enough, and
    /// much cheaper than counting bank by bank.
    fn one_bank(&self, candidates: &[VReg], spanned: Span<'a>) -> Option<RegSet> {
        let bank = self.home(*candidates.first()?);
        let shared = candidates.iter().all(|&value| self.home(value) == bank);
        let narrowest =
            (self.live_at_head(spanned).iter()).all(|value| self.home(value).len() >= bank.len());
        (shared && narrowest).then_some(bank)
    }

    /// The banks are ordered narrowest first, so that values spilled to make
    /// room in one bank leave the count of every bank they take room in.
    fn loop_pressures(&self, spanned: Span<'a>) -> Vec<BankPressure> {
        let liveness = self.input.liveness;
        // No bank is short where all that is live fits the narrowest.
        let narrowest = self.wishes.narrowest;
        let mut crowded: Vec<_> = (spanned.blocks.iter())
            .filter(|block| self.wishes.pressure[block.block.index()] > narrowest)
            .flat_map(|block| block.entry.index()..=block.terminator.index())
            .map(|at| liveness.live_at(at))
            .filter(|live| live.len() > narrowest)
            .collect();
        // Points that nothing changes between share their live values.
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

    /// How many values too many are in registers of the bank.
    fn over_in_bank(&self, spanned: Span<'a>, BankPressure { bank, most }: BankPressure) -> usize {
        let spilled = (self.live_at_head(spanned).iter())
            .filter(|&value| self.placement.is_in_memory(value))
            .filter(|&value| self.takes_room_in(value, bank) && self.is_unread_in_loop(value))
            .count();
        most.saturating_sub(self.room_in(bank) + spilled)
    }

    /// A value in memory is reloaded into a register of `bank` only when it
    /// can go nowhere else.
    fn takes_room_in(&self, value: VReg, bank: RegSet) -> bool {
        match self.placement.register(value) {
            Some(reg) => bank.contains(reg),
            None if self.placement.is_in_memory(value) => self.home(value).is_subset(bank),
            None => self.home(value).intersects(bank),
        }
    }

    /// Moves values out of the way of the loop, once, instead of out of the
    /// way and back on every iteration. With no register to move to, a value
    /// the loop never reads goes to memory.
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
            if !overwritten.contains(current) || wanted.contains(current) {
                continue;
            }
            if let Some(free) = self.free_register(self.home(value).without(overwritten)) {
                self.placement.set(value, Spot::Register(free));
            } else if self.is_unread_in_loop(value) {
                self.spill(value);
            }
        }
    }

    /// The registers the loop's instructions overwrite, but for those of the
    /// results they choose.
    fn overwritten_in(&self, spanned: Span<'a>) -> RegSet {
        let code = self.input.code;
        let mut overwritten = RegSet::EMPTY;
        for id in spanned.instructions() {
            let inst = &code.instructions[id];
            overwritten |= self.called.clobbers()[id].union(inst.scratch);
            if let Some(Constraint::Fixed(reg)) = code.result_spec(inst).map(|spec| spec.constraint)
            {
                overwritten.insert(reg);
            }
        }
        overwritten
    }

    /// Those of `overwritten` that the loop reads what is in them from.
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

    /// The values that may cross over in the loop, in order. A parameter
    /// crosses over on the edges instead.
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
        // Where reads disagree, those in the loop may not. An inner loop
        // settles its own, so each instruction is looked at once.
        let inner = &spanned.blocks[1..];
        let is_innermost = !(inner.iter()).any(|block| self.input.flow.loops.is_head(block.block));
        if is_innermost && crossing.iter().any(|crossing| crossing.uses.is_empty()) {
            self.narrow_to_loop(&mut crossing, spanned);
        }
        crossing
    }

    /// Finds what the reads in the loop agree on, for the values whose reads
    /// everywhere do not agree.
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

    /// Loads on the way in what the loop reads soon, rather than on every
    /// round.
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
