//! Chooses a register for a value, and which value to spill when none is
//! free.

use super::super::VReg;
use super::super::preferences::PassedAs;
use super::super::states::Spot;
use super::Walk;
use crate::{RegSet, Register};

/// The registers of the block parameters that a value is passed to.
#[derive(Clone, Copy, Debug)]
pub(super) struct Destinations<R> {
    /// The register of the first parameter that belongs to a loop head.
    pub(super) loop_head: Option<R>,
    /// The register of the first parameter that has one.
    pub(super) first: Option<R>,
}

/// Registers to avoid while placing a value.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Avoid {
    /// Values in these registers must not be moved.
    pub(super) kept: RegSet,
    /// Values that are moved out of the way must not go to these registers.
    pub(super) busy: RegSet,
}

impl<R: Register> Walk<'_, R> {
    /// Gives a value its first place. If every allowed register is taken, the
    /// value replaces the one that is read furthest away, or goes to memory
    /// if its own next read is further.
    pub(super) fn put_anywhere(
        &mut self,
        value: VReg,
        allowed: RegSet,
        avoid: Avoid,
    ) -> Result<(), String> {
        let allowed = allowed.intersection(self.home(value));
        // The register that its uses need comes first.
        let reg = (self.wishes.preferences.registers[value.index()])
            .filter(|&reg| allowed.contains(reg) && self.placement.occupant(reg).is_none())
            .or_else(|| self.free_register_for(value, allowed))
            .or_else(|| {
                self.furthest(allowed.without(avoid.kept)).filter(|&reg| {
                    (self.placement.occupant(reg))
                        .is_some_and(|occupant| self.ahead(occupant) > self.ahead(value))
                })
            });
        if let Some(reg) = reg {
            return self.put_in_register(value, reg, avoid);
        }
        self.spill(value);
        Ok(())
    }

    /// Makes sure that `value` is in one of the `allowed` registers, and
    /// returns which.
    pub(super) fn put_in_some_register(
        &mut self,
        value: VReg,
        allowed: RegSet,
        avoid: Avoid,
    ) -> Result<R, String> {
        if let Some(reg) = self.placement.register(value)
            && allowed.contains(reg)
        {
            return Ok(reg);
        }
        let reg = self
            .free_register_for(value, allowed)
            .or_else(|| self.furthest(allowed.without(avoid.kept)))
            .ok_or("instruction needs more registers than exist")?;
        self.put_in_register(value, reg, avoid)?;
        Ok(reg)
    }

    pub(super) fn put_in_register(
        &mut self,
        value: VReg,
        reg: R,
        avoid: Avoid,
    ) -> Result<(), String> {
        if let Some(occupant) = self.placement.occupant(reg)
            && occupant != value
        {
            if avoid.kept.contains(reg) {
                return Err(format!(
                    "fixed register {reg:?} holds two simultaneous operands"
                ));
            }
            self.displace(occupant, avoid, RegSet::just(reg));
        }
        self.placement.set(value, Spot::Register(reg));
        Ok(())
    }

    /// Moves `value` out of the `taken` registers. It goes to a register that
    /// nothing overwrites while the value is live. If there is none it goes
    /// to memory, because it would have to leave any other register again.
    fn displace(&mut self, value: VReg, avoid: Avoid, taken: RegSet) {
        let unwanted = (avoid.kept.union(avoid.busy)).union(taken);
        let undisturbed = (self.home(value).without(unwanted)).without(self.hazards[value.index()]);
        match self.free_register(undisturbed) {
            Some(free) => self.placement.set(value, Spot::Register(free)),
            None => self.spill(value),
        }
    }

    /// Moves every value out of `registers`.
    pub(super) fn evacuate(&mut self, registers: RegSet, avoid: Avoid) -> Result<(), String> {
        if registers.intersects(avoid.kept) {
            return Err("scratch register conflicts with an operand".to_owned());
        }
        if !registers.intersects(self.placement.occupied()) {
            return Ok(());
        }
        for &reg in &self.input.code.registers {
            if registers.contains(reg)
                && let Some(value) = self.placement.occupant(reg)
            {
                self.displace(value, avoid, registers);
            }
        }
        Ok(())
    }

    pub(super) fn spill(&mut self, value: VReg) {
        if !self.has_spilled[value.index()] {
            self.has_spilled[value.index()] = true;
            self.scanned.spilled[self.function.index()].push(value);
        }
        self.placement.set(value, Spot::Memory);
    }

    /// The registers that suit `value`.
    pub(super) fn home(&self, value: VReg) -> RegSet {
        self.wishes.banks.homes[value.index()]
    }

    /// The distance to the next read of `value`.
    pub(super) fn ahead(&self, value: VReg) -> u32 {
        self.distances.next(self.now, value)
    }

    /// Returns a free register in `allowed`, or else the one whose value is
    /// read furthest away.
    fn furthest(&self, allowed: RegSet) -> Option<R> {
        let registers = self.input.code.registers.iter().copied();
        (registers.filter(|&reg| allowed.contains(reg))).max_by_key(|&reg| {
            (self.placement.occupant(reg)).map_or(u32::MAX, |occupant| self.ahead(occupant))
        })
    }

    pub(super) fn free_register(&self, allowed: RegSet) -> Option<R> {
        let free = allowed.without(self.placement.occupied());
        if free.is_empty() {
            return None;
        }
        let mut registers = self.input.code.registers.iter().copied();
        registers.find(|&reg| free.contains(reg))
    }

    /// Returns a free register for `value`, preferably one that suits it.
    /// Among those, one that nothing overwrites while the value is live comes
    /// first.
    pub(super) fn free_register_for(&self, value: VReg, allowed: RegSet) -> Option<R> {
        let free = allowed
            .intersection(self.wishes.file)
            .without(self.placement.occupied());
        let home = free.intersection(self.home(value));
        let safe = home.without(self.hazards[value.index()]);
        let best = if !safe.is_empty() {
            safe
        } else if !home.is_empty() {
            home
        } else {
            free
        };
        self.free_register(best)
    }

    /// The register that `value` should be defined in, to save a move later.
    /// If the value is passed to a loop head, this is the parameter's
    /// register there, because that edge is taken on every iteration.
    pub(super) fn preferred_register(&self, value: VReg) -> Option<R> {
        let destinations = self.destinations(value);
        destinations
            .loop_head
            .or_else(|| self.wishes.preferences.registers[value.index()])
            .or(destinations.first)
    }

    /// Finds the registers of the block parameters that `value` is passed to.
    /// Only blocks that are already allocated have them. Defining a value in
    /// its parameter's register saves the move on the edge.
    pub(super) fn destinations(&self, value: VReg) -> Destinations<R> {
        let mut found = Destinations {
            loop_head: None,
            first: None,
        };
        for PassedAs { target, param } in self.wishes.preferences.destinations(value) {
            let entry = self.input.liveness.blocks[target.index()].entry;
            let state = self.scanned.states.at(self.input.liveness, entry);
            let Some(Spot::Register(reg)) = state.and_then(|state| state.spot(param)) else {
                continue;
            };
            found.first.get_or_insert(reg);
            if self.input.flow.loops.is_head(target) {
                found.loop_head = Some(reg);
                break;
            }
        }
        found
    }
}
