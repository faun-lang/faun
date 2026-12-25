//! Which register a value takes, and which value makes room for it.

use super::super::VReg;
use super::super::preferences::PassedAs;
use super::super::states::Spot;
use super::Walk;
use crate::{RegSet, Register};

/// Where the blocks a value is passed to keep what it becomes.
#[derive(Clone, Copy, Debug)]
pub(super) struct Destinations<R> {
    /// The register of the first that heads a loop.
    pub(super) loop_head: Option<R>,
    /// The register of the first, or of one before that loop's head.
    pub(super) first: Option<R>,
}

impl<R: Register> Walk<'_, R> {
    /// Places a value that nothing has placed yet, in memory if its next read
    /// is further ahead than those of the values in the registers it may
    /// take. The values of `protected` stay where they are.
    pub(super) fn put_anywhere(
        &mut self,
        value: VReg,
        protected: &[VReg],
        allowed: RegSet,
    ) -> Result<(), String> {
        let allowed = allowed.intersection(self.home(value));
        // A value placed with no use yet made of it goes where it is read.
        let reg = (self.wishes.preferences.registers[value.index()])
            .filter(|&reg| allowed.contains(reg) && self.placement.occupant(reg).is_none())
            .or_else(|| self.free_register_for(value, allowed))
            .or_else(|| {
                self.furthest(protected, allowed).filter(|&reg| {
                    (self.placement.occupant(reg))
                        .is_some_and(|occupant| self.ahead(occupant) > self.ahead(value))
                })
            });
        if let Some(reg) = reg {
            return self.put_in_register(value, reg, protected);
        }
        self.spill(value);
        Ok(())
    }

    /// Returns the register, which is one of `allowed`.
    pub(super) fn put_in_some_register(
        &mut self,
        value: VReg,
        protected: &[VReg],
        allowed: RegSet,
    ) -> Result<R, String> {
        if let Some(reg) = self.placement.register(value)
            && allowed.contains(reg)
        {
            return Ok(reg);
        }
        let reg = self
            .free_register_for(value, allowed)
            .or_else(|| self.furthest(protected, allowed))
            .ok_or("instruction needs more registers than exist")?;
        self.put_in_register(value, reg, protected)?;
        Ok(reg)
    }

    pub(super) fn put_in_register(
        &mut self,
        value: VReg,
        reg: R,
        protected: &[VReg],
    ) -> Result<(), String> {
        if let Some(occupant) = self.placement.occupant(reg)
            && occupant != value
        {
            if protected.contains(&occupant) {
                return Err(format!(
                    "fixed register {reg:?} holds two simultaneous operands"
                ));
            }
            self.displace(occupant, self.busy.union(RegSet::just(reg)));
        }
        self.placement.set(value, Spot::Register(reg));
        Ok(())
    }

    /// Moves `value` out of its register to one not in `busy`, or to memory.
    /// It avoids registers overwritten while `value` is live, since it would
    /// be moved out again. Each move there and back costs as much as one move
    /// to memory.
    pub(super) fn displace(&mut self, value: VReg, busy: RegSet) {
        let undisturbed = (self.home(value).without(busy)).without(self.hazards[value.index()]);
        match self.free_register(undisturbed) {
            Some(free) => self.placement.set(value, Spot::Register(free)),
            None => self.spill(value),
        }
    }

    /// Moves what is in `registers` elsewhere, none of which may be one of
    /// `protected`.
    pub(super) fn evacuate(&mut self, registers: RegSet, protected: &[VReg]) -> Result<(), String> {
        if !registers.intersects(self.placement.occupied()) {
            return Ok(());
        }
        for &reg in &self.input.code.registers {
            if registers.contains(reg)
                && let Some(value) = self.placement.occupant(reg)
            {
                if protected.contains(&value) {
                    return Err(format!(
                        "scratch register {reg:?} conflicts with an operand"
                    ));
                }
                self.displace(value, self.busy);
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

    /// The registers `value` is to be kept in.
    pub(super) fn home(&self, value: VReg) -> RegSet {
        self.wishes.banks.homes[value.index()]
    }

    /// How far ahead `value` is read next.
    pub(super) fn ahead(&self, value: VReg) -> u32 {
        self.distances.next(self.now, value)
    }

    /// Of the registers `allowed` that hold none of `protected`, a free one or
    /// the one whose value is read furthest ahead.
    fn furthest(&self, protected: &[VReg], allowed: RegSet) -> Option<R> {
        let registers = self.input.code.registers.iter().copied();
        let open = registers.filter(|&reg| {
            let occupant = self.placement.occupant(reg);
            allowed.contains(reg) && occupant.is_none_or(|value| !protected.contains(&value))
        });
        open.max_by_key(|&reg| {
            (self.placement.occupant(reg)).map_or(u32::MAX, |occupant| self.ahead(occupant))
        })
    }

    pub(super) fn free_register(&self, allowed: RegSet) -> Option<R> {
        let free = allowed.without(self.placement.occupied());
        let mut registers = self.input.code.registers.iter().copied();
        registers.find(|&reg| free.contains(reg))
    }

    /// A free register for `value`: best one that nothing overwrites while it
    /// is live, then one of its bank.
    pub(super) fn free_register_for(&self, value: VReg, allowed: RegSet) -> Option<R> {
        let home = allowed.intersection(self.home(value));
        self.free_register(home.without(self.hazards[value.index()]))
            .or_else(|| self.free_register(home))
            .or_else(|| self.free_register(allowed))
    }

    /// The register worth creating `value` in. The one a loop's start keeps
    /// comes first, because that path is taken on every iteration.
    pub(super) fn preferred_register(&self, value: VReg) -> Option<R> {
        let destinations = self.destinations(value);
        destinations
            .loop_head
            .or_else(|| self.wishes.preferences.registers[value.index()])
            .or(destinations.first)
    }

    /// A value that goes around a loop does not move if it is created in the
    /// register where the loop's start keeps what it becomes. Only a block
    /// already allocated has a register to match.
    pub(super) fn destinations(&self, value: VReg) -> Destinations<R> {
        let mut found = Destinations {
            loop_head: None,
            first: None,
        };
        for &PassedAs { target, param } in &self.wishes.preferences.passed[value.index()] {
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
