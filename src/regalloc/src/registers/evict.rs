use super::*;

#[derive(Clone, Copy, Debug)]
pub(super) struct Destinations<R> {
    pub(super) loop_head: Option<R>,
    pub(super) first: Option<R>,
}

impl<R: Register> Allocator<'_, R> {
    pub(super) fn put_anywhere(
        &mut self,
        value: VReg,
        protected: &[VReg],
        allowed: RegSet,
    ) -> Result<(), String> {
        let allowed = allowed.intersection(self.homes[value.index()]);
        // A value placed with no use yet made of it goes where it is read.
        if let Some(reg) = self.preferred[value.index()]
            && allowed.contains(reg)
            && self.register_occupant(reg).is_none()
        {
            return self.put_in_register(value, reg, protected);
        }
        if let Some(reg) = self.free_register_for(value, allowed) {
            return self.put_in_register(value, reg, protected);
        }
        if let Some(reg) = self.furthest(protected, allowed)
            && self
                .register_occupant(reg)
                .is_some_and(|occupant| self.ahead(occupant) > self.ahead(value))
        {
            return self.put_in_register(value, reg, protected);
        }
        let spilled = self.spill(value)?;
        self.placement.set(value, spilled);
        Ok(())
    }

    /// A value that goes around a loop does not move if it is created in the
    /// register where the loop's start keeps what it becomes.
    pub(super) fn destination_registers(&self, value: VReg) -> Destinations<R> {
        let mut first = None;
        // Only an allocated successor has a register we can actually match.
        for &PassedAs { target, param } in &self.passed_to[value.index()] {
            let entry = self.liveness.blocks[target.index()].entry;
            let Some(Location::Register(reg)) =
                self.state(entry).and_then(|state| state.location(param))
            else {
                continue;
            };
            first.get_or_insert(reg);
            if self.loop_heads[target.index()] {
                return Destinations {
                    loop_head: Some(reg),
                    first,
                };
            }
        }
        Destinations {
            loop_head: None,
            first,
        }
    }

    /// The register a loop's start keeps comes first, because that path is
    /// taken on every iteration.
    pub(super) fn preferred_register(&self, value: VReg) -> Option<R> {
        let destinations = self.destination_registers(value);
        destinations
            .loop_head
            .or_else(|| self.preferred[value.index()])
            .or(destinations.first)
    }

    pub(super) fn ahead(&self, value: VReg) -> u32 {
        self.distances.next(self.now.point, value)
    }

    pub(super) fn furthest(&self, protected: &[VReg], allowed: RegSet) -> Option<R> {
        self.code
            .registers
            .iter()
            .copied()
            .filter(|&candidate| {
                allowed.contains(candidate)
                    && self
                        .register_occupant(candidate)
                        .is_none_or(|occupant| !protected.contains(&occupant))
            })
            .max_by_key(|&candidate| {
                self.register_occupant(candidate)
                    .map_or(u32::MAX, |occupant| self.ahead(occupant))
            })
    }

    pub(super) fn put_in_some_register(
        &mut self,
        value: VReg,
        protected: &[VReg],
        allowed: RegSet,
    ) -> Result<R, String> {
        if let Some(Location::Register(reg)) = self.placement.get(value)
            && allowed.contains(reg)
        {
            return Ok(reg);
        }
        let reg = self
            .free_register_for(value, allowed)
            .or_else(|| self.furthest(protected, allowed));
        let reg = reg.ok_or_else(|| "instruction needs more registers than exist".to_owned())?;
        self.put_in_register(value, reg, protected)?;
        Ok(reg)
    }

    pub(super) fn put_in_register(
        &mut self,
        value: VReg,
        reg: R,
        protected: &[VReg],
    ) -> Result<(), String> {
        if let Some(occupant) = self.register_occupant(reg)
            && occupant != value
        {
            if protected.contains(&occupant) {
                return Err(format!(
                    "fixed register {reg:?} holds two simultaneous operands"
                ));
            }
            // `value` is taking `reg`, so the displaced value must not go
            // there.
            let busy = self.busy;
            self.busy.insert(reg);
            self.displace(occupant)?;
            self.busy = busy;
        }
        self.placement.set(value, Location::Register(reg));
        Ok(())
    }

    pub(super) fn spill(&mut self, value: VReg) -> Result<Location<R>, String> {
        let slot = if let Some(slot) = self.value_spills[value.index()] {
            slot
        } else {
            let frame = &mut self.frames[self.owner.index()];
            let slot = SpillSlot(
                u32::try_from(frame.slots())
                    .map_err(|_| "allocation has over 4G spill slots".to_owned())?,
            );
            frame.values.push(value);
            self.value_spills[value.index()] = Some(slot);
            slot
        };
        Ok(Location::Spill(slot))
    }

    pub(super) fn evacuate(&mut self, reg: R, except: Option<VReg>) -> Result<(), String> {
        if let Some(value) = self.register_occupant(reg)
            && Some(value) != except
        {
            self.displace(value)?;
        }
        Ok(())
    }

    /// It avoids registers overwritten while `value` is live, since it would be
    /// moved out again. Each move there and back costs as much as one move to
    /// memory.
    pub(super) fn displace(&mut self, value: VReg) -> Result<(), String> {
        let undisturbed = (self.homes[value.index()])
            .without(self.busy)
            .without(self.hazards[value.index()]);
        let moved = match self.free_register(undisturbed) {
            Some(free) => Location::Register(free),
            None => self.spill(value)?,
        };
        self.placement.set(value, moved);
        Ok(())
    }

    pub(super) fn evict_scratch(
        &mut self,
        scratch: RegSet,
        protected: &[VReg],
    ) -> Result<(), String> {
        if !scratch.intersects(self.placement.occupied) {
            return Ok(());
        }
        for &reg in &self.code.registers {
            if scratch.contains(reg)
                && let Some(value) = self.register_occupant(reg)
            {
                if protected.contains(&value) {
                    return Err(format!(
                        "scratch register {reg:?} conflicts with an operand"
                    ));
                }
                self.displace(value)?;
            }
        }
        Ok(())
    }

    pub(super) fn register_occupant(&self, reg: R) -> Option<VReg> {
        self.placement.occupant(reg)
    }

    pub(super) fn free_register(&self, allowed: RegSet) -> Option<R> {
        let free = allowed.without(self.placement.occupied);
        self.code
            .registers
            .iter()
            .copied()
            .find(|&reg| free.contains(reg))
    }

    pub(super) fn free_register_for(&self, value: VReg, allowed: RegSet) -> Option<R> {
        let home = allowed.intersection(self.homes[value.index()]);
        self.free_register(home.without(self.hazards[value.index()]))
            .or_else(|| self.free_register(home))
            .or_else(|| self.free_register(allowed))
    }
}
