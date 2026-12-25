use super::*;

impl<R: Register> Allocator<'_, R> {
    #[expect(
        clippy::too_many_lines,
        reason = "all selected operand and resource constraints are checked at their points"
    )]
    pub(super) fn verify_states(&self) -> Result<(), String> {
        for at in 0..self.liveness.points() {
            let state = self
                .states
                .at(self.liveness, at)
                .ok_or_else(|| format!("allocation has no state at p{at}"))?;
            let mut assigned = RegSet::EMPTY;
            for &location in state.locations {
                if let Location::Register(reg) = location {
                    if assigned.contains(reg) {
                        return Err(format!("allocation assigns {reg:?} twice at p{at}"));
                    }
                    assigned.insert(reg);
                }
            }
        }
        for layout in &self.liveness.blocks {
            let block = self.code.blocks[layout.block];
            for (&param, &spec) in self.code.block_params[block.params.range()]
                .iter()
                .zip(&self.code.block_param_specs[block.params.range()])
            {
                if let Location::Register(reg) = self.location(layout.entry, param)?
                    && !spec.allowed.contains(reg)
                {
                    return Err("block parameter is in a disallowed register".to_owned());
                }
                match spec.constraint {
                    Constraint::Fixed(reg) => verify_constraint(
                        self.location(layout.entry, param)?,
                        Constraint::Fixed(reg),
                        None,
                    )?,
                    Constraint::Any => {}
                    Constraint::Tied | Constraint::Commutes => {
                        return Err("block parameter has a tied constraint".to_owned());
                    }
                }
            }
            for points in &layout.instructions {
                let inst = self.code.instructions[points.instruction];
                let def_offset = usize::from(inst.result.is_some());
                let allocated = &self.placed.operands[inst.operands.range()];
                let mut tied = None;
                let mut commuted = None;
                for (at, &location) in allocated.iter().enumerate() {
                    let spec = self
                        .code
                        .spec(&inst, def_offset + at)
                        .expect("verified operand");
                    let constraint = spec.constraint;
                    verify_allowed(location, spec.allowed)?;
                    verify_constraint(location, constraint, tied)?;
                    if constraint == Constraint::Tied {
                        tied = Some(location);
                    }
                    if constraint == Constraint::Commutes {
                        commuted = Some(location);
                    }
                }
                let occupied =
                    occupied_registers(self.state(points.early).expect("point state").locations);
                let operand_registers =
                    allocated
                        .iter()
                        .fold(RegSet::EMPTY, |registers, &location| match location {
                            Location::Register(reg) => registers.union(RegSet::just(reg)),
                            Location::Spill(_) => registers,
                        });
                if inst.scratch.intersects(operand_registers.union(occupied)) {
                    for &reg in &self.code.registers {
                        if inst.scratch.contains(reg) && operand_registers.contains(reg) {
                            return Err(format!(
                                "scratch register {reg:?} is an instruction operand"
                            ));
                        }
                        if inst.scratch.contains(reg) && occupied.contains(reg) {
                            return Err(format!(
                                "scratch register {reg:?} is occupied at p{}",
                                points.early.index()
                            ));
                        }
                    }
                }
                if let Some(result) = inst.result {
                    let location = self.location(points.late, result)?;
                    let spec = self.code.spec(&inst, 0).expect("verified result");
                    verify_allowed(location, spec.allowed)?;
                    verify_constraint(location, spec.constraint, None)?;
                    if let Some(tied) = tied {
                        if location != tied && Some(location) != commuted {
                            return Err("tied input and result have different locations".to_owned());
                        }
                    } else {
                        let constraint = self
                            .code
                            .spec(&inst, 0)
                            .expect("selected result")
                            .constraint;
                        verify_constraint(location, constraint, None)?;
                    }
                }
                let clobbers = self.called.clobbers(points.instruction);
                for (value, location) in self.state(points.late).expect("point state").values() {
                    if Some(value) != inst.result
                        && matches!(location, Location::Register(reg) if clobbers.contains(reg))
                    {
                        return Err(format!(
                            "value v{} survives a clobber in a register",
                            value.index()
                        ));
                    }
                }
            }
            match block.terminator {
                Terminator::Branch {
                    condition, allowed, ..
                } => {
                    verify_allowed(self.location(layout.terminator, condition)?, allowed)?;
                }
                Terminator::Return {
                    values, registers, ..
                } => {
                    let values = &self.code.operands[values.range()];
                    if values.len() > registers.len() {
                        return Err("a return has more values than registers".to_owned());
                    }
                    for (&value, &reg) in values.iter().zip(registers) {
                        verify_constraint(
                            self.location(layout.terminator, value)?,
                            Constraint::Fixed(reg),
                            None,
                        )?;
                    }
                }
                Terminator::Jump { .. } | Terminator::Halt => {}
            }
        }
        Ok(())
    }
}

pub(super) fn occupied_registers<R: Register>(locations: &[Location<R>]) -> RegSet {
    locations
        .iter()
        .fold(RegSet::EMPTY, |registers, &location| match location {
            Location::Register(reg) => registers.union(RegSet::just(reg)),
            Location::Spill(_) => registers,
        })
}

pub(super) fn verify_allowed<R: Register>(
    location: Location<R>,
    allowed: RegSet,
) -> Result<(), String> {
    if matches!(location, Location::Register(reg) if allowed.contains(reg)) {
        Ok(())
    } else {
        Err(format!(
            "allocation location {location:?} is outside {allowed:?}"
        ))
    }
}

pub(super) fn verify_constraint<R: Register>(
    location: Location<R>,
    constraint: Constraint<R>,
    tied: Option<Location<R>>,
) -> Result<(), String> {
    let valid = match constraint {
        Constraint::Any | Constraint::Commutes => matches!(location, Location::Register(_)),
        Constraint::Fixed(reg) => location == Location::Register(reg),
        Constraint::Tied => {
            matches!(location, Location::Register(_)) && tied.is_none_or(|tied| tied == location)
        }
    };
    if valid {
        Ok(())
    } else {
        Err(format!(
            "allocation location {location:?} violates {constraint:?}"
        ))
    }
}
