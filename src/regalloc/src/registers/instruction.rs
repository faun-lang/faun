use super::*;

pub(super) struct OperandScratch<R> {
    pub(super) assigned: Vec<Option<Location<R>>>,
    pub(super) protected: Vec<VReg>,
}

impl<R: Register> Allocator<'_, R> {
    #[expect(
        clippy::too_many_lines,
        reason = "early uses, clobbers, and late definitions are allocated as one instruction"
    )]
    pub(super) fn allocate_instruction(
        &mut self,
        block: BlockId,
        points: &InstPoints,
        scratch: &mut OperandScratch<R>,
    ) -> Result<(), String> {
        let inst = self.code.instructions[points.instruction];
        let clobbers = self.called.clobbers(points.instruction);
        // A value that waits in a register the instruction clobbers would
        // only wait there to be moved again.
        self.busy = inst.scratch.union(clobbers);
        self.now = Position {
            block,
            point: points.early,
        };
        let operands = &self.code.operands[inst.operands.range()];
        for (at, &value) in inst.operands.range().zip(operands) {
            self.placed.sources[at] = self
                .placement
                .get(value)
                .ok_or_else(|| format!("operand v{} has no incoming location", value.index()))?;
        }
        let def_offset = usize::from(inst.result.is_some());
        let OperandScratch {
            assigned,
            protected,
        } = scratch;
        protected.clear();
        assigned.clear();
        assigned.resize(operands.len(), None);
        let mut tied = None;
        let mut read = RegSet::EMPTY;
        let commuted = self.commutes(&inst, operands, points.late);

        for (at, &value) in operands.iter().enumerate() {
            let spec = self
                .code
                .spec(&inst, def_offset + at)
                .expect("verified operand");
            if let Constraint::Fixed(reg) = spec.constraint {
                if assigned.iter().zip(operands).any(|(&location, &other)| {
                    location == Some(Location::Register(reg)) && other != value
                }) {
                    return Err("fixed register holds two simultaneous operands".to_owned());
                }
                self.put_in_register(value, reg, protected)?;
                assigned[at] = Some(Location::Register(reg));
                read.insert(reg);
                self.busy.insert(reg);
                protected.push(value);
            }
        }
        for (at, &value) in operands.iter().enumerate() {
            let spec = self
                .code
                .spec(&inst, def_offset + at)
                .expect("verified operand");
            if matches!(spec.constraint, Constraint::Fixed(_)) {
                continue;
            }
            let constraint = match spec.constraint {
                Constraint::Commutes if commuted => Constraint::Tied,
                Constraint::Tied if commuted => Constraint::Any,
                Constraint::Commutes => Constraint::Any,
                constraint => constraint,
            };
            let mut allowed = spec.allowed;
            let mut fixed = None;
            match constraint {
                Constraint::Tied => {
                    let def = self.code.spec(&inst, 0).expect("verified tied result");
                    allowed &= def.allowed;
                    if let Constraint::Fixed(reg) = def.constraint {
                        fixed = Some(reg);
                    }
                }
                Constraint::Any => {}
                Constraint::Fixed(_) | Constraint::Commutes => unreachable!(),
            }
            let reserved = read.union(inst.scratch);
            self.busy |= reserved;
            let free = allowed.without(reserved);
            // Repeated operands may need several physical copies, even in
            // different banks.
            let reused = assigned
                .iter()
                .zip(operands)
                .find_map(|(&location, &other)| {
                    if other == value
                        && let Some(Location::Register(reg)) = location
                        && allowed.contains(reg)
                        && fixed.is_none_or(|fixed| fixed == reg)
                    {
                        Some(reg)
                    } else {
                        None
                    }
                });
            let reg = if let Some(reg) = reused {
                reg
            } else if let Some(reg) = fixed {
                if reserved.contains(reg) {
                    return Err("tied result conflicts with an assigned operand".to_owned());
                }
                self.put_in_register(value, reg, protected)?;
                reg
            } else if constraint == Constraint::Tied
                && let Some(reg) = self.copy_for_result(value, inst.result, points.late, free)
            {
                reg
            } else {
                self.put_in_some_register(value, protected, free)?
            };
            if constraint == Constraint::Tied {
                if tied.is_some_and(|before| before != reg) {
                    return Err("tied operands require different registers".to_owned());
                }
                tied = Some(reg);
            }
            assigned[at] = Some(Location::Register(reg));
            read.insert(reg);
            self.busy.insert(reg);
            protected.push(value);
        }
        for (at, &location) in inst.operands.range().zip(assigned.iter()) {
            self.placed.operands[at] =
                location.ok_or_else(|| "use has no allocated location".to_owned())?;
        }
        self.plan_operand_moves(inst.operands)?;
        self.evict_scratch(inst.scratch, protected)?;
        self.record(points.early);
        self.distances.consumed(operands);

        self.now = Position {
            block,
            point: points.late,
        };
        self.expire(operands);
        let result = inst.result;
        let result_register = match self.code.spec(&inst, 0).map(|spec| spec.constraint) {
            Some(Constraint::Fixed(reg)) if result.is_some() => Some(reg),
            _ => tied,
        };
        let disturbed = clobbers.union(inst.scratch);
        self.busy = read.union(disturbed);
        if let Some(reg) = result_register {
            self.busy.insert(reg);
        }
        if disturbed.intersects(self.placement.occupied) {
            for &reg in &self.code.registers {
                if disturbed.contains(reg) {
                    self.evacuate(reg, result)?;
                }
            }
        }
        if let Some(value) = result {
            let spec = self
                .code
                .spec(&inst, 0)
                .ok_or_else(|| "selected result has no allocation constraint".to_owned())?;
            if let Some(reg) = tied {
                self.put_in_register(value, reg, &[])?;
            } else {
                match spec.constraint {
                    Constraint::Fixed(reg) => self.put_in_register(value, reg, &[])?,
                    Constraint::Any => {
                        // A preferred register is worth taking if it is
                        // free, but not worth evicting another value for.
                        if let Some(reg) = self.preferred_register(value)
                            && !inst.scratch.contains(reg)
                            && spec.allowed.contains(reg)
                            && self.register_occupant(reg).is_none()
                        {
                            self.put_in_register(value, reg, &[])?;
                        } else {
                            self.put_in_some_register(
                                value,
                                &[],
                                spec.allowed.without(inst.scratch),
                            )?;
                        }
                    }
                    Constraint::Tied => {
                        return Err("a result cannot be tied".to_owned());
                    }
                    Constraint::Commutes => {
                        return Err("a result cannot commute".to_owned());
                    }
                }
            }
        }
        self.placed.results[points.instruction.index()] =
            result.and_then(|value| self.placement.get(value));
        self.record(points.late);
        self.expire(result.as_slice());
        self.busy = RegSet::EMPTY;
        Ok(())
    }

    /// Whether `inst` ties its result to its second operand in place of its
    /// first: the first is read again after it and the second is not, so
    /// tying the first would copy it. Where the result's register is to be
    /// the first's, that copy is the other way round, and nothing is gained.
    /// Where neither is read again, it is tied to the second where that is
    /// in the register the result is to be in, such as where a loop keeps
    /// what it becomes.
    pub(super) fn commutes(&self, inst: &Inst, operands: &[VReg], late: Point) -> bool {
        let def_offset = usize::from(inst.result.is_some());
        let (&[left, right], Some(result)) = (operands, inst.result) else {
            return false;
        };
        let (Some(def), Some(tied), Some(other)) = (
            self.code.spec(inst, 0),
            self.code.spec(inst, def_offset),
            self.code.spec(inst, def_offset + 1),
        ) else {
            return false;
        };
        let live = self.liveness.live(late);
        let Some(Location::Register(current)) = self.placement.get(right) else {
            return false;
        };
        let Some(Location::Register(kept)) = self.placement.get(left) else {
            return false;
        };
        let preferred = self.preferred_register(result);
        def.constraint == Constraint::Any
            && tied.constraint == Constraint::Tied
            && other.constraint == Constraint::Commutes
            && left != right
            && !live.contains(right)
            && def.allowed.contains(current)
            && other.allowed.contains(current)
            && if live.contains(left) {
                preferred != Some(kept)
            } else {
                preferred == Some(current) && kept != current
            }
    }

    /// The instruction overwrites a copy, because moving `value` out of the
    /// way would move a value that goes around a loop out and back on every
    /// iteration.
    pub(super) fn copy_for_result(
        &self,
        value: VReg,
        result: Option<VReg>,
        late: Point,
        allowed: RegSet,
    ) -> Option<R> {
        let result = result?;
        let Some(Location::Register(current)) = self.placement.get(value) else {
            return None;
        };
        let preferred = self.preferred[result.index()];
        let Destinations {
            loop_head,
            first: first_destination,
        } = self.destination_registers(result);
        if preferred == Some(current)
            || first_destination == Some(current)
            || !self.liveness.live(late).contains(value)
        {
            return None;
        }
        let allowed = allowed.without(self.busy);
        loop_head
            .or(preferred)
            .or(first_destination)
            .filter(|&reg| allowed.contains(reg) && self.register_occupant(reg).is_none())
            .or_else(|| self.free_register_for(result, allowed))
    }

    pub(super) fn plan_operand_moves(&mut self, range: Range) -> Result<(), String> {
        let before = &self.placed.sources[range.range()];
        let assigned = &self.placed.operands[range.range()];
        if before == assigned {
            return Ok(());
        }
        let mut copies = Vec::new();
        let mut distinct = parallel_copy::Distinct::default();
        let frame = &mut self.frames[self.owner.index()];
        for (at, (&source, &destination)) in range.range().zip(before.iter().zip(assigned)) {
            if matches!(source, Location::Spill(_)) {
                frame.sources.push(at);
            }
            let copy = Move::between(place(source), place(destination));
            if distinct.new_copy(&copies, copy) {
                copies.push(copy);
            }
        }
        let plan = parallel_copy::plan(&copies, Some(self.code.temporary(&copies)))?;
        for movement in plan.moves() {
            let source = movement.source;
            for place in [source, movement.destination] {
                if let Place::Frame(slot) = place {
                    frame.accesses.push(slot);
                }
            }
        }
        Ok(())
    }
}
