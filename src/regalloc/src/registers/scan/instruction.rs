//! Allocates one instruction. Its operands go into registers that it allows,
//! values in registers that it overwrites are moved out, and its result gets
//! a register.

use super::super::states::Spot;
use super::super::{Code, Constraint, Inst, InstPoints, OperandSpec, Point, VReg};
use super::Walk;
use super::choose::{Avoid, Destinations};
use crate::{RegSet, Register};

/// The operand registers chosen so far for one instruction.
pub(super) struct Reading<R> {
    /// The register of each operand, if it is chosen.
    assigned: Vec<Option<R>>,
    registers: RegSet,
    /// The register of the operand that is tied to the result.
    tied: Option<R>,
}

/// Facts about the instruction that are needed while placing its operands.
#[derive(Clone, Copy)]
struct Ending {
    late: Point,
    /// The registers it overwrites, apart from its result's. A value that is
    /// moved out of the way shouldn't go to one of these.
    overwritten: RegSet,
    /// Whether the result is tied to the second operand instead of the first.
    commuted: bool,
}

impl<R: Register> Default for Reading<R> {
    fn default() -> Self {
        Self {
            assigned: Vec::new(),
            registers: RegSet::EMPTY,
            tied: None,
        }
    }
}

impl<R: Register> Reading<R> {
    /// Resets this for the next instruction, keeping the allocated memory.
    fn start(&mut self, operands: usize) {
        self.assigned.clear();
        self.assigned.resize(operands, None);
        self.registers = RegSet::EMPTY;
        self.tied = None;
    }

    fn assign(&mut self, at: usize, reg: R) {
        self.assigned[at] = Some(reg);
        self.registers.insert(reg);
    }

    const fn avoid(&self, ending: Ending) -> Avoid {
        Avoid {
            kept: self.registers,
            busy: ending.overwritten,
        }
    }

    /// Returns an `allowed` register that another operand already reads
    /// `value` from.
    fn holding(&self, operands: &[VReg], value: VReg, allowed: RegSet) -> Option<R> {
        (self.assigned.iter().zip(operands))
            .filter(|&(_, &other)| other == value)
            .find_map(|(&reg, _)| reg.filter(|&reg| allowed.contains(reg)))
    }
}

/// The requirements of an operand that isn't fixed to one register.
struct Request {
    allowed: RegSet,
    /// Whether the result overwrites it.
    is_tied: bool,
    /// The result that overwrites this operand, if it is tied and the result
    /// has no fixed register. `copy_for_result` decides whether to copy the
    /// value first.
    copied_for: Option<VReg>,
}

impl Request {
    /// Returns `None` for an operand with a fixed register.
    fn of<R: Register>(
        code: &Code<R>,
        inst: &Inst,
        spec: &OperandSpec<R>,
        commuted: bool,
    ) -> Option<Self> {
        let is_tied = match spec.constraint {
            Constraint::Fixed(_) => return None,
            Constraint::Any => false,
            Constraint::Tied => !commuted,
            Constraint::Commutes => commuted,
        };
        let mut request = Self {
            allowed: spec.allowed,
            is_tied,
            copied_for: None,
        };
        if is_tied {
            let result = code.result_spec(inst).expect("a tie has a result");
            request.allowed &= result.allowed;
            match result.constraint {
                Constraint::Fixed(reg) => request.allowed &= RegSet::just(reg),
                _ => request.copied_for = inst.result,
            }
        }
        Some(request)
    }
}

impl<R: Register> Walk<'_, R> {
    pub(super) fn allocate_instruction(
        &mut self,
        points: &InstPoints,
        reading: &mut Reading<R>,
    ) -> Result<(), String> {
        let code = self.input.code;
        let inst = &code.instructions[points.instruction];
        let operands = code.reads(inst);
        let overwritten = self.called.clobbers()[points.instruction].union(inst.scratch);

        self.now = points.early;
        for (at, &value) in inst.operands.range().zip(operands) {
            self.scanned.sources[at] = Some(self.spot(value)?);
        }
        let ending = Ending {
            commuted: self.commutes(inst, points.late),
            late: points.late,
            overwritten,
        };
        reading.start(operands.len());
        self.read_fixed(inst, ending, reading)?;
        self.read_others(inst, ending, reading)?;
        for (at, &reg) in inst.operands.range().zip(&reading.assigned) {
            self.scanned.operands[at] = reg.map(Spot::Register);
        }
        self.evacuate(inst.scratch, reading.avoid(ending))?;
        self.record_within(points.early);
        self.distances.consumed(operands);

        self.now = points.late;
        self.expire(operands);
        let decided = match code.result_spec(inst).map(|spec| spec.constraint) {
            Some(Constraint::Fixed(reg)) => Some(reg),
            _ => reading.tied,
        };
        let avoid = Avoid {
            kept: RegSet::EMPTY,
            busy: (reading.registers.union(overwritten)).union(decided.into_iter().collect()),
        };
        self.evacuate(overwritten, avoid)?;
        if let Some(value) = inst.result {
            let reg = self.write_result(inst, value, decided, avoid)?;
            self.scanned.results[points.instruction.index()] = Some(Spot::Register(reg));
        }
        self.record_within(points.late);
        self.expire(inst.result.as_slice());
        Ok(())
    }

    /// Places the operands that have a fixed register.
    fn read_fixed(
        &mut self,
        inst: &Inst,
        ending: Ending,
        reading: &mut Reading<R>,
    ) -> Result<(), String> {
        let code = self.input.code;
        let operands = code.reads(inst);
        for (at, (&value, spec)) in operands.iter().zip(code.read_specs(inst)).enumerate() {
            let Constraint::Fixed(reg) = spec.constraint else {
                continue;
            };
            let holds_other = reading.registers.contains(reg)
                && (reading.holding(operands, value, RegSet::just(reg))).is_none();
            if holds_other {
                return Err("fixed register holds two simultaneous operands".to_owned());
            }
            self.put_in_register(value, reg, reading.avoid(ending))?;
            reading.assign(at, reg);
        }
        Ok(())
    }

    /// Places the other operands.
    fn read_others(
        &mut self,
        inst: &Inst,
        ending: Ending,
        reading: &mut Reading<R>,
    ) -> Result<(), String> {
        let code = self.input.code;
        let operands = code.reads(inst);
        for (at, (&value, spec)) in operands.iter().zip(code.read_specs(inst)).enumerate() {
            let Some(request) = Request::of(code, inst, spec, ending.commuted) else {
                continue;
            };
            let Request {
                allowed,
                is_tied,
                copied_for,
            } = request;
            let free = allowed.without(reading.registers).without(inst.scratch);
            // If the instruction reads the value twice, both operands use one
            // register, unless they allow different ones.
            let reg = if let Some(reg) = reading.holding(operands, value, allowed) {
                reg
            } else if let Some(result) = copied_for
                && let Some(reg) = self.copy_for_result(value, result, ending, free)
            {
                reg
            } else {
                self.put_in_some_register(value, free, reading.avoid(ending))?
            };
            if is_tied
                && reading
                    .tied
                    .replace(reg)
                    .is_some_and(|before| before != reg)
            {
                return Err("tied operands require different registers".to_owned());
            }
            reading.assign(at, reg);
        }
        Ok(())
    }

    /// Puts the result in `decided`, or else picks a register for it.
    fn write_result(
        &mut self,
        inst: &Inst,
        value: VReg,
        decided: Option<R>,
        avoid: Avoid,
    ) -> Result<R, String> {
        let spec = self.input.code.result_spec(inst);
        let allowed = (spec.expect("a result has a constraint").allowed).without(inst.scratch);
        // Take the preferred register only if it is free. Moving another
        // value out of it would cost as much as it saves.
        let chosen = decided.or_else(|| {
            (self.preferred_register(value))
                .filter(|&reg| allowed.contains(reg) && self.placement.occupant(reg).is_none())
        });
        match chosen {
            Some(reg) => {
                self.put_in_register(value, reg, avoid)?;
                Ok(reg)
            }
            None => self.put_in_some_register(value, allowed, avoid),
        }
    }

    /// Whether to tie the result of a commutative instruction to its second
    /// operand instead of its first. In `v2 = v0 + v1`, this saves a copy of
    /// `v0` if `v0` is read again later and `v1` isn't.
    fn commutes(&self, inst: &Inst, late: Point) -> bool {
        let code = self.input.code;
        let (&[left, right], [tied, other], Some(def), Some(result)) = (
            code.reads(inst),
            code.read_specs(inst),
            code.result_spec(inst),
            inst.result,
        ) else {
            return false;
        };
        if def.constraint != Constraint::Any
            || tied.constraint != Constraint::Tied
            || other.constraint != Constraint::Commutes
            || left == right
        {
            return false;
        }
        let (Some(kept), Some(current)) = (
            self.placement.register(left),
            self.placement.register(right),
        ) else {
            return false;
        };
        let live = self.input.liveness.live(late);
        if live.contains(right) || !def.allowed.intersection(other.allowed).contains(current) {
            return false;
        }
        let preferred = self.preferred_register(result);
        if live.contains(left) {
            preferred != Some(kept)
        } else {
            preferred == Some(current) && kept != current
        }
    }

    /// Returns a free register to copy `value` to, so that the instruction
    /// overwrites the copy. Returns `None` if the value isn't read again, or
    /// is already where the result is needed.
    fn copy_for_result(
        &self,
        value: VReg,
        result: VReg,
        ending: Ending,
        allowed: RegSet,
    ) -> Option<R> {
        let current = self.placement.register(value)?;
        let preferred = self.wishes.preferences.registers[result.index()];
        let Destinations { loop_head, first } = self.destinations(result);
        if preferred == Some(current)
            || first == Some(current)
            || !self.input.liveness.live(ending.late).contains(value)
        {
            return None;
        }
        let allowed = allowed.without(ending.overwritten);
        (loop_head.or(preferred).or(first))
            .filter(|&reg| allowed.contains(reg) && self.placement.occupant(reg).is_none())
            .or_else(|| self.free_register_for(result, allowed))
    }
}
