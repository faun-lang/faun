//! Keeps floats in vector registers, where the plain selection would move them
//! to general registers and back.
//!
//! This applies to bitwise operations on a float's bits, to choices between
//! floats, to conversions of whole numbers, and to constants that only float
//! instructions read.

use barb::float::{Float, Format, Operation};
use barb::index::Range;
use faun_regalloc::registers::{InstId, Terminator};
use faun_regalloc::selection::{Bitwise, Draft, FloatBits, Immediate, Inst, append};

use super::invariants::is_float;
use super::{Extra, FloatTest, Opcode, Reg, VReg};

/// All the rewrites below start at an instruction that reads or writes floats.
pub(super) fn present(draft: &Draft<Extra, Reg>) -> bool {
    draft.instructions.iter().any(|inst| is_float(inst.opcode))
}

/// Does a bitwise operation on a float's bits in its vector register. `xorps`,
/// `andps` and `orps` give the same bits as the integer instructions.
///
/// For example, a negation becomes one `xorps` with the sign mask. Otherwise it
/// would take a move out, a constant, an exclusive or and a move back.
pub(super) fn select_bits(draft: &mut Draft<Extra, Reg>) {
    for FloatBits {
        inst,
        block,
        op,
        value,
        constant,
        mask,
        bits,
    } in draft.float_bits()
    {
        let constant = constant.unwrap_or_else(|| {
            let constant = VReg::at(draft.widths.len());
            draft.widths.push(bits);
            let written = draft.instructions.push(Inst {
                opcode: Opcode::Constant,
                result: Some(constant),
                operands: Range::EMPTY,
                immediate: Immediate::Integer(mask),
                at: faun_machine::ir::Line::default(),
            });
            let instructions = &mut draft.blocks[block].instructions;
            let at = instructions
                .iter()
                .position(|&id| id == inst)
                .expect("an operation is in its block");
            instructions.insert(at, written);
            constant
        });
        let operands = append(&mut draft.operands, &[value, constant]);
        let inst = &mut draft.instructions[inst];
        inst.opcode = Opcode::Target(Extra::FloatBits(op));
        inst.immediate = Immediate::Bits(bits);
        inst.operands = operands;
    }
}

/// Chooses between two floats in vector registers, if the condition is a
/// comparison of floats.
///
/// The comparison writes a mask of all ones or all zeros. If one of the choices
/// is zero, the mask clears the other one. If not, a blend picks one by the
/// mask.
///
/// Using the flags would mean moving both floats to general registers and the
/// chosen one back.
pub(super) fn choose(draft: &mut Draft<Extra, Reg>) {
    let mut choices = FloatChoices::of(draft);
    let mut chose = false;
    for block in draft.blocks.ids() {
        let mut instructions = std::mem::take(&mut draft.blocks[block].instructions);
        let mut at = 0;
        while let Some(&id) = instructions.get(at) {
            if let Some(mask) = choices.choose(draft, id) {
                instructions.insert(at, mask);
                chose = true;
                at += 1;
            }
            at += 1;
        }
        draft.blocks[block].instructions = instructions;
    }
    if chose {
        drop_unread_tests(draft);
    }
}

struct FloatChoices {
    definitions: Vec<Option<InstId>>,
    constants: Vec<Option<u64>>,
    /// Marks the values that float instructions read or write.
    floats: Vec<bool>,
}

/// A comparison of two floats, each of `bits` bits.
struct FloatComparison {
    test: FloatTest,
    compared: [VReg; 2],
    bits: u16,
}

impl FloatChoices {
    fn of(draft: &Draft<Extra, Reg>) -> Self {
        let mut definitions = vec![None; draft.widths.len()];
        let mut floats = vec![false; draft.widths.len()];
        for (id, inst) in draft.instructions.iter_enumerated() {
            if let Some(result) = inst.result {
                definitions[result.index()] = Some(id);
                floats[result.index()] |= inst.opcode == Opcode::Float;
            }
            if is_float(inst.opcode) {
                for value in &draft.operands[inst.operands.range()] {
                    floats[value.index()] = true;
                }
            }
        }
        Self {
            definitions,
            constants: constants(draft),
            floats,
        }
    }

    /// If `id` chooses between two floats by comparing floats, rewrites it to
    /// use a mask. Returns the new instruction that writes the mask, which has
    /// to go before `id`.
    fn choose(&mut self, draft: &mut Draft<Extra, Reg>, id: InstId) -> Option<InstId> {
        let inst = draft.instructions[id];
        let (Opcode::Select, &[condition, then, otherwise]) =
            (inst.opcode, &draft.operands[inst.operands.range()])
        else {
            return None;
        };
        let FloatComparison {
            test,
            compared,
            bits,
        } = self.comparison(draft, condition)?;
        let chosen = inst.result?;
        let constant = |value: VReg| self.constants[value.index()];
        let is_float = |value: VReg| self.floats[value.index()] || constant(value).is_some();
        if draft.widths[chosen.index()] != bits || !is_float(then) || !is_float(otherwise) {
            return None;
        }
        self.floats[chosen.index()] = true;
        let mask = VReg::at(draft.widths.len());
        draft.widths.push(bits);
        let clear = Extra::FloatBits(Bitwise::And);
        let (test, opcode, operands) = match (constant(then), constant(otherwise)) {
            (Some(0), _) => (test.inverse(), clear, &[otherwise, mask][..]),
            (_, Some(0)) => (test, clear, &[then, mask][..]),
            _ => (test, Extra::FloatBlend, &[mask, then, otherwise][..]),
        };
        draft.instructions[id] = Inst {
            opcode: Opcode::Target(opcode),
            operands: append(&mut draft.operands, operands),
            immediate: Immediate::Bits(bits),
            ..inst
        };
        let operands = append(&mut draft.operands, &compared);
        Some(draft.instructions.push(Inst {
            opcode: Opcode::Target(Extra::FloatMask(test)),
            result: Some(mask),
            operands,
            immediate: Immediate::Bits(bits),
            at: inst.at,
        }))
    }

    /// Returns the comparison of floats that gives `condition`. The condition
    /// may negate the comparison any number of times by comparing with zero.
    fn comparison(
        &self,
        draft: &Draft<Extra, Reg>,
        mut condition: VReg,
    ) -> Option<FloatComparison> {
        let mut test = FloatTest::NotAbove;
        loop {
            let tested = draft.instructions[self.definitions[condition.index()]?];
            let operands = &draft.operands[tested.operands.range()];
            match (tested.opcode, tested.immediate, operands) {
                (Opcode::FloatNotAbove, Immediate::Bits(bits), &[left, right]) => {
                    return Some(FloatComparison {
                        test,
                        compared: [left, right],
                        bits,
                    });
                }
                (Opcode::Equal, _, &[left, right]) if self.constants[right.index()] == Some(0) => {
                    condition = left;
                    test = test.inverse();
                }
                _ => return None,
            }
        }
    }
}

/// Removes the comparisons that nothing reads any more.
fn drop_unread_tests(draft: &mut Draft<Extra, Reg>) {
    let mut reads = draft.reads();
    for block in &mut draft.blocks {
        block.instructions.reverse();
        block.instructions.retain(|&id| {
            let inst = draft.instructions[id];
            let unread = matches!(inst.opcode, Opcode::FloatNotAbove | Opcode::Equal)
                && (inst.result).is_some_and(|result| reads[result.index()] == 0);
            if unread {
                for value in &draft.operands[inst.operands.range()] {
                    reads[value.index()] -= 1;
                }
            }
            !unread
        });
        block.instructions.reverse();
    }
}

/// Replaces a sum that converts a whole number to a float with one conversion
/// instruction.
///
/// For example, take an integer n below 2^52 and add the bit pattern of the
/// double 2^52. The result is the bit pattern of 2^52 + n, and subtracting 2^52
/// from that float gives n. For a binary32 number, the power is 2^23.
pub(super) fn convert_whole(draft: &mut Draft<Extra, Reg>) {
    let constants = constants(draft);
    let offsets = offsets(draft, &constants);
    let mut reads = draft.reads();
    let mut converted = false;
    for at in 0..draft.instructions.len() {
        let inst = draft.instructions[InstId::at(at)];
        let Some(Conversion { sum, whole, format }) = converts(draft, inst, &constants, &offsets)
        else {
            continue;
        };
        let operands = append(&mut draft.operands, &[whole]);
        let inst = &mut draft.instructions[InstId::at(at)];
        inst.opcode = Opcode::Target(Extra::FloatOfWhole);
        inst.operands = operands;
        inst.immediate = Immediate::Bits(format.bits());
        reads[sum.index()] -= 1;
        converted = true;
    }
    if converted {
        let instructions = &draft.instructions;
        for block in &mut draft.blocks {
            block.instructions.retain(|&id| {
                (instructions[id].result)
                    .is_none_or(|sum| offsets[sum.index()].is_none() || reads[sum.index()] != 0)
            });
        }
    }
}

/// A float subtraction that converts the number `whole`. `sum` is the integer
/// sum that it reads.
struct Conversion {
    sum: VReg,
    whole: VReg,
    format: Format,
}

fn converts(
    draft: &Draft<Extra, Reg>,
    inst: Inst<Extra>,
    constants: &[Option<u64>],
    offsets: &[Option<Offset>],
) -> Option<Conversion> {
    let (Opcode::Float, Immediate::Float(Float { format, operation })) =
        (inst.opcode, inst.immediate)
    else {
        return None;
    };
    let (Operation::Sub, &[sum, power]) = (operation, &draft.operands[inst.operands.range()])
    else {
        return None;
    };
    let Offset { whole, pattern } = offsets[sum.index()]?;
    let fraction = match format {
        Format::Binary32 => 23,
        Format::Binary64 => 52,
    };
    let start = Some(format.power_of_two(fraction));
    (pattern == start
        && constants[power.index()] == start
        && draft.widths[whole.index()] <= fraction)
        .then_some(Conversion { sum, whole, format })
}

fn constants(draft: &Draft<Extra, Reg>) -> Vec<Option<u64>> {
    let mut constants = vec![None; draft.widths.len()];
    for inst in &draft.instructions {
        if let (Opcode::Constant, Immediate::Integer(number), Some(result)) =
            (inst.opcode, inst.immediate, inst.result)
        {
            constants[result.index()] = Some(number);
        }
    }
    constants
}

/// An addition of `whole` and a constant. `pattern` is absent if the other
/// operand isn't a constant.
#[derive(Clone, Copy)]
struct Offset {
    whole: VReg,
    pattern: Option<u64>,
}

/// Returns the addition that defines each value, if one does.
fn offsets(draft: &Draft<Extra, Reg>, constants: &[Option<u64>]) -> Vec<Option<Offset>> {
    let mut offsets = vec![None; draft.widths.len()];
    for inst in &draft.instructions {
        if let (Opcode::Add, Some(sum), &[whole, power]) = (
            inst.opcode,
            inst.result,
            &draft.operands[inst.operands.range()],
        ) {
            offsets[sum.index()] = Some(Offset {
                whole,
                pattern: constants[power.index()],
            });
        }
    }
    offsets
}

/// Loads each constant that only float instructions read directly into a vector
/// register, from memory or by zeroing. Otherwise it would be written to a
/// general register and moved.
pub(super) fn load_constants(draft: &mut Draft<Extra, Reg>) {
    let mut floats = vec![true; draft.widths.len()];
    for block in &draft.blocks {
        for &id in &block.instructions {
            let inst = draft.instructions[id];
            if !is_float(inst.opcode) {
                for &value in &draft.operands[inst.operands.range()] {
                    floats[value.index()] = false;
                }
            }
        }
        let mut passed = |values: &[VReg]| {
            for &value in values {
                floats[value.index()] = false;
            }
        };
        match block.terminator {
            Some(Terminator::Jump { args, .. }) => passed(&draft.operands[args.range()]),
            Some(Terminator::Branch {
                condition,
                then_args,
                else_args,
                ..
            }) => {
                passed(&[condition]);
                passed(&draft.operands[then_args.range()]);
                passed(&draft.operands[else_args.range()]);
            }
            Some(Terminator::Return { values, .. }) => passed(&draft.operands[values.range()]),
            Some(Terminator::Halt) | None => {}
        }
    }
    for inst in &mut draft.instructions {
        if inst.opcode == Opcode::Constant
            && inst.result.is_some_and(|result| floats[result.index()])
        {
            inst.opcode = Opcode::Target(Extra::FloatConstant);
        }
    }
}
