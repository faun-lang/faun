//! Keep float patterns in the vector bank: a bitwise operation on one, or a
//! conversion that clears its sign, is computed there, and a constant only float instructions read is loaded
//! there from memory.

use barb::float::{Float, Format, Operation};
use barb::index::Range;
use faun_regalloc::registers::{InstId, Terminator};
use faun_regalloc::selection::{Draft, FloatBits, Immediate, Inst, append};

use super::invariants::is_float;
use super::{Extra, Opcode, Reg, VReg};

/// `xorps`, `andps` and `orps` give the same bits as their integer forms, so
/// a negation that float arithmetic feeds stays in its register: one
/// instruction with the sign mask, in place of a move out, the mask written
/// to a register, the operation and a move back.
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

/// A whole number small enough to sit in a format's fraction becomes a float
/// by adding the pattern of the power of two that starts there and taking
/// that power away again. One instruction converts it instead.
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

/// A whole number that becomes a float through a sum.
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

/// A whole number and the constant added to it, if it is one.
#[derive(Clone, Copy)]
struct Offset {
    whole: VReg,
    pattern: Option<u64>,
}

/// The sum each value is, if any.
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

/// A constant that only float instructions read is loaded into a vector
/// register, from memory or by zeroing it, rather than written to an integer
/// register and moved.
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
