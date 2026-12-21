//! Keep float patterns in the vector bank: a bitwise operation on one, or a
//! conversion that clears its sign, is computed there, and a constant only float instructions read is loaded
//! there from memory.

use barb::index::Range;
use faun_regalloc::registers::Terminator;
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
