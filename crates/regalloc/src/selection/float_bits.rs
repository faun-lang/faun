//! Bitwise operations on a float's pattern.
//!
//! The standard negates a float, takes its magnitude and so on by a bitwise
//! operation on its pattern with a constant, such as `neg`'s exclusive or with
//! the sign bit; a magnitude may arrive as a conversion that keeps all bits
//! but the sign. Where float arithmetic writes the operand or reads the
//! result, a target with float registers does better to compute it there,
//! with its own instruction for the same bits, than to move the pattern to
//! an integer register and back.

use super::{Draft, Immediate, Opcode};
use crate::registers::{BlockId, InstId, VReg};

/// One of the bitwise operations a target may compute on a float's pattern.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bitwise {
    And,
    Or,
    Xor,
}

/// A bitwise operation of a float's pattern with a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FloatBits {
    pub inst: InstId,
    pub block: BlockId,
    pub op: Bitwise,
    /// The pattern the operation reads.
    pub value: VReg,
    /// The register holding the constant, unless the operation is a
    /// conversion, which has none.
    pub constant: Option<VReg>,
    /// The constant, which fits `bits`.
    pub mask: u64,
    pub bits: u16,
}

impl FloatBits {
    /// Whether an integer register computes it as cheaply as a vector
    /// register, from a pattern already there: a conversion takes two
    /// shifts and an operation with an immediate one instruction, where the
    /// vector register needs the pattern moved and the mask loaded.
    fn is_cheap_in_integers(self) -> bool {
        self.constant.is_none() || i32::try_from(self.mask.cast_signed()).is_ok() || self.bits == 32
    }
}

impl<X: Copy + Eq, R: 'static> Draft<X, R> {
    /// Every `and`, `or` and `xor` of a 32- or 64-bit pattern with a constant,
    /// and every conversion of one to all its bits but the top, where float
    /// arithmetic writes the pattern, or another such operation does, or
    /// where it reads the result and the integer form would need the mask
    /// written to a register of its own.
    #[must_use]
    pub fn float_bits(&self) -> Vec<FloatBits> {
        let mut floats = vec![false; self.widths.len()];
        for block in &self.blocks {
            for &id in &block.instructions {
                let inst = self.instructions[id];
                let operands = &self.operands[inst.operands.range()];
                match inst.opcode {
                    Opcode::Float => floats.extend_marked(operands.iter().chain(&inst.result)),
                    Opcode::FloatNotAbove | Opcode::Truncate => floats.extend_marked(operands),
                    _ => {}
                }
            }
        }
        let mut candidates = self.bitwise_with_constants();
        let mut found = Vec::new();
        let mut changed = true;
        while changed {
            changed = false;
            candidates.retain(|&(bits, result)| {
                let read = floats[result.index()] && !bits.is_cheap_in_integers();
                if !floats[bits.value.index()] && !read {
                    return true;
                }
                floats.extend_marked(&[bits.value, result]);
                found.push(bits);
                changed = true;
                false
            });
        }
        found
    }

    /// Each bitwise operation of a pattern with a constant, and its result.
    fn bitwise_with_constants(&self) -> Vec<(FloatBits, VReg)> {
        let mut constants = vec![None; self.widths.len()];
        for inst in &self.instructions {
            if let (Opcode::Constant, Immediate::Integer(number), Some(result)) =
                (inst.opcode, inst.immediate, inst.result)
            {
                constants[result.index()] = Some(number);
            }
        }
        let mut found = Vec::new();
        for (block, instructions) in self.blocks.iter_enumerated() {
            for &inst in &instructions.instructions {
                if let Some(result) = self.instructions[inst].result
                    && let Some(bits) = self.as_float_bits(inst, block, &constants)
                {
                    found.push((bits, result));
                }
            }
        }
        found
    }

    fn as_float_bits(
        &self,
        inst: InstId,
        block: BlockId,
        constants: &[Option<u64>],
    ) -> Option<FloatBits> {
        let written = self.instructions[inst];
        let operands = &self.operands[written.operands.range()];
        let (op, bits, value, constant, mask) = match (written.opcode, written.immediate, operands)
        {
            (Opcode::Convert, Immediate::Bits(kept @ (31 | 63)), &[value])
                if self.widths[value.index()] == kept + 1 =>
            {
                (Bitwise::And, kept + 1, value, None, (1 << kept) - 1)
            }
            (opcode, Immediate::Bits(bits @ (32 | 64)), &[left, right]) => {
                let op = match opcode {
                    Opcode::And => Bitwise::And,
                    Opcode::Or => Bitwise::Or,
                    Opcode::Xor => Bitwise::Xor,
                    _ => return None,
                };
                match (constants[left.index()], constants[right.index()]) {
                    (None, Some(mask)) => (op, bits, left, Some(right), mask),
                    (Some(mask), None) => (op, bits, right, Some(left), mask),
                    _ => return None,
                }
            }
            _ => return None,
        };
        (bits == 64 || u32::try_from(mask).is_ok()).then_some(FloatBits {
            inst,
            block,
            op,
            value,
            constant,
            mask,
            bits,
        })
    }
}

trait Marked {
    fn extend_marked<'a>(&mut self, values: impl IntoIterator<Item = &'a VReg>);
}

impl Marked for Vec<bool> {
    fn extend_marked<'a>(&mut self, values: impl IntoIterator<Item = &'a VReg>) {
        for value in values {
            self[value.index()] = true;
        }
    }
}
