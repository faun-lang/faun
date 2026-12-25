//! Division of 32-bit words, for which Armv6-M has no instruction.

use crate::assembler::{Alu, Assembler, Cond, Inst, Reg, Sum};

const R0: Reg = Reg::low(0);
const R1: Reg = Reg::low(1);
const R2: Reg = Reg::low(2);
const R3: Reg = Reg::low(3);

/// Divides r0 by r1, one bit at a time. The quotient is left in r0 and the
/// remainder in r1, and r2 and r3 are overwritten.
///
/// Dividing by zero gives a quotient of zero, with the dividend as the
/// remainder.
pub(crate) fn divide(asm: &mut Assembler) {
    let [by_zero, next, take, skip] = [(); 4].map(|()| asm.label());
    let jump_if = |cond, target| Inst::JumpIf { cond, target };
    asm.push(Inst::CompareNumber { reg: R1, number: 0 });
    asm.push(jump_if(Cond::Equal, by_zero));
    // Each step shifts the top bit of the dividend out of r0 and into r2, the
    // remainder so far. The quotient's bits enter r0 from the bottom. Doubling
    // r2 can carry out of its top bit, and then the divisor always fits.
    asm.number(R2, 0);
    asm.number(R3, 32);
    asm.bind(next);
    asm.push(sum(Sum::Add, R0, R0));
    asm.alu(Alu::AddCarry, R2, R2);
    asm.push(jump_if(Cond::NotBelow, take));
    asm.alu(Alu::Compare, R2, R1);
    asm.push(jump_if(Cond::Below, skip));
    asm.bind(take);
    asm.push(sum(Sum::Subtract, R2, R1));
    asm.push(sum_number(Sum::Add, R0, 1));
    asm.bind(skip);
    asm.push(sum_number(Sum::Subtract, R3, 1));
    asm.push(jump_if(Cond::NotEqual, next));
    asm.mov(R1, R2);
    asm.push(Inst::Return);
    asm.bind(by_zero);
    asm.mov(R1, R0);
    asm.number(R0, 0);
    asm.push(Inst::Return);
}

const fn sum(op: Sum, dst: Reg, right: Reg) -> Inst {
    Inst::Sum {
        op,
        dst,
        left: dst,
        right,
    }
}

const fn sum_number(op: Sum, reg: Reg, number: u8) -> Inst {
    Inst::SumNumber { op, reg, number }
}
