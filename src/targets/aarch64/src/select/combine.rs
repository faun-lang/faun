//! Pairs of selected instructions that `AArch64` does in one, where the first
//! has no reader but the second: a product added or subtracted, and a
//! choice on one bit.
//!
//! Each pair must be in one block, so that the instruction left keeps its
//! place in or out of a loop.

use super::{Arm64, BlockId, Extra, Inst, InstId, Opcode, Terminator, VReg};
use crate::machine::{ProductOp, RegisterWidth, add_immediate, mask};
use faun_machine::ir::Direction;
use faun_regalloc::selection::{Draft, Immediate, Selector, append};
use rustc_hash::{FxHashMap, FxHashSet};

/// An integer product that only an addition or subtraction reads becomes
/// `madd` or `msub`. Float arithmetic never comes here: it is
/// [`Opcode::Float`], and a product rounded once in place of twice would
/// change its result.
#[expect(
    clippy::too_many_lines,
    reason = "one walk over each block, pairing as it goes"
)]
pub(super) fn products(selector: &mut Selector<'_, Arm64>) {
    let reads = reads(selector);
    let constants = constants(selector);
    let draft = &mut selector.draft;
    for at in 0..draft.blocks.len() {
        let block = BlockId::at(at);
        let mut products = FxHashMap::<VReg, InstId>::default();
        let mut fused = FxHashSet::<InstId>::default();
        for id in draft.blocks[block].instructions.clone() {
            let inst = draft.instructions[id];
            let (Immediate::Bits(bits), Some(result)) = (inst.immediate, inst.result) else {
                continue;
            };
            let operands = &draft.operands[inst.operands.range()];
            match inst.opcode {
                // A multiplier that shifts and adds stays: see
                // `multiplier` in lowering.
                Opcode::Multiply
                    if reads[result.index()] == 1
                        && constants[operands[1].index()]
                            .and_then(super::allocate::multiplier)
                            .is_none() =>
                {
                    products.insert(result, id);
                }
                Opcode::Add | Opcode::Subtract => {
                    let (left, right) = (operands[0], operands[1]);
                    // A product less a number is not one instruction. A
                    // number that lowering adds as an immediate, which it
                    // does only on the right, costs no instruction.
                    let immediate =
                        constants[right.index()].is_some_and(|number| fits_add(number, bits));
                    let pairs: &[(VReg, VReg)] = match inst.opcode {
                        Opcode::Add if immediate => &[],
                        Opcode::Add => &[(right, left), (left, right)],
                        _ => &[(right, left)],
                    };
                    let Some(&(product, addend)) = pairs.iter().find(|&&(product, _)| {
                        products.get(&product).is_some_and(|&multiply| {
                            draft.instructions[multiply].immediate == Immediate::Bits(bits)
                        })
                    }) else {
                        continue;
                    };
                    let multiply = products.remove(&product).expect("a product");
                    let factors = draft.instructions[multiply].operands;
                    let factors = [
                        draft.operands[factors.range()][0],
                        draft.operands[factors.range()][1],
                    ];
                    draft.instructions[id] =
                        multiply_add(draft, inst.opcode, result, factors, addend, bits);
                    fused.insert(multiply);
                }
                _ => {}
            }
        }
        if !fused.is_empty() {
            draft.blocks[block]
                .instructions
                .retain(|id| !fused.contains(id));
        }
    }
}

/// A choice on one bit of a value, which only the choice reads, becomes
/// `tst` of that bit and `csel`: a sign extracted by a shift, a bit kept
/// by a mask, or the low bit a conversion keeps.
pub(super) fn bit_selects(selector: &mut Selector<'_, Arm64>) {
    let reads = reads(selector);
    let constants = constants(selector);
    let draft = &mut selector.draft;
    for at in 0..draft.blocks.len() {
        let block = BlockId::at(at);
        let mut bits = FxHashMap::<VReg, (InstId, VReg, u64)>::default();
        let mut folded = FxHashSet::<InstId>::default();
        for id in draft.blocks[block].instructions.clone() {
            let inst = draft.instructions[id];
            let operands = &draft.operands[inst.operands.range()];
            if inst.opcode == Opcode::Select && inst.immediate == Immediate::None {
                let Some(&(extract, source, bit)) = bits.get(&operands[0]) else {
                    continue;
                };
                let (then, otherwise) = (operands[1], operands[2]);
                draft.instructions[id] = Inst {
                    opcode: Opcode::Target(Extra::SelectBit),
                    result: inst.result,
                    operands: append(&mut draft.operands, &[source, then, otherwise]),
                    immediate: Immediate::Integer(bit),
                    at: inst.at,
                };
                folded.insert(extract);
                continue;
            }
            let Some(result) = inst.result.filter(|result| reads[result.index()] == 1) else {
                continue;
            };
            if let Some(bit) = one_bit(inst, operands, &constants) {
                bits.insert(result, (id, operands[0], bit));
            }
        }
        if !folded.is_empty() {
            draft.blocks[block]
                .instructions
                .retain(|id| !folded.contains(id));
        }
    }
}

fn multiply_add(
    draft: &mut Draft<Extra, crate::machine::Reg>,
    opcode: Opcode,
    result: VReg,
    [first, second]: [VReg; 2],
    addend: VReg,
    bits: u16,
) -> Inst {
    let op = if opcode == Opcode::Add {
        ProductOp::Add
    } else {
        ProductOp::Subtract
    };
    Inst {
        opcode: Opcode::Target(Extra::MultiplyAdd(op)),
        result: Some(result),
        operands: append(&mut draft.operands, &[first, second, addend]),
        immediate: Immediate::Bits(bits),
        at: faun_machine::ir::Line::default(),
    }
}

/// The one bit of its first operand that `inst` keeps, in place, if it
/// keeps one alone.
fn one_bit(inst: Inst, operands: &[VReg], constants: &[Option<u64>]) -> Option<u64> {
    let sign = 1 << 63;
    match (inst.opcode, inst.immediate) {
        // A shift by 32 or more shifts the whole register, so the sign is
        // all that is left of it, as of a shift by a register.
        (
            Opcode::Shift,
            Immediate::Shift {
                direction: Direction::Down,
                by: 63,
                ..
            },
        ) => Some(sign),
        (Opcode::ShiftDown, _) => (constants[operands[1].index()] == Some(63)).then_some(sign),
        (Opcode::And, Immediate::Bits(width)) => constants[operands[1].index()]
            .filter(|&number| number.is_power_of_two() && (width >= 64 || number < 1 << width)),
        (Opcode::Convert, Immediate::Bits(1)) => Some(1),
        _ => None,
    }
}

fn fits_add(number: u64, bits: u16) -> bool {
    let mask = mask(RegisterWidth::for_bits(bits));
    add_immediate(number & mask).is_some() || add_immediate(number.wrapping_neg() & mask).is_some()
}

/// How many operands, conditions and edges read each value.
fn reads(selector: &Selector<'_, Arm64>) -> Vec<u32> {
    let draft = &selector.draft;
    let mut reads = vec![0; draft.widths.len()];
    let mut read = |values: &[VReg]| {
        for value in values {
            reads[value.index()] += 1;
        }
    };
    for block in &draft.blocks {
        for &id in &block.instructions {
            read(&draft.operands[draft.instructions[id].operands.range()]);
        }
        match block.terminator {
            Some(Terminator::Jump { args, .. }) => read(&draft.operands[args.range()]),
            Some(Terminator::Branch {
                condition,
                then_args,
                else_args,
                ..
            }) => {
                read(&[condition]);
                read(&draft.operands[then_args.range()]);
                read(&draft.operands[else_args.range()]);
            }
            Some(Terminator::Return { values, .. }) => read(&draft.operands[values.range()]),
            Some(Terminator::Halt) | None => {}
        }
    }
    reads
}

/// The number each value is, where a constant defines it.
fn constants(selector: &Selector<'_, Arm64>) -> Vec<Option<u64>> {
    let draft = &selector.draft;
    let mut constants = vec![None; draft.widths.len()];
    for block in &draft.blocks {
        for &id in &block.instructions {
            if let Inst {
                opcode: Opcode::Constant,
                result: Some(result),
                immediate: Immediate::Integer(number),
                ..
            } = draft.instructions[id]
            {
                constants[result.index()] = Some(number);
            }
        }
    }
    constants
}

#[cfg(test)]
mod tests {
    use crate::machine::{Alu, FloatOp, Inst, ProductOp, Reg};
    use barb::float::{Float, Format, Operation};
    use faun_machine::ir::{Binary, Class, Direction, Program, Relation};

    /// What `body` selects to, as the one function `main` calls with three
    /// words.
    fn selected(
        results: usize,
        body: impl FnOnce(&mut faun_machine::ir::Builder, &[faun_machine::ir::ValueId]),
    ) -> Vec<Inst> {
        let (mut program, main) = Program::new("main");
        let tested = program.declare("tested", &[Class::Word; 3], &vec![Class::Word; results]);
        program.define(tested, body);
        program.define(main, |b, _| {
            let one = b.constant(Class::Word, 1);
            let results = b.call(tested, &[one, one, one]);
            b.ret(&results[..1]);
        });
        super::super::select_and_allocate(&program)
            .unwrap()
            .instructions()
            .to_vec()
    }

    /// A product only a sum or a difference reads is `madd` or `msub`; one
    /// read twice, or less a number, stays `mul`.
    #[test]
    fn fuses_a_product_into_its_only_sum() {
        let instructions = selected(5, |b, args| {
            let [x, y, z] = [args[0], args[1], args[2]];
            let product = b.binary(Binary::Mul, x, y);
            let sum = b.binary(Binary::Add, z, product);
            let product = b.binary(Binary::Mul, y, z);
            let difference = b.binary(Binary::Sub, x, product);
            let shared = b.binary(Binary::Mul, x, z);
            let kept = b.binary(Binary::Add, shared, y);
            let product = b.binary(Binary::Mul, z, z);
            let less = b.binary(Binary::Sub, product, x);
            b.ret(&[sum, difference, kept, shared, less]);
        });
        let count = |wanted: ProductOp, fused: bool| {
            instructions
                .iter()
                .filter(|inst| {
                    matches!(inst, Inst::MulAdd { op, add, .. }
                        if *op == wanted && (*add != Reg::ZR) == fused)
                })
                .count()
        };
        assert_eq!(
            (
                count(ProductOp::Add, true),
                count(ProductOp::Subtract, true),
                count(ProductOp::Add, false)
            ),
            (1, 1, 2),
            "{instructions:?}"
        );
    }

    /// Faun rounds every float operation on its own, so a float product
    /// that a float sum reads stays `fmul` and `fadd`.
    #[test]
    fn leaves_a_float_product_and_sum_apart() {
        for format in [Format::Binary32, Format::Binary64] {
            let instructions = selected(1, |b, args| {
                let class = Class::fixed(format.bits());
                let [x, y, z] = [args[0], args[1], args[2]].map(|arg| b.convert(class, arg));
                let mul = Float {
                    format,
                    operation: Operation::Mul,
                };
                let add = Float {
                    format,
                    operation: Operation::Add,
                };
                let product = b.float(mul, &[x, y]);
                let sum = b.float(add, &[z, product]);
                let sum = b.convert(Class::Word, sum);
                b.ret(&[sum]);
            });
            let count = |wanted: fn(FloatOp) -> bool| {
                instructions
                    .iter()
                    .filter(|inst| matches!(inst, Inst::Float { op, .. } if wanted(*op)))
                    .count()
            };
            assert_eq!(
                (
                    count(|op| op == FloatOp::Mul),
                    count(|op| op == FloatOp::Add),
                    count(|op| matches!(op, FloatOp::MulAdd { .. } | FloatOp::MulSub { .. }))
                ),
                (1, 1, 0),
                "{format:?}: {instructions:?}"
            );
            assert!(
                !instructions
                    .iter()
                    .any(|inst| matches!(inst, Inst::MulAdd { .. })),
                "{format:?}: {instructions:?}"
            );
        }
    }

    /// A choice on the sign, by either shift, or on one masked bit, tests
    /// that bit in place; a choice on two bits still compares.
    #[test]
    fn chooses_on_one_bit_with_tst() {
        let instructions = selected(4, |b, args| {
            let [x, y, z] = [args[0], args[1], args[2]];
            let sixty_three = b.constant(Class::Word, 63);
            let sign = b.binary(Binary::ShiftDown, x, sixty_three);
            let by_sign = b.select(sign, y, z);
            let sign = b.shift(Class::Word, Direction::Down, y, 63);
            let by_shifted_sign = b.select(sign, x, z);
            let eight = b.constant(Class::Word, 8);
            let bit = b.binary(Binary::And, z, eight);
            let by_bit = b.select(bit, x, y);
            let two_bits = b.shift(Class::Word, Direction::Down, x, 62);
            let by_two_bits = b.select(two_bits, y, z);
            b.ret(&[by_sign, by_shifted_sign, by_bit, by_two_bits]);
        });
        let tests: Vec<u64> = instructions
            .iter()
            .filter_map(|inst| match inst {
                Inst::LogicImm {
                    op: Alu::Ands,
                    dst: Reg::ZR,
                    imm,
                    ..
                } => Some(*imm),
                _ => None,
            })
            .collect();
        assert_eq!(tests, [1 << 63, 1 << 63, 8], "{instructions:?}");
        let selects = instructions
            .iter()
            .filter(|inst| matches!(inst, Inst::Select { .. }))
            .count();
        assert_eq!(selects, 4, "{instructions:?}");
    }

    /// A branch on whether the low bit is clear, which compares the bit
    /// with a constant that writes nothing, is `tbz` of the source.
    #[test]
    fn branches_on_a_compared_bit_with_tbz() {
        let instructions = selected(1, |b, args| {
            let bit = b.convert(Class::fixed(1), args[0]);
            let zero = b.constant(Class::fixed(1), 0);
            let clear = b.compare(Relation::Equal, bit, zero);
            b.if_(clear, &[], |b| b.ret(&[args[1]]), |b| b.ret(&[args[2]]));
        });
        assert!(
            instructions
                .iter()
                .any(|inst| matches!(inst, Inst::TestBit { bit: 0, .. })),
            "{instructions:?}"
        );
        assert!(
            !instructions
                .iter()
                .any(|inst| matches!(inst, Inst::Bitfield { .. } | Inst::JumpZero { .. })),
            "{instructions:?}"
        );
    }
}
