//! A run of batches of bytes, taken into totals.

use faun_machine::ir::Direction;
use faun_machine::ir::byte_lanes::{Chunk, Run, Taken, Total};

use super::{COPY_SCRATCH, steps};
use crate::machine::{
    Alu, Assembler, ByteVector, Condition, IndexedAddress, Joined, LaneBits, Lanes, MemoryWidth,
    Packed, Reg, RegisterWidth,
};
use crate::selected::lanes::{Totaling, is_steady};

/// The most of a lane that is not negative as a signed number.
const SIGNED: u64 = 0x7fff;

/// `args` are the index, the end, where the totals go, the weights where
/// there are any, and what the steps read.
pub(super) fn emit(asm: &mut Assembler, chunk: &Chunk, run: &Run, args: &[Reg], disp: i32) {
    let regs = Totaling::of(chunk, run).expect("selection found registers");
    let [index, end, into, ref inputs @ ..] = *args else {
        unreachable!("three registers of every run")
    };
    let (weights, inputs) = inputs.split_at(usize::from(run.weights.is_some()));
    let at = COPY_SCRATCH;
    let addr = |base| IndexedAddress {
        base,
        index: at,
        scale: 0,
    };

    begin(asm, run, &regs, weights);
    steps(asm, chunk, &regs.steps, inputs, disp, addr, is_steady);

    asm.mov_reg(at, index, RegisterWidth::Word);
    let again = asm.label();
    asm.bind(again);
    let changes = |step: &_| !is_steady(step);
    steps(asm, chunk, &regs.steps, inputs, disp, addr, changes);
    // A sum of sums adds the sum as it was before this batch.
    for place in (0..run.totals.len()).rev() {
        take(asm, run, &regs, place);
    }
    let bytes = i32::try_from(chunk.batch.bytes()).expect("a few bytes");
    asm.alu_immediate(Alu::Add, at, bytes, 64);
    asm.alu(Alu::Compare, at, end, 64);
    asm.jump_if(Condition::NotEqual, again);

    for (place, total) in run.totals.iter().enumerate() {
        gather(asm, &regs, place, *total);
    }
    asm.bytes(ByteVector::ZeroUpper, Lanes::ThirtyTwo);
    for (slot, &reg) in (0..).zip(&regs.totals) {
        asm.store(MemoryWidth::Word, reg, into, 8 * slot);
    }
}

/// Sets each register that a batch adds to, or that is the same for all.
fn begin(asm: &mut Assembler, run: &Run, regs: &Totaling, weights: &[Reg]) {
    let at = COPY_SCRATCH;
    for (total, &reg) in run.totals.iter().zip(&regs.totals) {
        joined(asm, Joined::Xor, reg, reg, reg);
        if matches!(total.taken, Taken::Least | Taken::And) {
            // Equal to itself, so all ones.
            asm.bytes(
                ByteVector::Equal {
                    dst: reg,
                    left: reg,
                    right: reg,
                },
                Lanes::ThirtyTwo,
            );
        }
    }
    for &reg in regs.within.iter().flatten() {
        joined(asm, Joined::Xor, reg, reg, reg);
    }
    asm.mov_imm32(at, 1);
    asm.packed(Packed::BroadcastWords { wide: true }, regs.ones, at);
    if let (Some(reg), &[weights]) = (regs.weights, weights) {
        let load = ByteVector::Load {
            dst: reg,
            base: weights,
            aligned: false,
        };
        asm.bytes(load, Lanes::ThirtyTwo);
    }
}

fn joined(asm: &mut Assembler, op: Joined, dst: Reg, left: Reg, right: Reg) {
    asm.packed(Packed::Joined(op, left), dst, right);
}

fn shift(asm: &mut Assembler, direction: Direction, bits: LaneBits, by: u8, dst: Reg, src: Reg) {
    let op = Packed::ShiftLanes {
        direction,
        bits,
        by,
    };
    asm.packed(op, dst, src);
}

/// Adds a batch to the total at `place`.
fn take(asm: &mut Assembler, run: &Run, regs: &Totaling, place: usize) {
    let Total { taken, step, most } = run.totals[place];
    let (total, lanes, scratch) = (regs.totals[place], regs.steps[step], regs.scratch);
    let op = match taken {
        Taken::Sum if most <= SIGNED => {
            joined(asm, Joined::PairProducts, scratch, lanes, regs.ones);
            joined(asm, Joined::Add32, total, total, scratch);
            return;
        }
        Taken::Sum => {
            add_unsigned(asm, total, lanes, scratch);
            return;
        }
        Taken::Prefixes => {
            let sum = run.sum_of(step);
            joined(asm, Joined::Add32, total, total, regs.totals[sum]);
            let weights = regs.weights.expect("weights for prefixes");
            let within = regs.within[place].expect("a register for each prefixes");
            joined(asm, Joined::PairProducts, scratch, lanes, weights);
            joined(asm, Joined::Add32, within, within, scratch);
            return;
        }
        Taken::Least => Joined::Least,
        Taken::Most => Joined::Most,
        Taken::And => Joined::And,
        Taken::Or => Joined::Or,
        Taken::Xor => Joined::Xor,
    };
    joined(asm, op, total, total, lanes);
}

/// Adds `lanes` to lanes twice as wide, the high ones and then the low.
fn add_unsigned(asm: &mut Assembler, total: Reg, lanes: Reg, scratch: Reg) {
    use Direction::{Down, Up};
    let bits = LaneBits::ThirtyTwo;
    shift(asm, Down, bits, 16, scratch, lanes);
    joined(asm, Joined::Add32, total, total, scratch);
    shift(asm, Up, bits, 16, scratch, lanes);
    shift(asm, Down, bits, 16, scratch, scratch);
    joined(asm, Joined::Add32, total, total, scratch);
}

/// Leaves the total at `place` in the low word of its register.
fn gather(asm: &mut Assembler, regs: &Totaling, place: usize, Total { taken, .. }: Total) {
    let (total, scratch) = (regs.totals[place], regs.scratch);
    let op = match taken {
        Taken::Sum => {
            widen(asm, total, scratch);
            Joined::Add64
        }
        Taken::Prefixes => {
            // Each batch before a lane's adds to all sixteen of its lanes.
            let within = regs.within[place].expect("a register for each prefixes");
            widen(asm, total, scratch);
            shift(asm, Direction::Up, LaneBits::SixtyFour, 4, total, total);
            widen(asm, within, scratch);
            joined(asm, Joined::Add64, total, total, within);
            Joined::Add64
        }
        Taken::Least => Joined::Least,
        Taken::Most => Joined::Most,
        Taken::And => Joined::And,
        Taken::Or => Joined::Or,
        Taken::Xor => Joined::Xor,
    };
    asm.packed(Packed::UpperHalf, scratch, total);
    joined(asm, op, total, total, scratch);
    asm.packed(Packed::SwapWords, scratch, total);
    joined(asm, op, total, total, scratch);
    if op != Joined::Add64 {
        for by in [32, 16] {
            shift(
                asm,
                Direction::Down,
                LaneBits::SixtyFour,
                by,
                scratch,
                total,
            );
            joined(asm, op, total, total, scratch);
        }
    }
}

/// Lanes of 32 bits added to their neighbours in lanes of 64.
fn widen(asm: &mut Assembler, lanes: Reg, scratch: Reg) {
    shift(
        asm,
        Direction::Down,
        LaneBits::SixtyFour,
        32,
        scratch,
        lanes,
    );
    shift(asm, Direction::Up, LaneBits::SixtyFour, 32, lanes, lanes);
    shift(asm, Direction::Down, LaneBits::SixtyFour, 32, lanes, lanes);
    joined(asm, Joined::Add64, lanes, lanes, scratch);
}
