//! Writes the loop that computes totals over batches of bytes, such as a sum.

use faun_machine::ir::Direction;
use faun_machine::ir::byte_lanes::{Chunk, Run, Taken, Total};

use super::{COPY_SCRATCH, steps};
use crate::machine::{
    Alu, Assembler, ByteVector, Condition, IndexedAddress, Joined, LaneBits, Lanes, MemoryWidth,
    Packed, Reg, RegisterWidth,
};
use crate::selected::lanes::{Totaling, is_steady};

/// The largest 16-bit number that is positive when read as signed.
const SIGNED: u64 = 0x7fff;

/// Writes the loop for `run`. `args` holds the index, the end, the address for
/// the totals, the address of the weights if there are any, and then the
/// registers that the steps read.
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
    // Go backwards, because a total of prefixes adds the sum from before this
    // batch, and that sum comes earlier in the list.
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

/// Sets the totals to their starting values, and the ones and the weights that
/// every batch uses.
fn begin(asm: &mut Assembler, run: &Run, regs: &Totaling, weights: &[Reg]) {
    let at = COPY_SCRATCH;
    for (total, &reg) in run.totals.iter().zip(&regs.totals) {
        joined(asm, Joined::Xor, reg, reg, reg);
        if matches!(total.taken, Taken::Least | Taken::And) {
            // A register compares equal to itself, which sets every bit.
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
            offset: 0,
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

/// Adds unsigned 16-bit lanes to 32-bit ones, first the high lane of each pair
/// and then the low lane.
fn add_unsigned(asm: &mut Assembler, total: Reg, lanes: Reg, scratch: Reg) {
    use Direction::{Down, Up};
    let bits = LaneBits::ThirtyTwo;
    shift(asm, Down, bits, 16, scratch, lanes);
    joined(asm, Joined::Add32, total, total, scratch);
    shift(asm, Up, bits, 16, scratch, lanes);
    shift(asm, Down, bits, 16, scratch, scratch);
    joined(asm, Joined::Add32, total, total, scratch);
}

/// Adds up or combines the lanes of the total at `place`, and leaves the result
/// in the low 64 bits of its register.
fn gather(asm: &mut Assembler, regs: &Totaling, place: usize, Total { taken, .. }: Total) {
    let (total, scratch) = (regs.totals[place], regs.scratch);
    let op = match taken {
        Taken::Sum => {
            widen(asm, total, scratch);
            Joined::Add64
        }
        Taken::Prefixes => {
            // A batch has 16 lanes, and the sum of the earlier batches is part
            // of the prefix at each of them. So that part counts 16 times.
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

/// Adds each pair of 32-bit lanes into one lane of 64 bits.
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
