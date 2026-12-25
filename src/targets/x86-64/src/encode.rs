//! Encoding of an already selected x86-64 instruction sequence.
//!
//! Branch widths and data positions are layout facts, so symbolic labels,
//! frame slots, and data references become bytes only here.

use super::machine::{
    Address, Against, Allocated, Alu, Bitwise, ByteVector, Condition, FloatTest, Half,
    IndexedAddress, Inst, Joined, LaneBits, Lanes, Memory, MemoryWidth, Narrowing, Reg,
    RegisterWidth, ScanDirection, ShiftDirection, SlotOffset, StringMove, Words,
};
use super::{Code, Reloc, Run};
use barb::index::Range;
use faun_machine::targets::code::{self, BranchWidth, Layout};

impl Words {
    const fn opcode(self) -> u8 {
        match self {
            Self::Copy => 0x6f,
            Self::Add => 0xfd,
            Self::Sub => 0xf9,
            Self::Mul => 0xd5,
            Self::And => 0xdb,
            Self::Or => 0xeb,
            Self::Xor => 0xef,
            Self::More => 0x65,
        }
    }
}

/// VEX's code for the legacy prefix 0x66.
const OPERAND_SIZE: u8 = 1;

/// Encodes `program`, whose first instruction is at `base` in the image.
///
/// # Panics
/// If the code loads a constant [`Allocated::place_constants`] has not put
/// in the program's data.
#[expect(
    clippy::too_many_lines,
    reason = "one exhaustive encoding arm per x86 target instruction"
)]
pub(crate) fn encode(program: &Allocated, base: usize) -> Code {
    let mut asm = RawEncoder::default();
    let mut positions = Vec::with_capacity(program.instructions().len() + 1);
    let mut branches = Vec::new();
    let mut data_references = Vec::new();

    for inst in program.instructions() {
        positions.push(asm.here());
        match *inst {
            Inst::XorSelf { dst } => asm.xor_self(dst),
            Inst::Move { dst, src, width } => {
                asm.mov_reg(dst, src, width);
            }
            Inst::Exchange { left, right } => asm.exchange(left, right),
            Inst::PushImmediate(value) => asm.fixed(&[0x6A, value.cast_unsigned()]),
            Inst::PushRegister { src } => asm.push_reg(src),
            Inst::Pop { dst } => asm.pop(dst),
            Inst::MoveImmediate32 { dst, value } => asm.mov_imm32(dst, value),
            Inst::MoveSignExtendedImmediate32 { dst, value } => {
                asm.mov_sext_imm32(dst, value);
            }
            Inst::MoveImmediate64 { dst, value } => asm.mov_imm64(dst, value),
            Inst::LoadIndexed {
                width,
                dst,
                base,
                index,
                scale,
                displacement,
            } => asm.load_indexed(
                width,
                dst,
                IndexedAddress { base, index, scale },
                displacement,
            ),
            Inst::StoreIndexed {
                width,
                src,
                base,
                index,
                scale,
                displacement,
            } => asm.store_indexed(
                width,
                src,
                IndexedAddress { base, index, scale },
                displacement,
            ),
            Inst::StoreImmediate {
                width,
                base,
                index,
                scale,
                displacement,
                immediate,
            } => asm.store_immediate(
                width,
                Address { base, index, scale },
                displacement,
                immediate,
            ),
            Inst::Load {
                width,
                dst,
                base,
                displacement,
            } => match width {
                MemoryWidth::Byte => asm.load_byte(dst, base, displacement),
                MemoryWidth::Bits16 => asm.load_bits16(dst, base, displacement),
                MemoryWidth::Bits32 => asm.load_bits32(dst, base, displacement),
                MemoryWidth::Word => asm.load_word(dst, base, displacement),
            },
            Inst::Store {
                width,
                src,
                base,
                displacement,
            } => match width {
                MemoryWidth::Byte => asm.store_byte(src, base, displacement),
                MemoryWidth::Bits16 => asm.store_bits16(src, base, displacement),
                MemoryWidth::Bits32 => asm.store_bits32(src, base, displacement),
                MemoryWidth::Word => asm.store_word(src, base, displacement),
            },
            Inst::Narrow { dst, bits } => asm.narrow(dst, bits),
            Inst::TestLowBits { src, bits } => {
                asm.step();
                asm.rex_byte(None, src);
                asm.emit(&[0xF6, 0xC0 | src.low(), (1u8 << bits) - 1]);
            }
            Inst::Shift {
                direction,
                dst,
                by,
                bits,
            } => asm.shift(direction, dst, by, bits),
            Inst::ShiftByCount { direction, dst } => asm.shift_by_count(direction, dst),
            Inst::RotateLeft { dst, src, bits, by } => asm.rotate_left(dst, src, bits, by),
            Inst::Multiply { dst, src } => asm.multiply(dst, src),
            Inst::BitScan {
                direction,
                dst,
                src,
                width,
            } => asm.bit_scan(direction, dst, src, width),
            Inst::PopCount { dst, src, width } => {
                asm.pop_count(dst, src, width);
            }
            Inst::SwapBytes { dst, width } => asm.swap_bytes(dst, width),
            Inst::MultiplyImmediate {
                dst,
                src,
                immediate,
                bits,
            } => asm.multiply_immediate(dst, src, immediate, bits),
            Inst::Scale {
                dst,
                src,
                times,
                plus,
                bits,
            } => asm.scale(dst, src, times, plus, bits),
            Inst::ScaledAdd {
                dst,
                address,
                plus,
                width,
            } => {
                asm.step();
                asm.emit_indexed(&[0x8D], width, dst, address, plus);
            }
            Inst::Add3 {
                dst,
                base,
                index,
                plus,
                width,
            } => asm.add3(width, dst, (base, index), plus),
            Inst::FloatCompare { left, right, bits } => {
                asm.step();
                if bits == 64 {
                    asm.emit(&[0x66]);
                }
                asm.rex(RegisterWidth::Low32, Some(left), right);
                asm.emit(&[0x0f, 0x2e, modrm(left, right)]);
            }
            Inst::Float {
                float,
                dst,
                left,
                right,
            } => asm.float(float, dst, left, right),
            Inst::Truncate { dst, src, bits } => {
                // F3 or F2, REX.W, 0F 2C: the general register is the
                // ModRM reg field and the vector register the rm field.
                asm.step();
                asm.emit(&[if bits == 64 { 0xF2 } else { 0xF3 }]);
                asm.rex(RegisterWidth::Word, Some(dst), src);
                asm.emit(&[0x0F, 0x2C, modrm(dst, src)]);
            }
            Inst::FloatOfWhole { dst, src, bits } => {
                // F3 or F2, REX.W, 0F 2A: the vector register is the ModRM
                // reg field and the general register the rm field.
                asm.step();
                asm.emit(&[if bits == 64 { 0xF2 } else { 0xF3 }]);
                asm.rex(RegisterWidth::Word, Some(dst), src);
                asm.emit(&[0x0F, 0x2A, modrm(dst, src)]);
            }
            Inst::Packed { op, dst, src } => asm.packed(op, dst, src),
            Inst::Bytes { op, lanes } => asm.byte_vector(op, lanes),
            Inst::FloatBits {
                op,
                dst,
                left,
                right,
            } => asm.float_bits(op, dst, left, right),
            Inst::FloatMask {
                test,
                dst,
                left,
                right,
                bits,
            } => asm.float_mask(test, dst, [left, right], bits),
            Inst::FloatBlend {
                dst,
                mask,
                then,
                otherwise,
                bits,
            } => asm.float_blend(dst, mask, [then, otherwise], bits),
            Inst::LoadConstant { dst, .. } => {
                let constant = inst.constant().expect("a load reads a constant");
                let rip =
                    asm.rip_operand(&[if constant.bytes == 4 { 0xF3 } else { 0xF2 }], 0x10, dst);
                data_references.push((rip, program.constants().data(constant)));
            }
            Inst::FloatWithConstant {
                float, dst, left, ..
            } => {
                let constant = inst.constant().expect("the operation reads a constant");
                let step = asm.float_constant(float, dst, left);
                data_references.push((step, program.constants().data(constant)));
            }
            Inst::FloatCompareConstant { left, bits, .. } => {
                let constant = inst.constant().expect("the comparison reads a constant");
                let prefix: &[u8] = if bits == 64 { &[0x66] } else { &[] };
                let rip = asm.rip_operand(prefix, 0x2E, left);
                data_references.push((rip, program.constants().data(constant)));
            }
            Inst::FloatLoad {
                float,
                dst,
                left,
                address,
                displacement,
            } => asm.float_load(float, dst, left, address, displacement),
            Inst::FloatCompareLoad {
                left,
                address,
                displacement,
                bits,
            } => {
                asm.step();
                if bits == 64 {
                    asm.emit(&[0x66]);
                }
                asm.emit_at(&[0x0F, 0x2E], left, address, displacement);
            }
            Inst::Divide { divisor, width } => asm.divide(divisor, width),
            Inst::MultiplyWide => asm.multiply_wide(),
            Inst::HighProduct { dst, src } => asm.high_product(dst, src),
            Inst::ShiftAnywhere {
                direction,
                dst,
                src,
                count,
            } => asm.shift_anywhere(direction, dst, src, count),
            Inst::Increment { dst } => {
                asm.step();
                asm.rex(RegisterWidth::Word, None, dst);
                asm.emit(&[0xFF, 0xC0 | dst.low()]);
            }
            Inst::Syscall => asm.fixed(&[0x0F, 0x05]),
            Inst::LoadThread { dst, displacement } => asm.load_thread(dst, displacement),
            Inst::LoadShared { dst, base } => asm.load_word(dst, base, 0),
            Inst::ExchangeMemory { base, with } => asm.exchange_memory(base, with),
            Inst::Cpuid => asm.fixed(&[0x0F, 0xA2]),
            Inst::Xgetbv => asm.fixed(&[0x0F, 0x01, 0xD0]),
            Inst::RepeatString(StringMove::Copy) => asm.fixed(&[0xF3, 0xA4]),
            Inst::RepeatString(StringMove::Fill) => asm.fixed(&[0xF3, 0xAA]),
            Inst::Halt => asm.fixed(&[0xF4]),
            Inst::CompareMemory {
                width,
                memory,
                against,
            } => asm.compare_memory(width, memory, against),
            Inst::LoadFrame { dst, slot } => asm.slot(0x8B, dst, slot.offset()),
            Inst::StoreFrame { src, slot } => asm.slot(0x89, src, slot.offset()),
            Inst::OpenFrame { slots } => asm.adjust_rsp(0xEC, frame_bytes(slots)),
            Inst::CloseFrame { slots } => asm.adjust_rsp(0xC4, frame_bytes(slots)),
            Inst::Alu { op, dst, src, bits } => {
                asm.alu_sized(alu_opcode(op), dst, src, bits);
            }
            Inst::AluImmediate {
                op,
                dst,
                immediate,
                bits,
            } => asm.alu_immediate(op, dst, immediate, bits),
            Inst::SetIf { condition, dst } => asm.set_if(condition_code(condition), dst),
            Inst::MoveIf {
                condition,
                dst,
                src,
            } => asm.move_if(condition_code(condition), dst, src),
            Inst::LoadDataAddress { dst, data } => {
                let rip = asm.lea_rip(dst);
                data_references.push((rip, data));
            }
            Inst::Call { target } => {
                let hole = asm.call();
                branches.push((hole, target));
            }
            Inst::CallRegister { target } => asm.call_register(target),
            Inst::Return => asm.fixed(&[0xC3]),
            Inst::Jump { condition, target } => {
                let hole = asm.branch(condition.map(condition_code));
                branches.push((hole, target));
            }
        }
    }
    positions.push(asm.here());

    for (hole, target) in branches {
        asm.patch(hole, positions[program.label_position(target)]);
    }

    let Encoding {
        bytes,
        offsets: raw_positions,
    } = asm.finish(base);
    let functions: Vec<_> = program
        .functions()
        .map(|(function, at)| (function, raw_positions[positions[at]]))
        .collect();
    let relocs = data_references
        .into_iter()
        .map(|(rip, data)| Reloc {
            // Measured from the instruction's own start: the next one may
            // have padding before it.
            offset: raw_positions[rip.step] + rip.at,
            data,
        })
        .collect();
    let runs = runs(program.lines(), &functions, |at| {
        raw_positions[positions[at]]
    });
    Code {
        bytes,
        relocs,
        functions,
        runs,
        data_alignment: program.constants().alignment(),
    }
}

/// Each run of instructions at one line, where `position` is the first
/// byte of an instruction. A run ends where a function starts.
fn runs(
    lines: &[faun_machine::ir::Line],
    functions: &[(faun_machine::ir::FunctionId, usize)],
    position: impl Fn(usize) -> usize,
) -> Vec<Run> {
    let mut runs: Vec<Run> = Vec::new();
    for (index, line) in lines.iter().enumerate() {
        let &Some(at) = line else { continue };
        let (from, to) = (position(index), position(index + 1));
        let starts = functions.binary_search_by_key(&from, |&(_, start)| start);
        match runs.last_mut() {
            Some(last) if last.to == from && last.at == at && starts.is_err() => last.to = to,
            _ if from < to => runs.push(Run { from, to, at }),
            _ => {}
        }
    }
    runs
}

/// The second opcode byte of a scalar operation, after `0F`.
fn float_opcode(operation: barb::float::Operation) -> u8 {
    use barb::float::Operation;
    match operation {
        Operation::Add => 0x58,
        Operation::Mul => 0x59,
        Operation::Sub => 0x5C,
        Operation::Div => 0x5E,
        Operation::Sqrt => 0x51,
        Operation::Fma | Operation::MulSub => unreachable!("a fused multiply-add is encoded alone"),
        Operation::ProductError => unreachable!("machine lowering splits a product's error"),
        Operation::Integral(_) => unreachable!("a rounding to an integer is encoded alone"),
    }
}

/// The immediate of `roundss` and `roundsd` for a rule: the rule in bits 0
/// and 1 rather than the control word's, and bit 3 to report no inexact
/// result.
const fn rounding_immediate(rounding: barb::float::Rounding) -> u8 {
    use barb::float::Rounding;
    8 | match rounding {
        Rounding::Even => 0,
        Rounding::Down => 1,
        Rounding::Up => 2,
        Rounding::Toward => 3,
    }
}

const fn frame_bytes(slots: u32) -> u32 {
    slots.checked_mul(8).expect("an x86 frame below 4 GiB")
}

const fn alu_opcode(op: Alu) -> u8 {
    match op {
        Alu::Add => 0x01,
        Alu::Subtract => 0x29,
        Alu::AddCarry => 0x11,
        Alu::SubtractBorrow => 0x19,
        Alu::And => 0x21,
        Alu::Or => 0x09,
        Alu::Xor => 0x31,
        Alu::Compare => 0x39,
        Alu::Test => 0x85,
    }
}

const fn condition_code(condition: Condition) -> u8 {
    match condition {
        Condition::Equal => 0x4,
        Condition::NotEqual => 0x5,
        Condition::Below => 0x2,
        Condition::NotBelow => 0x3,
        Condition::Sign => 0x8,
        Condition::NotSign => 0x9,
        Condition::Above => 0x7,
        Condition::NotAbove => 0x6,
    }
}

/// Every instruction but a jump has the same bytes wherever it lands.
///
/// A jump needs one or four bytes of displacement, depending on its reach,
/// and its reach is unknown until everything before it has a width.
enum RawInst {
    Fixed(Range),
    Jump {
        cc: Option<u8>,
        to: Option<usize>,
    },
    /// A call has no short form, so its width never has to be measured.
    Call {
        to: Option<usize>,
    },
}

impl RawInst {
    fn len(&self, width: BranchWidth) -> usize {
        match *self {
            Self::Fixed(bytes) => bytes.len(),
            Self::Call { .. } => 5,
            // The near forms are `EB cb` and `7x cb`. The far forms are
            // `E9 cd` and `0F 8x cd`.
            Self::Jump { cc: None, .. } if width.is_long() => 5,
            Self::Jump { cc: Some(_), .. } if width.is_long() => 6,
            Self::Jump { .. } => 2,
        }
    }
}

// A short conditional back edge and a straight-line body have fixed size.
// Keep the branch and its fallthrough address on the header's cache line.
// The six-step limit is a size heuristic. Padding longer copy and startup
// loops shifts unrelated code without a consistent throughput gain.
fn short_loops(insts: &[RawInst]) -> Vec<u8> {
    let mut lengths = vec![0; insts.len()];
    let mut start = 0;
    for (id, inst) in insts.iter().enumerate() {
        if let RawInst::Jump {
            cc: Some(_),
            to: Some(to),
        } = *inst
            && (start..id).contains(&to)
            && id - to < 6
        {
            let len = insts[to..=id]
                .iter()
                .map(|i| i.len(BranchWidth::Short))
                .sum::<usize>();
            if let Ok(len @ ..=32) = u8::try_from(len) {
                lengths[to] = len;
            }
        }
        if !matches!(inst, RawInst::Fixed(_)) {
            start = id + 1;
        }
    }
    lengths
}

fn pad(bytes: &mut Vec<u8>, end: usize) {
    const NOPS: [&[u8]; 8] = [
        &[0x90],
        &[0x66, 0x90],
        &[0x0f, 0x1f, 0],
        &[0x0f, 0x1f, 0x40, 0],
        &[0x0f, 0x1f, 0x44, 0, 0],
        &[0x66, 0x0f, 0x1f, 0x44, 0, 0],
        &[0x0f, 0x1f, 0x80, 0, 0, 0, 0],
        &[0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0],
    ];
    while bytes.len() < end {
        bytes.extend_from_slice(NOPS[(end - bytes.len()).min(NOPS.len()) - 1]);
    }
}

#[derive(Default)]
struct RawEncoder {
    insts: Vec<RawInst>,
    pool: Vec<u8>,
    open: Option<usize>,
}

struct Encoding {
    bytes: Vec<u8>,
    offsets: Vec<usize>,
}

/// A step that addresses data relative to RIP, and how far into it the
/// displacement is.
#[derive(Clone, Copy)]
struct RipOperand {
    step: usize,
    at: usize,
}

impl RawEncoder {
    fn close(&mut self) {
        if let Some(start) = self.open.take()
            && self.pool.len() > start
        {
            self.insts
                .push(RawInst::Fixed(Range::of(start, self.pool.len() - start)));
        }
    }

    /// Every method below starts with this call, so each one is one step.
    fn step(&mut self) {
        self.close();
        self.open = Some(self.pool.len());
    }

    /// Every jump starts near, and any that does not reach is widened.
    ///
    /// The widths are then measured again. A jump only ever widens, so this
    /// settles.
    fn finish(mut self, base: usize) -> Encoding {
        self.close();
        let layout = self.settle_widths(base);
        let at = layout.offsets();
        let mut bytes = Vec::with_capacity(at.last().copied().unwrap_or(0));
        for (id, inst) in self.insts.iter().enumerate() {
            pad(&mut bytes, at[id]);
            match *inst {
                RawInst::Fixed(span) => bytes.extend_from_slice(&self.pool[span.range()]),
                RawInst::Call { to } => {
                    let to = to.expect("every call is aimed");
                    let from = at[id] + 5;
                    let step = i64::try_from(at[to]).expect("a reachable offset")
                        - i64::try_from(from).expect("a reachable offset");
                    let step = i32::try_from(step).expect("a call within 2 GiB");
                    bytes.push(0xE8);
                    bytes.extend_from_slice(&step.to_le_bytes());
                }
                RawInst::Jump { cc, to } => {
                    let to = to.expect("every jump is aimed");
                    let width = layout.width(id);
                    let from = at[id] + inst.len(width);
                    let step = i64::try_from(at[to]).expect("a reachable offset")
                        - i64::try_from(from).expect("a reachable offset");
                    encode_jump(&mut bytes, cc, width, step);
                }
            }
        }
        Encoding {
            bytes,
            offsets: layout.into_offsets(),
        }
    }

    fn settle_widths(&self, base: usize) -> Layout {
        let loops = short_loops(&self.insts);
        let align = |id: usize, offset: usize| {
            let remaining = 64 - base.wrapping_add(offset) % 64;
            if remaining <= usize::from(loops[id]) {
                offset + remaining
            } else {
                offset
            }
        };
        let len = |id: usize, width| self.insts[id].len(width);
        code::settle_aligned(self.insts.len(), align, len, |at, id| {
            let RawInst::Jump { to, .. } = self.insts[id] else {
                return false;
            };
            let to = to.expect("every jump is aimed");
            let from = at[id] + self.insts[id].len(BranchWidth::Short);
            let step = i64::try_from(at[to]).expect("a reachable offset")
                - i64::try_from(from).expect("a reachable offset");
            i8::try_from(step).is_err()
        })
    }

    /// This is the shortest zeroing, and it clears all 64 bits.
    ///
    /// It does so although it names the 32-bit half of the register.
    fn xor_self(&mut self, dst: Reg) {
        self.step();
        self.rex(RegisterWidth::Low32, Some(dst), dst);
        self.emit(&[0x31, modrm(dst, dst)]);
    }

    /// The form is one byte shorter when one of the registers is `rax`.
    fn exchange(&mut self, left: Reg, right: Reg) {
        self.step();
        let (left, right) = if right == Reg::Rax {
            (right, left)
        } else {
            (left, right)
        };
        if left == Reg::Rax {
            self.rex(RegisterWidth::Word, None, right);
            self.emit(&[0x90 | right.low()]);
        } else {
            self.rex(RegisterWidth::Word, Some(left), right);
            self.emit(&[0x87, modrm(left, right)]);
        }
    }

    fn mov_reg(&mut self, dst: Reg, src: Reg, width: RegisterWidth) {
        self.step();
        match (dst.is_xmm(), src.is_xmm()) {
            (false, false) => {
                self.rex(width, Some(src), dst);
                self.emit(&[0x89, modrm(src, dst)]);
            }
            (true, false) => {
                self.emit(&[0x66]);
                self.rex(width, Some(dst), src);
                self.emit(&[0x0F, 0x6E, modrm(dst, src)]);
            }
            (false, true) => {
                self.emit(&[0x66]);
                self.rex(width, Some(src), dst);
                self.emit(&[0x0F, 0x7E, modrm(src, dst)]);
            }
            (true, true) => {
                if src != dst {
                    self.rex(RegisterWidth::Low32, Some(dst), src);
                    self.emit(&[0x0F, 0x28, modrm(dst, src)]);
                }
                if width == RegisterWidth::Low32 {
                    // This truncates without a general-purpose scratch
                    // register, even for a copy to itself.
                    for extension in [6, 2] {
                        self.emit(&[0x66]);
                        self.rex(RegisterWidth::Low32, None, dst);
                        self.emit(&[0x0F, 0x73, 0xC0 | (extension << 3) | dst.low(), 32]);
                    }
                }
            }
        }
    }

    /// A pushed byte sign-extends to a full 64-bit stack slot.
    fn fixed(&mut self, bytes: &[u8]) {
        self.step();
        self.emit(bytes);
    }

    fn push_reg(&mut self, src: Reg) {
        self.step();
        self.rex(RegisterWidth::Low32, None, src);
        self.emit(&[0x50 + src.low()]);
    }

    /// The encoding is `FF /2`.
    fn call_register(&mut self, target: Reg) {
        self.step();
        self.rex(RegisterWidth::Low32, None, target);
        self.emit(&[0xFF, 0xD0 | target.low()]);
    }

    fn pop(&mut self, dst: Reg) {
        self.step();
        self.rex(RegisterWidth::Low32, None, dst);
        self.emit(&[0x58 + dst.low()]);
    }

    /// The move zero-extends to 64 bits.
    fn mov_imm32(&mut self, dst: Reg, value: u32) {
        self.step();
        self.rex(RegisterWidth::Low32, None, dst);
        self.emit(&[0xB8 + dst.low()]);
        self.emit(&value.to_le_bytes());
    }

    /// The move sign-extends to 64 bits, for negative constants.
    fn mov_sext_imm32(&mut self, dst: Reg, value: i32) {
        self.step();
        // ModRM.reg holds the opcode extension /0, not a register.
        self.rex(RegisterWidth::Word, None, dst);
        self.emit(&[0xC7, modrm(Reg::Rax, dst)]);
        self.emit(&value.to_le_bytes());
    }

    /// This is the only form that carries a full 64-bit value.
    fn mov_imm64(&mut self, dst: Reg, value: u64) {
        self.step();
        self.emit(&[0x48 | u8::from(dst.is_extended()), 0xB8 + dst.low()]);
        self.emit(&value.to_le_bytes());
    }

    fn load_word(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.step();
        if dst.is_xmm() {
            self.emit(&[0xF3]);
            self.emit_memory_narrow(&[0x0F, 0x7E], dst, base, disp);
        } else {
            self.emit_memory(&[0x8B], dst, base, disp);
        }
    }

    fn store_word(&mut self, src: Reg, base: Reg, disp: i32) {
        self.step();
        if src.is_xmm() {
            self.emit(&[0x66]);
            self.emit_memory_narrow(&[0x0F, 0xD6], src, base, disp);
        } else {
            self.emit_memory(&[0x89], src, base, disp);
        }
    }

    fn load_indexed(&mut self, width: MemoryWidth, dst: Reg, address: IndexedAddress, disp: i32) {
        self.step();
        match width {
            MemoryWidth::Byte => {
                self.emit_indexed(&[0x0F, 0xB6], RegisterWidth::Word, dst, address, disp);
            }
            MemoryWidth::Bits16 => {
                self.emit_indexed(&[0x0F, 0xB7], RegisterWidth::Word, dst, address, disp);
            }
            MemoryWidth::Bits32 if dst.is_xmm() => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x0F, 0x6E], RegisterWidth::Low32, dst, address, disp);
            }
            MemoryWidth::Bits32 => {
                self.emit_indexed(&[0x8B], RegisterWidth::Low32, dst, address, disp);
            }
            MemoryWidth::Word if dst.is_xmm() => {
                self.emit(&[0xF3]);
                self.emit_indexed(&[0x0F, 0x7E], RegisterWidth::Low32, dst, address, disp);
            }
            MemoryWidth::Word => {
                self.emit_indexed(&[0x8B], RegisterWidth::Word, dst, address, disp);
            }
        }
    }

    /// A byte store always takes a `REX` prefix.
    ///
    /// Without one, `sil` and `dil` would be read as `dh` and `bh`.
    fn store_indexed(&mut self, width: MemoryWidth, src: Reg, address: IndexedAddress, disp: i32) {
        self.step();
        match width {
            MemoryWidth::Byte => {
                self.emit_indexed(&[0x88], RegisterWidth::Word, src, address, disp);
            }
            MemoryWidth::Bits16 => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x89], RegisterWidth::Low32, src, address, disp);
            }
            MemoryWidth::Bits32 if src.is_xmm() => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x0F, 0x7E], RegisterWidth::Low32, src, address, disp);
            }
            MemoryWidth::Bits32 => {
                self.emit_indexed(&[0x89], RegisterWidth::Low32, src, address, disp);
            }
            MemoryWidth::Word if src.is_xmm() => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x0F, 0xD6], RegisterWidth::Low32, src, address, disp);
            }
            MemoryWidth::Word => {
                self.emit_indexed(&[0x89], RegisterWidth::Word, src, address, disp);
            }
        }
    }

    /// The immediate takes as many bytes as are stored, but at most four.
    fn store_immediate(&mut self, width: MemoryWidth, address: Address, disp: i32, immediate: i32) {
        let Address { base, index, scale } = address;
        self.step();
        if width == MemoryWidth::Bits16 {
            self.emit(&[0x66]);
        }
        let ImmediateStore {
            opcode,
            width: register_width,
            bytes,
        } = ImmediateStore::for_width(width);
        // The register field holds the opcode extension /0, not a register.
        if let Some(index) = index {
            self.emit_indexed(
                &[opcode],
                register_width,
                Reg::Rax,
                IndexedAddress { base, index, scale },
                disp,
            );
        } else {
            self.rex(register_width, None, base);
            self.emit_address(&[opcode], Reg::Rax, base, disp);
        }
        self.emit(&immediate.to_le_bytes()[..bytes]);
    }

    fn emit_indexed(
        &mut self,
        opcode: &[u8],
        width: RegisterWidth,
        reg: Reg,
        address: IndexedAddress,
        disp: i32,
    ) {
        let IndexedAddress { base, index, scale } = address;
        debug_assert!(scale <= 3, "a scaled index multiplies by eight at most");
        let rex = (u8::from(width == RegisterWidth::Word) << 3)
            | (u8::from(reg.is_extended()) << 2)
            | (u8::from(index.is_extended()) << 1)
            | u8::from(base.is_extended());
        if rex != 0 {
            self.emit(&[0x40 | rex]);
        }
        self.emit(opcode);
        self.indexed_operand(reg, address, disp);
    }

    fn indexed_operand(&mut self, reg: Reg, address: IndexedAddress, disp: i32) {
        let IndexedAddress { base, index, scale } = address;
        // A base of `rbp` or `r13` has no form without a displacement.
        let bytes = disp.to_le_bytes();
        let (mode, displacement) = if disp == 0 && base.low() != 5 {
            (0b00, &bytes[..0])
        } else if i8::try_from(disp).is_ok() {
            (0b01, &bytes[..1])
        } else {
            (0b10, &bytes[..])
        };
        self.emit(&[
            (mode << 6) | (reg.low() << 3) | 0b100,
            (scale << 6) | (index.low() << 3) | base.low(),
        ]);
        self.emit(displacement);
    }

    fn load_byte(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit_memory(&[0x0F, 0xB6], dst, base, disp);
    }

    fn store_byte(&mut self, src: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit_memory(&[0x88], src, base, disp);
    }

    fn load_bits16(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit_memory(&[0x0F, 0xB7], dst, base, disp);
    }

    /// The operand-size prefix selects the low two bytes.
    fn store_bits16(&mut self, src: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit(&[0x66]);
        self.emit_memory_narrow(&[0x89], src, base, disp);
    }

    /// A 32-bit move zero-extends what it writes.
    fn load_bits32(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.step();
        if dst.is_xmm() {
            self.emit(&[0x66]);
            self.emit_memory_narrow(&[0x0F, 0x6E], dst, base, disp);
        } else {
            self.emit_memory_narrow(&[0x8B], dst, base, disp);
        }
    }

    fn store_bits32(&mut self, src: Reg, base: Reg, disp: i32) {
        self.step();
        if src.is_xmm() {
            self.emit(&[0x66]);
            self.emit_memory_narrow(&[0x0F, 0x7E], src, base, disp);
        } else {
            self.emit_memory_narrow(&[0x89], src, base, disp);
        }
    }

    fn emit_memory(&mut self, opcode: &[u8], reg: Reg, base: Reg, disp: i32) {
        self.rex(RegisterWidth::Word, Some(reg), base);
        self.emit_address(opcode, reg, base, disp);
    }

    fn emit_memory_narrow(&mut self, opcode: &[u8], reg: Reg, base: Reg, disp: i32) {
        self.rex(RegisterWidth::Low32, Some(reg), base);
        self.emit_address(opcode, reg, base, disp);
    }

    fn compare_memory(&mut self, width: MemoryWidth, memory: Memory, against: Against) {
        self.step();
        if width == MemoryWidth::Bits16 {
            self.emit(&[0x66]);
        }
        let wide = u8::from(width != MemoryWidth::Byte);
        let (opcode, reg) = match against {
            Against::Left(reg) => (0x3A | wide, reg),
            Against::Right(reg) => (0x38 | wide, reg),
            // The register field is the opcode extension /7.
            Against::Immediate(immediate) => {
                let short = wide == 1 && i8::try_from(immediate).is_ok();
                (0x80 | wide | (u8::from(short) << 1), Reg::Rdi)
            }
        };
        // Without a prefix `sil` and the byte registers like it name others.
        let named_byte = wide == 0 && !matches!(against, Against::Immediate(_));
        let prefix = if width == MemoryWidth::Word || named_byte {
            RegisterWidth::Word
        } else {
            RegisterWidth::Low32
        };
        self.memory_operand(opcode, prefix, reg, memory);
        if let Against::Immediate(immediate) = against {
            let bytes = if opcode == 0x81 { 4 } else { 1 };
            self.emit(&immediate.to_le_bytes()[..bytes]);
        }
    }

    fn memory_operand(&mut self, opcode: u8, width: RegisterWidth, reg: Reg, memory: Memory) {
        let (base, index, scale, displacement) = match memory {
            Memory::At(address, displacement) => {
                (address.base, address.index, address.scale, displacement)
            }
            Memory::Frame(slot) => {
                let offset = i32::try_from(slot.offset()).expect("a checked frame");
                (Reg::Rsp, None, 0, offset)
            }
        };
        if let Some(index) = index {
            let address = IndexedAddress { base, index, scale };
            self.emit_indexed(&[opcode], width, reg, address, displacement);
        } else {
            self.rex(width, Some(reg), base);
            self.emit_address(&[opcode], reg, base, displacement);
        }
    }

    fn emit_address(&mut self, opcode: &[u8], reg: Reg, base: Reg, disp: i32) {
        self.emit(opcode);
        // mod=00 with low register 5 means RIP-relative. RBP and R13
        // therefore need an explicit displacement even when it is zero.
        let bytes = disp.to_le_bytes();
        let (mode, displacement) = if disp == 0 && base.low() != 5 {
            (0, &bytes[..0])
        } else if i8::try_from(disp).is_ok() {
            (0x40, &bytes[..1])
        } else {
            (0x80, &bytes[..])
        };
        self.emit(&[mode | (reg.low() << 3) | base.low()]);
        if base.low() == 4 {
            // RSP and R12 require a SIB byte with no index.
            self.emit(&[0x24]);
        }
        self.emit(displacement);
    }

    fn narrow(&mut self, dst: Reg, bits: u16) {
        self.step();
        match Narrowing::of(bits) {
            Narrowing::Clear => {
                self.rex(RegisterWidth::Low32, Some(dst), dst);
                self.emit(&[0x31, modrm(dst, dst)]);
            }
            Narrowing::ZeroExtendByte => {
                self.rex_byte(Some(dst), dst);
                self.emit(&[0x0F, 0xB6, modrm(dst, dst)]);
            }
            Narrowing::ZeroExtend16 => {
                self.rex(RegisterWidth::Low32, Some(dst), dst);
                self.emit(&[0x0F, 0xB7, modrm(dst, dst)]);
            }
            Narrowing::MoveLow32 => {
                self.rex(RegisterWidth::Low32, Some(dst), dst);
                self.emit(&[0x89, modrm(dst, dst)]);
            }
            Narrowing::Nothing => {}
            Narrowing::And(mask) => {
                if let Ok(short) = i8::try_from(mask) {
                    self.rex(RegisterWidth::Low32, None, dst);
                    self.emit(&[0x83, 0xE0 | dst.low(), short.cast_unsigned()]);
                    return;
                }
                if dst == Reg::Rax {
                    self.emit(&[0x25]);
                } else {
                    self.rex(RegisterWidth::Low32, None, dst);
                    self.emit(&[0x81, 0xE0 | dst.low()]);
                }
                self.emit(&mask.to_le_bytes());
            }
            Narrowing::Shifts(by) => {
                self.emit_shift(ShiftDirection::Left, dst, by, 64);
                self.emit_shift(ShiftDirection::Right, dst, by, 64);
            }
        }
    }

    fn shift(&mut self, direction: ShiftDirection, dst: Reg, by: u8, bits: u16) {
        self.step();
        self.emit_shift(direction, dst, by, bits);
    }

    /// This opens no step of its own, so that a pair of shifts can be one step.
    ///
    /// A shift by one place has a form of its own that carries no count.
    fn emit_shift(&mut self, direction: ShiftDirection, dst: Reg, by: u8, bits: u16) {
        let extension = match direction {
            ShiftDirection::Left => 4,
            ShiftDirection::Right => 5,
        };
        self.rex(RegisterWidth::of(bits), None, dst);
        let operand = 0xC0 | (extension << 3) | dst.low();
        if by == 1 {
            self.emit(&[0xD1, operand]);
        } else {
            self.emit(&[0xC1, operand, by]);
        }
    }

    /// The shift is at a word's width, so a count up to that width is used
    /// as it is.
    fn shift_by_count(&mut self, direction: ShiftDirection, dst: Reg) {
        self.step();
        let extension = match direction {
            ShiftDirection::Left => 4,
            ShiftDirection::Right => 5,
        };
        self.rex(RegisterWidth::Word, None, dst);
        self.emit(&[0xD3, 0xC0 | (extension << 3) | dst.low()]);
    }

    fn shift_anywhere(&mut self, direction: ShiftDirection, dst: Reg, src: Reg, count: Reg) {
        self.step();
        let prefix = match direction {
            ShiftDirection::Left => 0x01,
            ShiftDirection::Right => 0x03,
        };
        let r = u8::from(!dst.is_extended()) << 7;
        let b = u8::from(!src.is_extended()) << 5;
        let vvvv = (!u8::from(count) & 0xF) << 3;
        self.emit(&[
            0xC4,
            r | 0x40 | b | 0x02,
            0x80 | vvvv | prefix,
            0xF7,
            modrm(dst, src),
        ]);
    }

    fn rorx(&mut self, dst: Reg, src: Reg, bits: u16, by: u8) {
        // RORX has a separate destination. ROL is shorter in place.
        let right = by.wrapping_neg();
        let r = u8::from(!dst.is_extended()) << 7;
        let b = u8::from(!src.is_extended()) << 5;
        let w = u8::from(bits == 64) << 7;
        self.emit(&[
            0xc4,
            r | b | 0x43,
            w | 0x7b,
            0xf0,
            modrm(dst, src),
            right & if bits == 64 { 63 } else { 31 },
        ]);
    }

    fn rotate_left(&mut self, dst: Reg, src: Reg, bits: u16, by: Option<u8>) {
        self.step();
        if dst != src {
            self.rorx(
                dst,
                src,
                bits,
                by.expect("a separate destination needs a constant"),
            );
            return;
        }
        if bits == 16 {
            self.emit(&[0x66]);
        }
        if bits == 8 {
            self.rex_byte(None, dst);
        } else {
            self.rex(RegisterWidth::of(bits), None, dst);
        }
        let opcode = match by {
            Some(1) => 0xD0,
            Some(_) => 0xC0,
            None => 0xD2,
        };
        self.emit(&[opcode + u8::from(bits != 8), 0xC0 | dst.low()]);
        if let Some(count) = by
            && count != 1
        {
            self.emit(&[count]);
        }
    }

    fn bit_scan(&mut self, direction: ScanDirection, dst: Reg, src: Reg, width: RegisterWidth) {
        self.step();
        self.rex(width, Some(dst), src);
        let opcode = match direction {
            ScanDirection::Forward => 0xBC,
            ScanDirection::Reverse => 0xBD,
        };
        self.emit(&[0x0F, opcode, modrm(dst, src)]);
    }

    /// The mandatory prefix of `popcnt` comes before any `REX` prefix.
    fn pop_count(&mut self, dst: Reg, src: Reg, width: RegisterWidth) {
        self.step();
        self.emit(&[0xF3]);
        self.rex(width, Some(dst), src);
        self.emit(&[0x0F, 0xB8, modrm(dst, src)]);
    }

    fn swap_bytes(&mut self, dst: Reg, width: RegisterWidth) {
        self.step();
        self.rex(width, None, dst);
        self.emit(&[0x0F, 0xC8 | dst.low()]);
    }

    /// This form keeps the low 64 bits and leaves every other register alone.
    fn multiply(&mut self, dst: Reg, src: Reg) {
        self.step();
        self.rex(RegisterWidth::Word, Some(dst), src);
        self.emit(&[0x0F, 0xAF, 0xC0 | (dst.low() << 3) | src.low()]);
    }

    fn multiply_immediate(&mut self, dst: Reg, src: Reg, immediate: i32, bits: u16) {
        self.step();
        self.rex(RegisterWidth::of(bits), Some(dst), src);
        if let Ok(immediate) = i8::try_from(immediate) {
            self.emit(&[0x6B, modrm(dst, src), immediate.cast_unsigned()]);
        } else {
            self.emit(&[0x69, modrm(dst, src)]);
            self.emit(&immediate.to_le_bytes());
        }
    }

    /// In a scaled-index byte, an index with `rsp`'s number means no index.
    fn add3(
        &mut self,
        width: RegisterWidth,
        dst: Reg,
        (base, index): (Reg, Option<Reg>),
        plus: i32,
    ) {
        self.step();
        let index_extended = index.is_some_and(Reg::is_extended);
        let rex = (u8::from(width == RegisterWidth::Word) << 3)
            | (u8::from(dst.is_extended()) << 2)
            | (u8::from(index_extended) << 1)
            | u8::from(base.is_extended());
        if rex != 0 {
            self.emit(&[0x40 | rex]);
        }
        // A base of `rbp` or `r13` has no form without a displacement.
        let (mode, displacement) = match i8::try_from(plus) {
            Ok(0) if base.low() != 5 => (0b00, Vec::new()),
            Ok(small) => (0b01, vec![small.cast_unsigned()]),
            Err(_) => (0b10, plus.to_le_bytes().to_vec()),
        };
        match index {
            // A base alone goes in the ModRM byte, except `rsp` or `r12`,
            // whose number there means that a SIB byte follows.
            None if base.low() != 0b100 => {
                self.emit(&[0x8D, (mode << 6) | (dst.low() << 3) | base.low()]);
            }
            _ => {
                let index_low = index.map_or(0b100, Reg::low);
                let sib = (index_low << 3) | base.low();
                self.emit(&[0x8D, (mode << 6) | (dst.low() << 3) | 0b100, sib]);
            }
        }
        self.emit(&displacement);
    }

    fn scale(&mut self, dst: Reg, src: Reg, times: u8, plus: i32, bits: u16) {
        self.step();
        let factor = match times {
            3 => 1,
            5 => 2,
            9 => 3,
            _ => panic!("no scaled index multiplies by {times}"),
        };
        let extended = u8::from(src.is_extended());
        let rex = (u8::from(bits > 32) << 3)
            | (u8::from(dst.is_extended()) << 2)
            | (extended << 1)
            | extended;
        if rex != 0 {
            self.emit(&[0x40 | rex]);
        }
        // A base of `rbp` or `r13` has no form without a displacement.
        let (mode, displacement) = match i8::try_from(plus) {
            Ok(0) if src.low() != 5 => (0b00, Vec::new()),
            Ok(small) => (0b01, vec![small.cast_unsigned()]),
            Err(_) => (0b10, plus.to_le_bytes().to_vec()),
        };
        let sib = (factor << 6) | (src.low() << 3) | src.low();
        self.emit(&[0x8D, (mode << 6) | (dst.low() << 3) | 0b100, sib]);
        self.emit(&displacement);
    }

    // Scalar AVX inherits bits above the result from the left input,
    // including the zero padding in a binary32 word. The last operand is a
    // register, given as `base`, or is in memory. Only a high `index` or
    // `base` needs the three-byte prefix, which holds them inverted as
    // VEX.X and VEX.B.
    fn vex_float(&mut self, dst: Reg, left: Reg, index: Option<Reg>, base: Option<Reg>, pp: u8) {
        let high = |reg: Option<Reg>| reg.is_some_and(Reg::is_extended);
        let r = u8::from(!dst.is_extended()) << 7;
        let prefix = ((!u8::from(left) & 15) << 3) | pp;
        if high(index) || high(base) {
            let rm = (u8::from(!high(index)) << 6) | (u8::from(!high(base)) << 5);
            self.emit(&[0xc4, r | rm | 1, prefix]);
        } else {
            self.emit(&[0xc5, r | prefix]);
        }
    }

    fn float_constant(&mut self, float: barb::float::Float, dst: Reg, left: Reg) -> RipOperand {
        let wide = float.format == barb::float::Format::Binary64;
        let opcode = float_opcode(float.operation);
        if dst == left {
            return self.rip_operand(&[if wide { 0xf2 } else { 0xf3 }], opcode, dst);
        }
        self.step();
        let start = self.pool.len();
        self.vex_float(dst, left, None, None, if wide { 3 } else { 2 });
        self.emit(&[opcode, (dst.low() << 3) | 5]);
        self.displacement(start)
    }

    /// A legacy instruction at 32-bit width whose last operand is at
    /// `address`.
    fn emit_at(&mut self, opcode: &[u8], reg: Reg, address: Address, disp: i32) {
        let Address { base, index, scale } = address;
        match index {
            Some(index) => {
                let address = IndexedAddress { base, index, scale };
                self.emit_indexed(opcode, RegisterWidth::Low32, reg, address, disp);
            }
            None => self.emit_memory_narrow(opcode, reg, base, disp),
        }
    }

    /// The legacy form computes into its left operand, and any other result
    /// takes the VEX form.
    fn float_load(
        &mut self,
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        address: Address,
        disp: i32,
    ) {
        use barb::float::{Format, Operation};
        self.step();
        let wide = float.format == Format::Binary64;
        let opcode = float_opcode(float.operation);
        if dst == left {
            if !wide && float.operation == Operation::Sqrt {
                self.clear(dst);
            }
            self.emit(&[if wide { 0xF2 } else { 0xF3 }]);
            self.emit_at(&[0x0F, opcode], dst, address, disp);
            return;
        }
        let Address { base, index, scale } = address;
        self.vex_float(dst, left, index, Some(base), if wide { 3 } else { 2 });
        match index {
            Some(index) => {
                self.emit(&[opcode]);
                self.indexed_operand(dst, IndexedAddress { base, index, scale }, disp);
            }
            None => self.emit_address(&[opcode], dst, base, disp),
        }
    }

    /// `pxor` of a register with itself. `sqrtss` and `roundss` do not
    /// change destination bits 32..127, which must not leak into a later
    /// word spill or integer bit observation.
    fn clear(&mut self, dst: Reg) {
        self.emit(&[0x66]);
        self.rex(RegisterWidth::Low32, Some(dst), dst);
        self.emit(&[0x0F, 0xEF, modrm(dst, dst)]);
    }

    /// `roundss` or `roundsd`: 66 0F 3A 0A or 0B /r ib.
    fn integral(&mut self, rounding: barb::float::Rounding, wide: bool, dst: Reg, source: Reg) {
        self.emit(&[0x66]);
        self.rex(RegisterWidth::Low32, Some(dst), source);
        self.emit(&[
            0x0F,
            0x3A,
            if wide { 0x0B } else { 0x0A },
            modrm(dst, source),
            rounding_immediate(rounding),
        ]);
    }

    /// Every value has a canonical low 64-bit word, including zero above
    /// binary32 bits.
    fn float(&mut self, float: barb::float::Float, dst: Reg, left: Reg, right: Option<Reg>) {
        use barb::float::{Format, Operation};
        self.step();
        let wide = float.format == Format::Binary64;
        if let (Operation::Fma | Operation::MulSub, Some(right)) = (float.operation, right) {
            // `vfmadd231sd` or `ss`: VEX.LIG.66.0F38.W1 or W0 B9, which
            // adds the product of the second and third operands to the
            // first, or `vfmsub231` (BB), which subtracts the first from
            // it. Each VEX register bit is inverted.
            let opcode = if float.operation == Operation::Fma {
                0xB9
            } else {
                0xBB
            };
            let inverted = |reg: Reg| u8::from(!reg.is_extended());
            let number = u8::from(left) & 15;
            self.emit(&[
                0xC4,
                (inverted(dst) << 7) | (1 << 6) | (inverted(right) << 5) | 0b00010,
                (u8::from(wide) << 7) | ((!number & 15) << 3) | 0b01,
                opcode,
                modrm(dst, right),
            ]);
            return;
        }
        if let Some(right) = right
            && dst != left
        {
            self.vex_float(dst, left, None, Some(right), if wide { 3 } else { 2 });
            self.emit(&[float_opcode(float.operation), modrm(dst, right)]);
            return;
        }
        if !wide && float.operation.arity() == 1 && dst != left {
            self.clear(dst);
        }
        if let Operation::Integral(rounding) = float.operation {
            self.integral(rounding, wide, dst, left);
            return;
        }
        let opcode = float_opcode(float.operation);
        let source = right.unwrap_or(left);
        self.emit(&[if wide { 0xF2 } else { 0xF3 }]);
        self.rex(RegisterWidth::Low32, Some(dst), source);
        self.emit(&[0x0F, opcode, modrm(dst, source)]);
    }

    /// `mul rcx` computes the unsigned product of RAX and RCX, with the high
    /// half in RDX.
    fn multiply_wide(&mut self) {
        self.step();
        self.emit(&[0x48, 0xF7, 0xE1]);
    }

    /// The unsigned quotient goes in (E)AX and the remainder in (E)DX.
    fn divide(&mut self, divisor: Reg, width: RegisterWidth) {
        self.step();
        self.rex(width, None, divisor);
        self.emit(&[0xF7, 0xF0 | divisor.low()]);
    }

    /// `mulx dst, dst, src`: where both destinations are one register, it
    /// receives the high word.
    fn high_product(&mut self, dst: Reg, src: Reg) {
        self.step();
        let r = u8::from(!dst.is_extended()) << 7;
        let b = u8::from(!src.is_extended()) << 5;
        let vvvv = (!u8::from(dst) & 0xF) << 3;
        self.emit(&[
            0xC4,
            r | 0x40 | b | 0x02,
            0x80 | vvvv | 0x03,
            0xF6,
            modrm(dst, src),
        ]);
    }

    /// The opcode is `0x8B` to load from a stack slot or `0x89` to store to
    /// one; an `rm` of 100 means a SIB byte follows, and 0x24 is rsp as the
    /// base with no index.
    fn slot(&mut self, opcode: u8, reg: Reg, disp: u32) {
        self.step();
        let mode = match disp {
            0 => 0x00,
            1..=0x7F => 0x40,
            _ => 0x80,
        };
        if reg.is_xmm() {
            self.emit(&[if opcode == 0x8B { 0xF3 } else { 0x66 }]);
            self.rex(RegisterWidth::Low32, Some(reg), Reg::Rsp);
            self.emit(&[0x0F, if opcode == 0x8B { 0x7E } else { 0xD6 }]);
        } else {
            self.emit(&[0x48 | (u8::from(reg.is_extended()) << 2), opcode]);
        }
        self.emit(&[mode | (reg.low() << 3) | 4, 0x24]);
        match mode {
            0x00 => {}
            0x40 => self.emit(&[disp.to_le_bytes()[0]]),
            _ => self.emit(&disp.to_le_bytes()),
        }
    }

    /// The 8- and 16-bit forms write only part of the register, so they are
    /// not used; the 32-bit form zero-extends into all of it, so no bits are
    /// set above the result, and it is shorter than the 64-bit form.
    fn alu_sized(&mut self, opcode: u8, dst: Reg, src: Reg, bits: u16) {
        self.step();
        self.rex(RegisterWidth::of(bits), Some(src), dst);
        self.emit(&[opcode, modrm(src, dst)]);
    }

    fn alu_immediate(&mut self, op: Alu, dst: Reg, immediate: i32, bits: u16) {
        self.step();
        let extension = match op {
            Alu::Add => 0,
            Alu::Subtract => 5,
            Alu::AddCarry => 2,
            Alu::SubtractBorrow => 3,
            Alu::And => 4,
            Alu::Or => 1,
            Alu::Xor => 6,
            Alu::Compare => 7,
            Alu::Test => panic!("no immediate form requested for {op:?}"),
        };
        self.rex(RegisterWidth::of(bits), None, dst);
        let operand = 0xC0 | (extension << 3) | dst.low();
        if let Ok(immediate) = i8::try_from(immediate) {
            self.emit(&[0x83, operand, immediate.cast_unsigned()]);
        } else {
            self.emit(&[0x81, operand]);
            self.emit(&immediate.to_le_bytes());
        }
    }

    fn set_if(&mut self, cc: u8, dst: Reg) {
        self.step();
        self.rex_byte(None, dst);
        self.emit(&[0x0F, 0x90 | cc, 0xC0 | dst.low()]);
        self.rex_byte(Some(dst), dst);
        self.emit(&[0x0F, 0xB6, modrm(dst, dst)]);
    }

    fn move_if(&mut self, cc: u8, dst: Reg, src: Reg) {
        self.step();
        self.rex(RegisterWidth::Word, Some(dst), src);
        self.emit(&[0x0F, 0x40 | cc, modrm(dst, src)]);
    }

    /// The layout fills the displacement, not [`RawEncoder::patch`], so the
    /// caller keeps the returned step.
    fn lea_rip(&mut self, dst: Reg) -> RipOperand {
        self.step();
        let start = self.pool.len();
        // Without `REX.W` the address truncates to 32 bits, which ASLR makes
        // fatal.
        self.rex(RegisterWidth::Word, Some(dst), Reg::Rax);
        self.emit(&[0x8D, (dst.low() << 3) | 5]);
        self.displacement(start)
    }

    /// `mov dst, fs:[displacement]`.
    fn load_thread(&mut self, dst: Reg, displacement: i32) {
        self.step();
        self.emit(&[0x64]);
        self.rex(RegisterWidth::Word, Some(dst), Reg::Rax);
        self.emit(&[0x8B, (dst.low() << 3) | 4, 0x25]);
        self.emit(&displacement.to_le_bytes());
    }

    /// `xchg [base], with`, which the processor locks without a prefix.
    fn exchange_memory(&mut self, base: Reg, with: Reg) {
        assert!(
            !matches!(base.low(), 4 | 5),
            "a base without a displacement"
        );
        self.step();
        self.rex(RegisterWidth::Word, Some(with), base);
        self.emit(&[0x87, (with.low() << 3) | base.low()]);
    }

    /// An SSE instruction `0F opcode` reading a RIP-relative address into
    /// `reg`, after its mandatory prefix.
    fn rip_operand(&mut self, prefix: &[u8], opcode: u8, reg: Reg) -> RipOperand {
        self.step();
        let start = self.pool.len();
        self.emit(prefix);
        self.rex(RegisterWidth::Low32, Some(reg), Reg::Rax);
        self.emit(&[0x0F, opcode, (reg.low() << 3) | 5]);
        self.displacement(start)
    }

    /// Ends the step begun at `start` with a RIP-relative displacement for
    /// the linker to fill in, and says where it is.
    fn displacement(&mut self, start: usize) -> RipOperand {
        let at = self.pool.len() - start;
        self.emit(&[0; 4]);
        RipOperand {
            step: self.insts.len(),
            at,
        }
    }

    fn positive(&mut self, format: barb::float::Format, dst: Reg) {
        // Ordered x <= 0 clears either zero, leaving NaNs untouched.
        let tmp = Reg::Xmm10;
        let pp = 4 | u8::from(format.bits() == 64);
        self.vex_float(tmp, tmp, None, Some(tmp), 4);
        self.emit(&[0x57, modrm(tmp, tmp)]);
        self.vex_float(tmp, dst, None, Some(tmp), pp);
        self.emit(&[0xc2, modrm(tmp, tmp), 2]);
        self.vex_float(dst, tmp, None, Some(dst), pp);
        self.emit(&[0x55, modrm(dst, dst)]);
    }

    fn packed(&mut self, op: super::machine::Packed, dst: Reg, src: Reg) {
        use super::machine::Packed;
        self.step();
        let high = |r: Reg| u8::from(r.is_extended());
        let source = 0x7d ^ ((u8::from(dst) & 15) << 3);
        let prefix = 0xe1 ^ (high(dst) << 7) ^ (high(src) << 5);
        // Three-byte VEX encodes inverted register numbers. The left
        // operand of destructive operations also names the destination.
        match op {
            Packed::Expand(_, addr, disp)
            | Packed::EvenFloats(_, addr, disp)
            | Packed::FloatMemory(_, addr, disp)
            | Packed::LoadFloats(addr, disp)
            | Packed::StoreFloats(addr, disp)
            | Packed::LoadWide(addr, disp) => self.packed_memory(op, dst, src, addr, disp),
            Packed::Broadcast(format) => self.broadcast_float(format, dst, src),
            Packed::Positive(format) => self.positive(format, dst),
            Packed::Float(float, left) => {
                let pp = 4 | u8::from(float.format.bits() == 64);
                self.vex_float(dst, left, None, Some(src), pp);
                self.emit(&[float_opcode(float.operation), modrm(dst, src)]);
            }
            Packed::StoreWide(addr, disp) => {
                // Pack within each half, then bring the two low words together.
                self.emit(&[0xc4, prefix, source, 0x67, modrm(dst, dst)]);
                self.emit(&[0xc4, prefix | 2, 0xfd, 0x00, modrm(dst, dst), 0xd8]);
                self.emit(&[0xc5, 0xf8, 0x77, 0xf3]);
                self.emit_indexed(&[0x0f, 0x7f], RegisterWidth::Low32, dst, addr, disp);
            }
            Packed::Words { op, wide } => self.words(op, wide, dst, src),
            Packed::BroadcastWords { wide } => self.broadcast_words(wide, dst, src),
            Packed::ShiftWide(dir, by) | Packed::Shift(dir, by) => {
                let wide = matches!(op, Packed::ShiftWide(..)).then_some((prefix, source));
                self.packed_shift(dst, dir, by, wide);
            }
            Packed::Zero => self.packed_binary(0xef, dst, src),
            Packed::Extend => self.packed_binary(0x60, dst, src),
            Packed::Pack => self.packed_binary(0x67, dst, src),
            Packed::Joined(..)
            | Packed::ShiftLanes { .. }
            | Packed::UpperHalf
            | Packed::SwapWords => self.packed_total(op, dst, src),
        }
    }

    /// The operations that add up lanes of 256 bits.
    fn packed_total(&mut self, op: super::machine::Packed, dst: Reg, src: Reg) {
        use super::machine::Packed;
        match op {
            Packed::Joined(op, left) => {
                let (map, opcode) = joined_opcode(op);
                self.vex(map, true, dst, Some(left), src);
                self.emit(&[opcode, modrm(dst, src)]);
            }
            Packed::ShiftLanes {
                direction,
                bits,
                by,
            } => {
                // The instruction names its result where others name their
                // left operand.
                let opcode = match bits {
                    LaneBits::ThirtyTwo => 0x72,
                    LaneBits::SixtyFour => 0x73,
                };
                let extension = match direction {
                    faun_machine::ir::Direction::Up => 6,
                    faun_machine::ir::Direction::Down => 2,
                };
                self.vex(1, true, Reg::Rax, Some(dst), src);
                self.emit(&[opcode, 0xc0 | (extension << 3) | src.low(), by]);
            }
            Packed::UpperHalf => {
                // vextracti128, which names its result last.
                self.vex(3, true, src, None, dst);
                self.emit(&[0x39, modrm(src, dst), 1]);
            }
            Packed::SwapWords => {
                self.vex(1, false, dst, None, src);
                self.emit(&[0x70, modrm(dst, src), 0x4e]);
            }
            _ => unreachable!("an operation of a total"),
        }
    }

    fn broadcast_float(&mut self, format: barb::float::Format, dst: Reg, src: Reg) {
        let high = |r: Reg| u8::from(r.is_extended());
        let from = if src.is_xmm() {
            src
        } else {
            // vmovq the original bits, then broadcast the low lane.
            let prefix = 0xe1 ^ (high(dst) << 7) ^ (high(src) << 5);
            self.emit(&[0xc4, prefix, 0xf9, 0x6e, modrm(dst, src)]);
            dst
        };
        let prefix = 0xe2 ^ (high(dst) << 7) ^ (high(from) << 5);
        let opcode = if format.bits() == 64 { 0x19 } else { 0x18 };
        self.emit(&[0xc4, prefix, 0x7d, opcode, modrm(dst, from)]);
    }

    fn words(&mut self, op: Words, wide: bool, dst: Reg, src: Reg) {
        if wide {
            let left = (op != Words::Copy).then_some(dst);
            self.vex(1, true, dst, left, src);
            self.emit(&[op.opcode(), modrm(dst, src)]);
        } else {
            self.packed_binary(op.opcode(), dst, src);
        }
    }

    fn broadcast_words(&mut self, wide: bool, dst: Reg, src: Reg) {
        if wide {
            // vmovd, then vpbroadcastw.
            self.vex(1, false, dst, None, src);
            self.emit(&[0x6e, modrm(dst, src)]);
            self.vex(2, true, dst, None, dst);
            self.emit(&[0x79, modrm(dst, dst)]);
        } else {
            // movd, pshuflw and pshufd: to the low four words, then all.
            self.packed_binary(0x6e, dst, src);
            self.emit(&[0xf2]);
            self.rex(RegisterWidth::Low32, Some(dst), dst);
            self.emit(&[0x0f, 0x70, modrm(dst, dst), 0]);
            self.packed_binary(0x70, dst, dst);
            self.emit(&[0]);
        }
    }

    fn byte_vector(&mut self, op: ByteVector, lanes: Lanes) {
        self.step();
        match lanes {
            Lanes::Sixteen => self.byte_vector_sse(op),
            Lanes::ThirtyTwo => self.byte_vector_avx(op),
        }
    }

    fn byte_vector_sse(&mut self, op: ByteVector) {
        match op {
            ByteVector::Broadcast { dst, src } => {
                // movd, punpcklbw, pshuflw and pshufd: the byte to a word,
                // to the low four words, to every doubleword.
                self.packed_binary(0x6e, dst, src);
                self.packed_binary(0x60, dst, dst);
                self.emit(&[0xf2]);
                self.rex(RegisterWidth::Low32, Some(dst), dst);
                self.emit(&[0x0f, 0x70, modrm(dst, dst), 0]);
                self.packed_binary(0x70, dst, dst);
                self.emit(&[0]);
            }
            ByteVector::Load {
                dst,
                base,
                offset,
                aligned,
            } => {
                // movdqa or movdqu.
                self.emit(&[if aligned { 0x66 } else { 0xf3 }]);
                self.rex(RegisterWidth::Low32, Some(dst), base);
                self.emit_address(&[0x0f, 0x6f], dst, base, offset);
            }
            ByteVector::Store { src, base } => {
                self.emit(&[0xf3]);
                self.rex(RegisterWidth::Low32, Some(src), base);
                self.emit_address(&[0x0f, 0x7f], src, base, 0);
            }
            ByteVector::Copy { dst, src } => self.packed_binary(0x6f, dst, src),
            ByteVector::Equal { dst, right, .. } => self.packed_binary(0x74, dst, right),
            ByteVector::Max { dst, right, .. } => self.packed_binary(0xde, dst, right),
            ByteVector::Min { dst, right, .. } => self.packed_binary(0xda, dst, right),
            ByteVector::Or { dst, right, .. } => self.packed_binary(0xeb, dst, right),
            ByteVector::Xor { dst, right, .. } => self.packed_binary(0xef, dst, right),
            ByteVector::CarrylessProduct {
                dst, right, halves, ..
            } => {
                let [left_half, right_half] = halves.map(|half| u8::from(half == Half::High));
                self.emit(&[0x66]);
                self.rex(RegisterWidth::Low32, Some(dst), right);
                self.emit(&[0x0f, 0x3a, 0x44, modrm(dst, right)]);
                self.emit(&[right_half << 4 | left_half]);
            }
            ByteVector::MoveMask { dst, src } => self.packed_binary(0xd7, dst, src),
            ByteVector::ZeroUpper => unreachable!("SSE2 leaves the upper halves alone"),
        }
    }

    fn byte_vector_avx(&mut self, op: ByteVector) {
        const MAP_0F: u8 = 1;
        const MAP_0F38: u8 = 2;
        const REPEAT: u8 = 2;
        match op {
            ByteVector::Broadcast { dst, src } => {
                // vmovd, then vpbroadcastb.
                self.vex(MAP_0F, false, dst, None, src);
                self.emit(&[0x6e, modrm(dst, src)]);
                self.vex(MAP_0F38, true, dst, None, dst);
                self.emit(&[0x78, modrm(dst, dst)]);
            }
            ByteVector::Load {
                dst,
                base,
                offset,
                aligned,
            } => {
                let prefix = if aligned { OPERAND_SIZE } else { REPEAT };
                self.vex_with(MAP_0F, prefix, true, dst, None, base);
                self.emit_address(&[0x6f], dst, base, offset);
            }
            ByteVector::Store { src, base } => {
                self.vex_with(MAP_0F, REPEAT, true, src, None, base);
                self.emit_address(&[0x7f], src, base, 0);
            }
            ByteVector::Copy { dst, src } => {
                self.vex(MAP_0F, true, dst, None, src);
                self.emit(&[0x6f, modrm(dst, src)]);
            }
            ByteVector::Equal { dst, left, right } => self.vex_binary(0x74, dst, left, right),
            ByteVector::Max { dst, left, right } => self.vex_binary(0xde, dst, left, right),
            ByteVector::Min { dst, left, right } => self.vex_binary(0xda, dst, left, right),
            ByteVector::Or { dst, left, right } => self.vex_binary(0xeb, dst, left, right),
            ByteVector::Xor { dst, left, right } => self.vex_binary(0xef, dst, left, right),
            ByteVector::CarrylessProduct { .. } => {
                unreachable!("a carryless product takes sixteen lanes")
            }
            ByteVector::MoveMask { dst, src } => {
                self.vex(MAP_0F, true, dst, None, src);
                self.emit(&[0xd7, modrm(dst, src)]);
            }
            ByteVector::ZeroUpper => self.emit(&[0xc5, 0xf8, 0x77]),
        }
    }

    /// `opcode` of `left` and `right`, vectors of 32 bytes.
    fn vex_binary(&mut self, opcode: u8, dst: Reg, left: Reg, right: Reg) {
        self.vex(1, true, dst, Some(left), right);
        self.emit(&[opcode, modrm(dst, right)]);
    }

    fn vex(&mut self, map: u8, wide: bool, reg: Reg, left: Option<Reg>, rm: Reg) {
        self.vex_with(map, OPERAND_SIZE, wide, reg, left, rm);
    }

    /// The three-byte VEX prefix of an instruction with `W` clear, which
    /// holds the register numbers inverted and `prefix` as the legacy
    /// prefix it stands for.
    fn vex_with(&mut self, map: u8, prefix: u8, wide: bool, reg: Reg, left: Option<Reg>, rm: Reg) {
        let high = |r: Reg| u8::from(r.is_extended());
        let left = left.map_or(0, |left| u8::from(left) & 15);
        self.emit(&[
            0xc4,
            ((high(reg) ^ 1) << 7) | (1 << 6) | ((high(rm) ^ 1) << 5) | map,
            ((!left & 15) << 3) | (u8::from(wide) << 2) | prefix,
        ]);
    }

    fn expand_pixels(
        &mut self,
        pattern: faun_machine::ir::byte_lanes::Pairing,
        dst: Reg,
        addr: IndexedAddress,
        disp: i32,
        rex: u8,
    ) {
        use faun_machine::ir::byte_lanes::Pairing;
        match pattern {
            Pairing::Centers => {
                // Read exactly two centers and duplicate each one.
                self.emit(&[0xc4, 0xe2 ^ rex, 0x7d, 0x1a]);
                self.indexed_operand(dst, addr, disp);
                let both = if dst.is_extended() { 0xa0 } else { 0 };
                self.emit(&[0xc4, 0xe3 ^ both, 0xfd, 0, modrm(dst, dst), 0x50]);
            }
            Pairing::Neighbors => {
                // Neighbors of [j,j,j+1,j+1] are [j-1,j+1,j,j+2].
                self.emit(&[0xc4, 0xe3 ^ rex, 0xfd, 0]);
                self.indexed_operand(dst, addr, disp);
                self.emit(&[0xd8]);
            }
        }
    }

    fn packed_memory(
        &mut self,
        op: super::machine::Packed,
        dst: Reg,
        src: Reg,
        addr: IndexedAddress,
        disp: i32,
    ) {
        use super::machine::Packed;
        let high = |r: Reg| u8::from(r.is_extended());
        let rex = (high(dst) << 7) | (high(addr.index) << 6) | (high(addr.base) << 5);
        let (map, prefix, code) = match op {
            Packed::Expand(pattern, ..) => {
                self.expand_pixels(pattern, dst, addr, disp, rex);
                return;
            }
            Packed::EvenFloats(format, ..) => {
                // vshufp[sd] selects even elements within 128-bit halves.
                // vpermq restores the two middle pairs to memory order.
                let double = format.bits() == 64;
                self.vex_float(
                    dst,
                    dst,
                    Some(addr.index),
                    Some(addr.base),
                    4 | u8::from(double),
                );
                self.emit(&[0xc6]);
                self.indexed_operand(dst, addr, disp);
                self.emit(&[if double { 0x0a } else { 0xd8 }]);
                let rex = if dst.is_extended() { 0xa0 } else { 0 };
                self.emit(&[0xc4, 0xe3 ^ rex, 0xfd, 0, modrm(dst, dst), 0xd8]);
                return;
            }
            Packed::FloatMemory(float, ..) => {
                let pp = 4 | u8::from(float.format.bits() == 64);
                self.vex_float(dst, src, Some(addr.index), Some(addr.base), pp);
                self.emit(&[float_opcode(float.operation)]);
                return self.indexed_operand(dst, addr, disp);
            }
            Packed::LoadWide(..) => (0xe2, 0x7d, 0x30),
            Packed::LoadFloats(..) => (0xe1, 0x7c, 0x10),
            Packed::StoreFloats(..) => (0xe1, 0x7c, 0x11),
            _ => unreachable!(),
        };
        self.emit(&[0xc4, map ^ rex, prefix, code]);
        self.indexed_operand(dst, addr, disp);
    }

    fn packed_shift(
        &mut self,
        dst: Reg,
        dir: faun_machine::ir::Direction,
        by: u8,
        wide: Option<(u8, u8)>,
    ) {
        let sub = if dir == faun_machine::ir::Direction::Up {
            6
        } else {
            2
        };
        if let Some((prefix, source)) = wide {
            self.emit(&[0xc4, prefix | 0x80, source]);
        } else {
            self.emit(&[0x66]);
            self.rex(RegisterWidth::Low32, None, dst);
            self.emit(&[0x0f]);
        }
        self.emit(&[0x71, 0xc0 | (sub << 3) | dst.low(), by]);
    }

    fn packed_binary(&mut self, opcode: u8, dst: Reg, src: Reg) {
        self.emit(&[0x66]);
        self.rex(RegisterWidth::Low32, Some(dst), src);
        self.emit(&[0x0f, opcode, modrm(dst, src)]);
    }

    /// The packed single forms are a byte shorter than the double ones, and
    /// give the same bits.
    fn float_bits(&mut self, op: Bitwise, dst: Reg, left: Reg, right: Reg) {
        self.step();
        let opcode = match op {
            Bitwise::And => 0x54,
            Bitwise::Or => 0x56,
            Bitwise::Xor => 0x57,
        };
        if dst == left {
            self.rex(RegisterWidth::Low32, Some(dst), right);
            self.emit(&[0x0F]);
        } else {
            self.vex_float(dst, left, None, Some(right), 0);
        }
        self.emit(&[opcode, modrm(dst, right)]);
    }

    fn float_mask(&mut self, test: FloatTest, dst: Reg, [left, right]: [Reg; 2], bits: u16) {
        self.step();
        // `GT_OQ` and `NGT_UQ`.
        let predicate = match test {
            FloatTest::Above => 0x1E,
            FloatTest::NotAbove => 0x1A,
        };
        self.vex_float(dst, left, None, Some(right), if bits == 64 { 3 } else { 2 });
        self.emit(&[0xC2, modrm(dst, right), predicate]);
    }

    /// The first operand is what an element whose mask is clear becomes.
    fn float_blend(&mut self, dst: Reg, mask: Reg, [then, otherwise]: [Reg; 2], bits: u16) {
        self.step();
        self.vex(3, false, dst, Some(otherwise), then);
        let opcode = if bits == 64 { 0x4B } else { 0x4A };
        self.emit(&[opcode, modrm(dst, then), (u8::from(mask) & 15) << 4]);
    }

    /// A call has no short form, so its displacement is always full.
    fn call(&mut self) -> usize {
        self.close();
        self.insts.push(RawInst::Call { to: None });
        self.insts.len() - 1
    }

    /// The `ModRM` byte alone selects `sub rsp` or `add rsp`.
    fn adjust_rsp(&mut self, modrm: u8, bytes: u32) {
        self.step();
        if let Ok(small) = i8::try_from(bytes) {
            self.emit(&[0x48, 0x83, modrm, small.cast_unsigned()]);
        } else {
            self.emit(&[0x48, 0x81, modrm]);
            self.emit(&bytes.to_le_bytes());
        }
    }

    fn branch(&mut self, cc: Option<u8>) -> usize {
        self.close();
        self.insts.push(RawInst::Jump { cc, to: None });
        self.insts.len() - 1
    }

    fn here(&mut self) -> usize {
        self.close();
        self.open = Some(self.pool.len());
        self.insts.len()
    }

    fn patch(&mut self, jump: usize, target: usize) {
        let (RawInst::Jump { to, .. } | RawInst::Call { to }) = &mut self.insts[jump] else {
            panic!("only a jump or a call goes anywhere");
        };
        *to = Some(target);
    }

    /// `reg` is `None` for the forms with no `ModRM` byte.
    fn rex(&mut self, width: RegisterWidth, reg: Option<Reg>, rm: Reg) {
        let reg = reg.is_some_and(Reg::is_extended);
        let bits = (u8::from(width == RegisterWidth::Word) << 3)
            | (u8::from(reg) << 2)
            | u8::from(rm.is_extended());
        if bits != 0 {
            self.emit(&[0x40 | bits]);
        }
    }

    fn rex_byte(&mut self, reg: Option<Reg>, rm: Reg) {
        let reg = reg.is_some_and(Reg::is_extended);
        let bits = (u8::from(reg) << 2) | u8::from(rm.is_extended());
        if bits != 0 || rm.low() >= 4 {
            self.emit(&[0x40 | bits]);
        }
    }

    fn emit(&mut self, bytes: &[u8]) {
        self.pool.extend_from_slice(bytes);
    }
}

/// The map and the opcode of an AVX2 instruction.
const fn joined_opcode(op: Joined) -> (u8, u8) {
    match op {
        Joined::Add32 => (1, 0xfe),
        Joined::Add64 => (1, 0xd4),
        Joined::PairProducts => (1, 0xf5),
        Joined::Least => (2, 0x3a),
        Joined::Most => (2, 0x3e),
        Joined::And => (1, 0xdb),
        Joined::Or => (1, 0xeb),
        Joined::Xor => (1, 0xef),
    }
}

struct ImmediateStore {
    opcode: u8,
    width: RegisterWidth,
    bytes: usize,
}

impl ImmediateStore {
    const fn for_width(width: MemoryWidth) -> Self {
        match width {
            MemoryWidth::Byte => Self {
                opcode: 0xC6,
                width: RegisterWidth::Low32,
                bytes: 1,
            },
            MemoryWidth::Bits16 => Self {
                opcode: 0xC7,
                width: RegisterWidth::Low32,
                bytes: 2,
            },
            MemoryWidth::Bits32 => Self {
                opcode: 0xC7,
                width: RegisterWidth::Low32,
                bytes: 4,
            },
            MemoryWidth::Word => Self {
                opcode: 0xC7,
                width: RegisterWidth::Word,
                bytes: 4,
            },
        }
    }
}

fn modrm(reg: Reg, rm: Reg) -> u8 {
    0xC0 | (reg.low() << 3) | rm.low()
}

fn encode_jump(bytes: &mut Vec<u8>, cc: Option<u8>, width: BranchWidth, step: i64) {
    match (cc, width) {
        (None, BranchWidth::Short) => bytes.push(0xEB),
        (None, BranchWidth::Long) => bytes.push(0xE9),
        (Some(cc), BranchWidth::Short) => bytes.push(0x70 | cc),
        (Some(cc), BranchWidth::Long) => bytes.extend_from_slice(&[0x0F, 0x80 | cc]),
    }
    if width.is_long() {
        let step = i32::try_from(step).expect("a jump within 2 GiB");
        bytes.extend_from_slice(&step.to_le_bytes());
    } else {
        let step = i8::try_from(step).expect("a jump that reaches");
        bytes.push(step.cast_unsigned());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::Assembler;

    fn encoded(build: impl FnOnce(&mut Assembler)) -> Vec<u8> {
        let mut instructions = Assembler::default();
        build(&mut instructions);
        encode(&instructions.finish().unwrap(), 0).bytes
    }

    #[test]
    fn encodes_what_threads_share() {
        // As `as` writes them: `mov rax, fs:[8]`, `mov r9, fs:[16]`,
        // `xchg [rdi], rax`, `mov rcx, [r12]`.
        let bytes = encoded(|asm| {
            asm.load_thread(Reg::Rax, 8);
            asm.load_thread(Reg::R9, 16);
            asm.exchange_memory(Reg::Rdi, Reg::Rax);
            asm.load_shared(Reg::Rcx, Reg::R12);
        });
        assert_eq!(
            bytes,
            [
                0x64, 0x48, 0x8b, 0x04, 0x25, 8, 0, 0, 0, 0x64, 0x4c, 0x8b, 0x0c, 0x25, 16, 0, 0,
                0, 0x48, 0x87, 0x07, 0x49, 0x8b, 0x0c, 0x24,
            ]
        );
    }

    #[test]
    fn instructions_source_wrote_at_one_line_are_one_run_of_bytes() {
        use faun_machine::ir::Line;
        let (program, _) = faun_machine::ir::Program::new("main");
        let place = program.places().on_line("main.fn", 7);
        let line = program.places().line(place);
        let mut instructions = Assembler::default();
        let callee = instructions.label();
        instructions.call(callee);
        instructions.write_at(line);
        instructions.xor_self(Reg::Rax);
        instructions.call(callee);
        instructions.write_at(Line::default());
        instructions.bind(callee);
        instructions.ret();
        let code = encode(&instructions.finish().unwrap(), 0);

        let [run] = code.runs[..] else {
            panic!("one run has a line: {:?}", code.runs);
        };
        assert_eq!((run.from, run.to, run.at.line), (5, 12, 7));
        assert_eq!(code.bytes[5..13], [0x31, 0xC0, 0xE8, 0, 0, 0, 0, 0xC3]);
    }

    #[test]
    fn expands_centers_and_neighbors_with_different_load_widths() {
        use crate::machine::Packed;
        use faun_machine::ir::byte_lanes::Pairing::{Centers, Neighbors};
        let addr = IndexedAddress {
            base: Reg::R12,
            index: Reg::R9,
            scale: 2,
        };
        let bytes = encoded(|a| {
            a.packed(Packed::Expand(Centers, addr, 24), Reg::Xmm8, Reg::Xmm8);
            a.packed(Packed::Expand(Neighbors, addr, 24), Reg::Xmm1, Reg::Xmm1);
        });
        assert_eq!(
            bytes,
            [
                0xc4, 2, 0x7d, 0x1a, 0x44, 0x8c, 0x18, 0xc4, 0x43, 0xfd, 0, 0xc0, 0x50, 0xc4, 0x83,
                0xfd, 0, 0x4c, 0x8c, 0x18, 0xd8,
            ]
        );
    }

    #[test]
    fn shuffles_alternate_pixels_across_the_half_vector_boundary() {
        use crate::machine::Packed;
        use barb::float::Format::{Binary32, Binary64};
        let addr = |scale| IndexedAddress {
            base: Reg::R12,
            index: Reg::R9,
            scale,
        };
        let bytes = encoded(|a| {
            a.packed(
                Packed::EvenFloats(Binary64, addr(3), 48),
                Reg::Xmm8,
                Reg::Xmm8,
            );
            a.packed(
                Packed::EvenFloats(Binary32, addr(2), 52),
                Reg::Xmm1,
                Reg::Xmm1,
            );
        });
        assert_eq!(
            bytes,
            [
                0xc4, 1, 0x3d, 0xc6, 0x44, 0xcc, 0x30, 10, 0xc4, 0x43, 0xfd, 0, 0xc0, 0xd8, 0xc4,
                0x81, 0x74, 0xc6, 0x4c, 0x8c, 0x34, 0xd8, 0xc4, 0xe3, 0xfd, 0, 0xc9, 0xd8,
            ]
        );
    }

    #[test]
    fn ordered_masks_keep_nan_payloads_in_the_data_operand() {
        use crate::machine::Packed;
        use barb::float::Format::{Binary32, Binary64};
        let bytes = encoded(|a| {
            a.packed(Packed::Positive(Binary64), Reg::Xmm9, Reg::Xmm9);
            a.packed(Packed::Positive(Binary32), Reg::Xmm1, Reg::Xmm1);
        });
        assert_eq!(
            bytes,
            [
                0xc4, 0x41, 0x2c, 0x57, 0xd2, 0xc4, 0x41, 0x35, 0xc2, 0xd2, 0x02, 0xc4, 0x41, 0x2d,
                0x55, 0xc9, 0xc4, 0x41, 0x2c, 0x57, 0xd2, 0xc4, 0x41, 0x74, 0xc2, 0xd2, 0x02, 0xc5,
                0xac, 0x55, 0xc9,
            ]
        );
    }

    #[test]
    fn packed_floats_keep_operand_order_and_lane_width() {
        use crate::machine::Packed;
        use barb::float::{
            Float,
            Format::{Binary32, Binary64},
            Operation::{Div, Sub},
        };
        let left = Reg::Xmm8;
        let right = Reg::Xmm9;
        let addr = IndexedAddress {
            base: Reg::R12,
            index: Reg::R9,
            scale: 3,
        };
        let bytes = encoded(|a| {
            a.packed(Packed::LoadFloats(addr, 24), left, left);
            a.packed(Packed::Broadcast(Binary64), right, Reg::R10);
            a.packed(Packed::Broadcast(Binary64), left, Reg::Xmm1);
            a.packed(Packed::Broadcast(Binary32), Reg::Xmm1, right);
            for (operation, format) in [(Sub, Binary64), (Div, Binary32)] {
                a.packed(
                    Packed::Float(Float { operation, format }, left),
                    left,
                    right,
                );
            }
            a.packed(Packed::StoreFloats(addr, 24), left, left);
        });
        assert_eq!(
            bytes,
            [
                0xc4, 1, 0x7c, 0x10, 0x44, 0xcc, 0x18, 0xc4, 0x41, 0xf9, 0x6e, 0xca, 0xc4, 0x42,
                0x7d, 0x19, 0xc9, 0xc4, 0x62, 0x7d, 0x19, 0xc1, 0xc4, 0xc2, 0x7d, 0x18, 0xc9, 0xc4,
                0x41, 0x3d, 0x5c, 0xc1, 0xc4, 0x41, 0x3c, 0x5e, 0xc1, 0xc4, 1, 0x7c, 0x11, 0x44,
                0xcc, 0x18, 0xc5, 0xf8, 0x77,
            ]
        );
    }

    #[test]
    fn packed_right_operands_use_the_indexed_address() {
        use crate::machine::Packed;
        use barb::float::{Float, Format, Operation};
        let bytes = encoded(|a| {
            let double = Float {
                format: Format::Binary64,
                operation: Operation::Sub,
            };
            let single = Float {
                format: Format::Binary32,
                operation: Operation::Div,
            };
            let high = IndexedAddress {
                base: Reg::R12,
                index: Reg::R9,
                scale: 3,
            };
            let low = IndexedAddress {
                base: Reg::Rax,
                index: Reg::Rcx,
                scale: 2,
            };
            a.packed(Packed::FloatMemory(double, high, 24), Reg::Xmm8, Reg::Xmm8);
            a.packed(Packed::FloatMemory(single, low, 0), Reg::Xmm1, Reg::Xmm1);
        });
        assert_eq!(
            bytes,
            [
                0xc4, 0x01, 0x3d, 0x5c, 0x44, 0xcc, 0x18, 0xc5, 0xf4, 0x5e, 0x0c, 0x88
            ]
        );
    }

    #[test]
    fn byte_lanes_use_extended_registers_and_index() {
        use crate::machine::Packed;
        use faun_machine::ir::Direction::{Down, Up};
        let r = Reg::Xmm8;
        let address = IndexedAddress {
            base: Reg::R12,
            index: Reg::R9,
            scale: 0,
        };
        let bytes = encoded(|a| {
            a.packed(Packed::Zero, Reg::Xmm10, Reg::Xmm10);
            a.packed(Packed::Extend, r, Reg::Xmm10);
            let add = |wide| Packed::Words {
                op: Words::Add,
                wide,
            };
            a.packed(add(false), r, Reg::Xmm7);
            a.packed(Packed::Shift(Up, 3), r, r);
            a.packed(Packed::Shift(Down, 4), r, r);
            a.packed(Packed::Pack, r, r);
            a.packed(Packed::LoadWide(address, 24), r, r);
            a.packed(add(true), r, Reg::Xmm9);
            a.packed(Packed::ShiftWide(Up, 1), r, r);
            a.packed(Packed::ShiftWide(Down, 2), r, r);
            a.packed(Packed::StoreWide(address, 24), r, r);
        });
        assert_eq!(
            bytes,
            [
                0x66, 0x45, 0x0f, 0xef, 0xd2, 0x66, 0x45, 0x0f, 0x60, 0xc2, 0x66, 0x44, 0x0f, 0xfd,
                0xc7, 0x66, 0x41, 0x0f, 0x71, 0xf0, 3, 0x66, 0x41, 0x0f, 0x71, 0xd0, 4, 0x66, 0x45,
                0x0f, 0x67, 0xc0, 0xc4, 2, 0x7d, 0x30, 0x44, 0x0c, 0x18, 0xc4, 0x41, 0x3d, 0xfd,
                0xc1, 0xc4, 0xc1, 0x3d, 0x71, 0xf0, 1, 0xc4, 0xc1, 0x3d, 0x71, 0xd0, 2, 0xc4, 0x41,
                0x3d, 0x67, 0xc0, 0xc4, 0x43, 0xfd, 0, 0xc0, 0xd8, 0xc5, 0xf8, 0x77, 0xf3, 0x47,
                0x0f, 0x7f, 0x44, 0x0c, 0x18,
            ]
        );
    }

    #[test]
    fn each_operation_on_words_is_encoded_at_both_widths() {
        use crate::machine::Packed;
        use Reg::{R11, Xmm1, Xmm2, Xmm3, Xmm8, Xmm9, Xmm10};
        let bytes = encoded(|a| {
            let mut words = |op, wide, dst, src| a.packed(Packed::Words { op, wide }, dst, src);
            words(Words::Copy, false, Xmm8, Xmm3);
            words(Words::Sub, false, Xmm1, Xmm9);
            words(Words::Mul, false, Xmm8, Xmm2);
            words(Words::And, false, Xmm1, Xmm2);
            words(Words::Or, false, Xmm1, Xmm2);
            words(Words::Xor, false, Xmm1, Xmm2);
            words(Words::More, false, Xmm9, Xmm10);
            words(Words::Copy, true, Xmm8, Xmm3);
            words(Words::Sub, true, Xmm1, Xmm9);
            words(Words::Mul, true, Xmm8, Xmm2);
            words(Words::More, true, Xmm9, Xmm10);
            a.packed(Packed::BroadcastWords { wide: false }, Xmm9, R11);
            a.packed(Packed::BroadcastWords { wide: true }, Xmm9, R11);
        });
        assert_eq!(
            bytes,
            [
                0x66, 0x44, 0x0f, 0x6f, 0xc3, 0x66, 0x41, 0x0f, 0xf9, 0xc9, 0x66, 0x44, 0x0f, 0xd5,
                0xc2, 0x66, 0x0f, 0xdb, 0xca, 0x66, 0x0f, 0xeb, 0xca, 0x66, 0x0f, 0xef, 0xca, 0x66,
                0x45, 0x0f, 0x65, 0xca, 0xc4, 0x61, 0x7d, 0x6f, 0xc3, 0xc4, 0xc1, 0x75, 0xf9, 0xc9,
                0xc4, 0x61, 0x3d, 0xd5, 0xc2, 0xc4, 0x41, 0x35, 0x65, 0xca, 0x66, 0x45, 0x0f, 0x6e,
                0xcb, 0xf2, 0x45, 0x0f, 0x70, 0xc9, 0x00, 0x66, 0x45, 0x0f, 0x70, 0xc9, 0x00, 0xc4,
                0x41, 0x79, 0x6e, 0xcb, 0xc4, 0x42, 0x7d, 0x79, 0xc9
            ]
        );
    }

    #[test]
    fn joined_lanes_are_encoded_with_extended_registers() {
        use crate::machine::Packed;
        use Reg::{Xmm1, Xmm2, Xmm3, Xmm8, Xmm9, Xmm10, Xmm15};
        let bytes = encoded(|a| {
            for (op, dst, left, right) in [
                (Joined::Add32, Xmm8, Xmm9, Xmm1),
                (Joined::Add64, Xmm1, Xmm2, Xmm10),
                (Joined::PairProducts, Xmm9, Xmm1, Xmm3),
                (Joined::Least, Xmm1, Xmm8, Xmm9),
                (Joined::Most, Xmm9, Xmm2, Xmm3),
                (Joined::And, Xmm1, Xmm2, Xmm3),
                (Joined::Or, Xmm1, Xmm2, Xmm3),
                (Joined::Xor, Xmm15, Xmm15, Xmm15),
            ] {
                a.packed(Packed::Joined(op, left), dst, right);
            }
        });
        assert_eq!(
            bytes,
            [
                0xc4, 0x61, 0x35, 0xfe, 0xc1, 0xc4, 0xc1, 0x6d, 0xd4, 0xca, 0xc4, 0x61, 0x75, 0xf5,
                0xcb, 0xc4, 0xc2, 0x3d, 0x3a, 0xc9, 0xc4, 0x62, 0x6d, 0x3e, 0xcb, 0xc4, 0xe1, 0x6d,
                0xdb, 0xcb, 0xc4, 0xe1, 0x6d, 0xeb, 0xcb, 0xc4, 0x41, 0x05, 0xef, 0xff
            ]
        );
    }

    #[test]
    fn shifted_lanes_name_their_result_where_others_name_an_operand() {
        use crate::machine::Packed;
        use Reg::{Xmm1, Xmm2, Xmm8, Xmm9, Xmm10};
        use faun_machine::ir::Direction::{Down, Up};
        let bytes = encoded(|a| {
            for (direction, bits, by, dst, src) in [
                (Up, LaneBits::ThirtyTwo, 16, Xmm9, Xmm1),
                (Down, LaneBits::ThirtyTwo, 16, Xmm1, Xmm9),
                (Up, LaneBits::SixtyFour, 4, Xmm1, Xmm2),
                (Down, LaneBits::SixtyFour, 32, Xmm9, Xmm10),
            ] {
                let shift = Packed::ShiftLanes {
                    direction,
                    bits,
                    by,
                };
                a.packed(shift, dst, src);
            }
            a.packed(Packed::UpperHalf, Xmm9, Xmm1);
            a.packed(Packed::UpperHalf, Xmm1, Xmm9);
            a.packed(Packed::SwapWords, Xmm8, Xmm9);
        });
        assert_eq!(
            bytes,
            [
                0xc4, 0xe1, 0x35, 0x72, 0xf1, 0x10, 0xc4, 0xc1, 0x75, 0x72, 0xd1, 0x10, 0xc4, 0xe1,
                0x75, 0x73, 0xf2, 0x04, 0xc4, 0xc1, 0x35, 0x73, 0xd2, 0x20, 0xc4, 0xc3, 0x7d, 0x39,
                0xc9, 0x01, 0xc4, 0x63, 0x7d, 0x39, 0xc9, 0x01, 0xc4, 0x41, 0x79, 0x70, 0xc1, 0x4e
            ]
        );
    }

    #[test]
    fn pads_before_the_header_and_after_the_relocation() {
        let mut a = Assembler::default();
        a.load_data_address(Reg::Rax, faun_machine::ir::DataId::at(0));
        let header = a.label();
        a.bind(header);
        a.xor_self(Reg::Rcx);
        a.jump_if(Condition::NotEqual, header);
        let program = a.finish().unwrap();
        let body = [0x31, 0xc9, 0x75, 0xfc];
        for base in 0..64 {
            let code = encode(&program, base);
            assert_eq!(code.relocs[0].offset, 3);
            let start = code.bytes.len() - body.len();
            let at = (base + 7) % 64;
            assert_eq!(start, if at >= 60 { 7 + 64 - at } else { 7 });
            assert_eq!(code.bytes[start..], body);
        }
    }

    #[test]
    fn finds_each_displacement_within_its_own_instruction() {
        let mut asm = RawEncoder::default();
        let lea = asm.lea_rip(Reg::Rax);
        let movsd = asm.rip_operand(&[0xF2], 0x10, Reg::Xmm9);
        let ucomisd = asm.rip_operand(&[0x66], 0x2E, Reg::Xmm1);
        let header = asm.here();
        asm.fixed(&[0x31, 0xc9]);
        let back = asm.branch(Some(5));
        asm.patch(back, header);
        // `lea` is REX.W, 8D, ModR/M; `movsd` adds its prefix and a REX for
        // xmm9 before 0F 10; `ucomisd` has its prefix but no REX.
        assert_eq!((lea.at, movsd.at, ucomisd.at), (3, 5, 4));
        // The loads end at 37 + 24, so the loop is padded onto the next line
        // and none of them ends where the next instruction starts.
        let code = asm.finish(37);
        assert_eq!(code.offsets[header], 27);
        for rip in [lea, movsd, ucomisd] {
            let at = code.offsets[rip.step] + rip.at;
            assert_eq!(code.bytes[at..at + 4], [0; 4]);
        }
        assert_eq!(
            code.bytes[code.offsets[movsd.step]..][..5],
            [0xF2, 0x44, 0x0F, 0x10, 0x0D]
        );
    }

    #[test]
    fn padding_can_widen_an_enclosing_jump() {
        let mut asm = RawEncoder::default();
        let outer = asm.branch(None);
        asm.fixed(&[0x90; 123]);
        let header = asm.here();
        asm.fixed(&[0x31, 0xc9]);
        let back = asm.branch(Some(5));
        asm.patch(back, header);
        let end = asm.here();
        asm.patch(outer, end);
        // With a short jump the header would be at 125, requiring padding.
        // Widening the jump puts it at 128 without any padding.
        let code = asm.finish(0);
        assert_eq!(code.bytes[..5], [0xe9, 127, 0, 0, 0]);
        assert_eq!(code.offsets[header], 128);
        assert_eq!(code.bytes[128..], [0x31, 0xc9, 0x75, 0xfc]);
    }

    #[test]
    fn leaves_larger_and_branching_loops_unpadded() {
        for count in [1, 6] {
            let mut asm = RawEncoder::default();
            let header = asm.here();
            for _ in 0..count {
                asm.fixed(&[0x90]);
            }
            if count == 1 {
                let inner = asm.branch(Some(4));
                asm.patch(inner, inner + 1);
            }
            let back = asm.branch(Some(5));
            asm.patch(back, header);
            assert_eq!(asm.finish(63).offsets[header], 0);
        }
    }

    #[test]
    fn encodes_register_swap_as_xchg() {
        let swap = |left, right| encoded(|a| a.exchange(left, right));
        assert_eq!(swap(Reg::R14, Reg::Rax), [0x49, 0x96]);
        assert_eq!(swap(Reg::Rax, Reg::R14), [0x49, 0x96]);
        assert_eq!(swap(Reg::Rcx, Reg::R12), [0x49, 0x87, 0xCC]);
        assert_eq!(swap(Reg::Rdx, Reg::Rsi), [0x48, 0x87, 0xD6]);
    }

    /// Only a base of `rsp` or `r12` needs a SIB byte.
    #[test]
    fn base_plus_offset_avoids_sib_byte() {
        let add = |dst, base, plus| encoded(|a| a.add3(dst, base, None, plus));
        assert_eq!(add(Reg::Rcx, Reg::Rdx, 1), [0x48, 0x8D, 0x4A, 0x01]);
        assert_eq!(add(Reg::Rax, Reg::R13, 0), [0x49, 0x8D, 0x45, 0x00]);
        assert_eq!(add(Reg::Rax, Reg::R12, 8), [0x49, 0x8D, 0x44, 0x24, 0x08]);
        assert_eq!(
            add(Reg::Rdi, Reg::Rsp, 0x100),
            [0x48, 0x8D, 0xBC, 0x24, 0x00, 0x01, 0x00, 0x00]
        );
    }

    /// The other register is the base, so `r13` needs no zero displacement.
    #[test]
    fn r13_plus_register_needs_no_displacement() {
        assert_eq!(
            encoded(|a| a.add3(Reg::Rax, Reg::R13, Some(Reg::R12), 0)),
            [0x4B, 0x8D, 0x04, 0x2C]
        );
    }

    /// `lea` of 32 bits clears the high half, and needs a prefix only for the
    /// extended registers.
    #[test]
    fn a_sum_narrowed_to_32_bits_is_one_instruction() {
        let sum = |dst, base, index| {
            encoded(|a| {
                a.add3(dst, base, Some(index), 0);
                a.narrow(dst, 32);
            })
        };
        assert_eq!(sum(Reg::Rax, Reg::Rcx, Reg::Rdx), [0x8D, 0x04, 0x11]);
        assert_eq!(sum(Reg::R14, Reg::R15, Reg::R10), [0x47, 0x8D, 0x34, 0x17]);
    }

    /// A base of `r13` has no form without a displacement.
    #[test]
    fn indexed_load_uses_sib_byte() {
        let load = |width, dst, base, index, disp| {
            let address = IndexedAddress {
                base,
                index,
                scale: 0,
            };
            encoded(|a| a.load_indexed(width, dst, address, disp))
        };
        assert_eq!(
            load(MemoryWidth::Byte, Reg::Rax, Reg::Rax, Reg::R10, 0x38),
            [0x4A, 0x0F, 0xB6, 0x44, 0x10, 0x38]
        );
        assert_eq!(
            load(MemoryWidth::Word, Reg::Rdx, Reg::Rdi, Reg::R10, 0x38),
            [0x4A, 0x8B, 0x54, 0x17, 0x38]
        );
        assert_eq!(
            load(MemoryWidth::Byte, Reg::Rax, Reg::R13, Reg::Rcx, 0),
            [0x49, 0x0F, 0xB6, 0x44, 0x0D, 0x00]
        );
        assert_eq!(
            load(MemoryWidth::Bits32, Reg::Rax, Reg::Rbx, Reg::Rcx, 0x100),
            [0x8B, 0x84, 0x0B, 0x00, 0x01, 0x00, 0x00]
        );
    }

    /// Naming `sil` needs a `REX` prefix, and the operand-size prefix goes
    /// ahead of `REX`.
    #[test]
    fn indexed_store_uses_sib_byte() {
        let store = |width, src, base, index, disp| {
            let address = IndexedAddress {
                base,
                index,
                scale: 0,
            };
            encoded(|a| a.store_indexed(width, src, address, disp))
        };
        assert_eq!(
            store(MemoryWidth::Word, Reg::Rdx, Reg::Rdi, Reg::R10, 0x38),
            [0x4A, 0x89, 0x54, 0x17, 0x38]
        );
        assert_eq!(
            store(MemoryWidth::Byte, Reg::Rsi, Reg::Rax, Reg::Rcx, 0),
            [0x48, 0x88, 0x34, 0x08]
        );
        assert_eq!(
            store(MemoryWidth::Bits16, Reg::Rax, Reg::R13, Reg::Rcx, 0),
            [0x66, 0x41, 0x89, 0x44, 0x0D, 0x00]
        );
    }

    #[test]
    fn sib_byte_encodes_index_scale() {
        let by_eight = IndexedAddress {
            base: Reg::R13,
            index: Reg::R9,
            scale: 3,
        };
        assert_eq!(
            encoded(|a| a.load_indexed(MemoryWidth::Word, Reg::R13, by_eight, 0x38)),
            [0x4F, 0x8B, 0x6C, 0xCD, 0x38]
        );
        let by_two = IndexedAddress {
            base: Reg::Rsi,
            index: Reg::Rdx,
            scale: 1,
        };
        assert_eq!(
            encoded(|a| a.load_indexed(MemoryWidth::Byte, Reg::Rax, by_two, 0x38)),
            [0x48, 0x0F, 0xB6, 0x44, 0x56, 0x38]
        );
        let by_four = IndexedAddress {
            base: Reg::Rdi,
            index: Reg::R10,
            scale: 2,
        };
        assert_eq!(
            encoded(|a| a.store_indexed(MemoryWidth::Word, Reg::Rdx, by_four, 0)),
            [0x4A, 0x89, 0x14, 0x97]
        );
        let number_by_four = Address {
            base: Reg::Rax,
            index: Some(Reg::Rcx),
            scale: 2,
        };
        assert_eq!(
            encoded(|a| a.store_immediate(MemoryWidth::Byte, number_by_four, 0, 7)),
            [0xC6, 0x04, 0x88, 0x07]
        );
    }

    #[test]
    fn store_immediate_follows_address() {
        let store = |width, base, index, disp, immediate| {
            let address = Address {
                base,
                index,
                scale: 0,
            };
            encoded(|a| a.store_immediate(width, address, disp, immediate))
        };
        assert_eq!(
            store(MemoryWidth::Byte, Reg::Rax, Some(Reg::Rcx), 0, 7),
            [0xC6, 0x04, 0x08, 0x07]
        );
        assert_eq!(
            store(MemoryWidth::Word, Reg::Rdi, None, 8, -1),
            [0x48, 0xC7, 0x47, 0x08, 0xFF, 0xFF, 0xFF, 0xFF]
        );
        assert_eq!(
            store(MemoryWidth::Bits16, Reg::R12, None, 0, 0x1234),
            [0x66, 0x41, 0xC7, 0x04, 0x24, 0x34, 0x12]
        );
    }

    #[test]
    fn indirect_addresses_use_the_shortest_displacement() {
        let load = |base, disp| encoded(|a| a.load(MemoryWidth::Word, Reg::Rax, base, disp));
        assert_eq!(load(Reg::Rdi, 0), [0x48, 0x8b, 0x07]);
        assert_eq!(load(Reg::R13, 0), [0x49, 0x8b, 0x45, 0]);
        assert_eq!(load(Reg::R12, 0), [0x49, 0x8b, 0x04, 0x24]);
        assert_eq!(load(Reg::Rdi, -128), [0x48, 0x8b, 0x47, 0x80]);
        assert_eq!(load(Reg::Rdi, 127), [0x48, 0x8b, 0x47, 0x7f]);
        assert_eq!(load(Reg::Rdi, 128), [0x48, 0x8b, 0x87, 0x80, 0, 0, 0]);
        assert_eq!(
            load(Reg::Rdi, -129),
            [0x48, 0x8b, 0x87, 0x7f, 0xff, 0xff, 0xff]
        );
    }

    /// `div` reads its divisor from any register, and `mulx` names its
    /// destination twice, in the register field of `ModRM` and in `vvvv`.
    #[test]
    fn division_and_high_product_name_their_registers() {
        assert_eq!(
            encoded(|a| a.divide(Reg::Rcx, RegisterWidth::Word)),
            [0x48, 0xF7, 0xF1]
        );
        assert_eq!(
            encoded(|a| a.divide(Reg::Rcx, RegisterWidth::Low32)),
            [0xF7, 0xF1]
        );
        assert_eq!(
            encoded(|a| a.divide(Reg::R9, RegisterWidth::Word)),
            [0x49, 0xF7, 0xF1]
        );
        assert_eq!(
            encoded(|a| a.high_product(Reg::Rax, Reg::Rcx)),
            [0xC4, 0xE2, 0xFB, 0xF6, 0xC1]
        );
        assert_eq!(
            encoded(|a| a.high_product(Reg::R9, Reg::Rdx)),
            [0xC4, 0x62, 0xB3, 0xF6, 0xCA]
        );
    }

    #[test]
    fn a_shift_anywhere_names_three_registers() {
        assert_eq!(
            encoded(|a| a.shift_anywhere(ShiftDirection::Left, Reg::Rax, Reg::Rdi, Reg::Rcx)),
            [0xC4, 0xE2, 0xF1, 0xF7, 0xC7]
        );
        assert_eq!(
            encoded(|a| a.shift_anywhere(ShiftDirection::Right, Reg::R9, Reg::R10, Reg::R12)),
            [0xC4, 0x42, 0x9B, 0xF7, 0xCA]
        );
    }

    #[test]
    fn each_form_encodes_to_its_documented_bytes() {
        assert_eq!(encoded(|a| a.xor_self(Reg::Rdi)), [0x31, 0xFF]);
        assert_eq!(encoded(|a| a.pop(Reg::Rdx)), [0x5A]);
        assert_eq!(encoded(|a| a.push_imm8(-5)), [0x6A, 0xFB]);
        assert_eq!(
            encoded(|a| a.multiply(Reg::Rax, Reg::Rcx)),
            [0x48, 0x0F, 0xAF, 0xC1]
        );
        assert_eq!(
            encoded(|a| a.multiply(Reg::R12, Reg::R9)),
            [0x4D, 0x0F, 0xAF, 0xE1]
        );
        assert_eq!(encoded(|a| a.narrow(Reg::Rax, 0)), [0x31, 0xC0]);
        assert_eq!(encoded(|a| a.narrow(Reg::Rdi, 7)), [0x83, 0xE7, 0x7F]);
        assert_eq!(encoded(|a| a.narrow(Reg::Rdi, 8)), [0x40, 0x0F, 0xB6, 0xFF]);
        assert_eq!(encoded(|a| a.narrow(Reg::R8, 16)), [0x45, 0x0F, 0xB7, 0xC0]);
        assert_eq!(
            encoded(|a| a.narrow(Reg::Rax, 9)),
            [0x25, 0xFF, 0x01, 0x00, 0x00]
        );
        assert_eq!(encoded(|a| a.narrow(Reg::Rdi, 32)), [0x89, 0xFF]);
        assert_eq!(
            encoded(|a| a.mov_reg(Reg::Rdi, Reg::Rax, RegisterWidth::Low32)),
            [0x89, 0xC7]
        );
        assert_eq!(
            encoded(|a| a.mov_reg(Reg::Rdx, Reg::Rax, RegisterWidth::Word)),
            [0x48, 0x89, 0xC2]
        );
        #[rustfmt::skip]
        assert_eq!(encoded(|a| a.mov_sext_imm32(Reg::Rdi, -1)),
            [0x48, 0xC7, 0xC7, 0xFF, 0xFF, 0xFF, 0xFF]);
        #[rustfmt::skip]
        assert_eq!(encoded(|a| a.mov_imm64(Reg::Rdx, 0x7FFF_FFFF_FFFF_FFFF)),
            [0x48, 0xBA, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0x7F]);
    }

    #[test]
    fn a_conversion_clears_its_register_and_reads_a_whole_one() {
        assert_eq!(
            encoded(|a| a.float_of_whole(64, Reg::Xmm9, Reg::R13)),
            [0x45, 0x0F, 0x57, 0xC9, 0xF2, 0x4D, 0x0F, 0x2A, 0xCD]
        );
        assert_eq!(
            encoded(|a| a.float_of_whole(32, Reg::Xmm2, Reg::Rdx)),
            [0x0F, 0x57, 0xD2, 0xF3, 0x48, 0x0F, 0x2A, 0xD2]
        );
    }

    #[test]
    fn encodes_independent_float_masks() {
        assert_eq!(
            encoded(|a| a.float_bits(Bitwise::Xor, Reg::Xmm9, Reg::Xmm13, Reg::Xmm9)),
            [0xC4, 0x41, 0x10, 0x57, 0xC9]
        );
        assert_eq!(
            encoded(|a| a.float_bits(Bitwise::And, Reg::Xmm2, Reg::Xmm8, Reg::Xmm1)),
            [0xC5, 0xB8, 0x54, 0xD1]
        );
        assert_eq!(
            encoded(|a| a.float_bits(Bitwise::Or, Reg::Xmm11, Reg::Xmm10, Reg::Xmm3)),
            [0xC5, 0x28, 0x56, 0xDB]
        );
    }

    /// `popcnt`'s mandatory prefix comes before the REX byte.
    #[test]
    fn encodes_bit_scans_and_counts() {
        assert_eq!(
            encoded(|a| a.bit_scan(
                ScanDirection::Forward,
                Reg::Rax,
                Reg::Rcx,
                RegisterWidth::Word
            )),
            [0x48, 0x0F, 0xBC, 0xC1]
        );
        assert_eq!(
            encoded(|a| a.bit_scan(
                ScanDirection::Reverse,
                Reg::R9,
                Reg::Rdx,
                RegisterWidth::Low32
            )),
            [0x44, 0x0F, 0xBD, 0xCA]
        );
        assert_eq!(
            encoded(|a| a.pop_count(Reg::Rax, Reg::R8, RegisterWidth::Word)),
            [0xF3, 0x49, 0x0F, 0xB8, 0xC0]
        );
    }

    #[test]
    fn encodes_byte_swaps() {
        assert_eq!(
            encoded(|a| a.swap_bytes(Reg::Rdx, RegisterWidth::Low32)),
            [0x0F, 0xCA]
        );
        assert_eq!(
            encoded(|a| a.swap_bytes(Reg::R9, RegisterWidth::Word)),
            [0x49, 0x0F, 0xC9]
        );
    }

    #[test]
    fn encodes_scalar_sse_operations() {
        use barb::float::{Float, Format, Operation};
        let add = Float {
            format: Format::Binary64,
            operation: Operation::Add,
        };
        assert_eq!(
            encoded(|a| a.float(add, Reg::Xmm12, Reg::Xmm12, Some(Reg::Xmm9))),
            [0xF2, 0x45, 0x0F, 0x58, 0xE1]
        );
        let sqrt = Float {
            format: Format::Binary32,
            operation: Operation::Sqrt,
        };
        assert_eq!(
            encoded(|a| a.float(sqrt, Reg::Xmm8, Reg::Xmm9, None)),
            [
                0x66, 0x45, 0x0F, 0xEF, 0xC0, // pxor xmm8, xmm8
                0xF3, 0x45, 0x0F, 0x51, 0xC1, // sqrtss xmm8, xmm9
            ]
        );
    }

    fn double(operation: barb::float::Operation) -> barb::float::Float {
        barb::float::Float {
            format: barb::float::Format::Binary64,
            operation,
        }
    }

    fn single(operation: barb::float::Operation) -> barb::float::Float {
        barb::float::Float {
            format: barb::float::Format::Binary32,
            operation,
        }
    }

    const fn at(base: Reg, index: Option<Reg>, scale: u8) -> Address {
        Address { base, index, scale }
    }

    #[test]
    fn scalar_operations_on_memory_compute_into_their_left_operand() {
        use barb::float::Operation;
        let cell = at(Reg::Rdi, Some(Reg::R9), 3);
        assert_eq!(
            encoded(|a| a.float_load(double(Operation::Add), Reg::Xmm1, Reg::Xmm1, cell, 24)),
            [0xF2, 0x42, 0x0F, 0x58, 0x4C, 0xCF, 0x18] // addsd 24(%rdi,%r9,8), %xmm1
        );
        let high = at(Reg::R13, None, 0);
        assert_eq!(
            encoded(|a| a.float_load(double(Operation::Div), Reg::Xmm8, Reg::Xmm8, high, 0)),
            [0xF2, 0x45, 0x0F, 0x5E, 0x45, 0x00] // divsd 0(%r13), %xmm8
        );
        let frame = at(Reg::Rbp, None, 0);
        assert_eq!(
            encoded(|a| a.float_load(single(Operation::Sqrt), Reg::Xmm3, Reg::Xmm3, frame, 8)),
            [
                0x66, 0x0F, 0xEF, 0xDB, // pxor %xmm3, %xmm3
                0xF3, 0x0F, 0x51, 0x5D, 0x08, // sqrtss 8(%rbp), %xmm3
            ]
        );
    }

    #[test]
    fn scalar_operations_on_memory_take_any_result_under_vex() {
        use barb::float::Operation;
        let low = at(Reg::Rax, Some(Reg::Rcx), 3);
        assert_eq!(
            encoded(|a| a.float_load(double(Operation::Mul), Reg::Xmm2, Reg::Xmm0, low, 24)),
            [0xC5, 0xFB, 0x59, 0x54, 0xC8, 0x18] // vmulsd 24(%rax,%rcx,8), %xmm0, %xmm2
        );
        let cell = at(Reg::Rdi, Some(Reg::R9), 3);
        assert_eq!(
            encoded(|a| a.float_load(double(Operation::Add), Reg::Xmm1, Reg::Xmm2, cell, 24)),
            [0xC4, 0xA1, 0x6B, 0x58, 0x4C, 0xCF, 0x18] // vaddsd 24(%rdi,%r9,8), %xmm2, %xmm1
        );
        let high = at(Reg::R12, None, 0);
        assert_eq!(
            encoded(|a| a.float_load(single(Operation::Sub), Reg::Xmm10, Reg::Xmm9, high, 0)),
            [0xC4, 0x41, 0x32, 0x5C, 0x14, 0x24] // vsubss (%r12), %xmm9, %xmm10
        );
    }

    #[test]
    fn choices_of_floats_name_a_register_beyond_the_eighth_in_every_place() {
        let mask = |test, dst, compared, bits| encoded(|a| a.float_mask(test, dst, compared, bits));
        assert_eq!(
            mask(FloatTest::Above, Reg::Xmm1, [Reg::Xmm2, Reg::Xmm3], 64),
            [0xC5, 0xEB, 0xC2, 0xCB, 0x1E] // vcmpgt_oqsd %xmm3, %xmm2, %xmm1
        );
        assert_eq!(
            mask(FloatTest::NotAbove, Reg::Xmm9, [Reg::Xmm10, Reg::Xmm11], 32),
            [0xC4, 0x41, 0x2A, 0xC2, 0xCB, 0x1A] // vcmpngt_uqss %xmm11, %xmm10, %xmm9
        );
        let blend = |dst, mask, chosen, bits| encoded(|a| a.float_blend(dst, mask, chosen, bits));
        assert_eq!(
            blend(Reg::Xmm1, Reg::Xmm4, [Reg::Xmm3, Reg::Xmm2], 64),
            [0xC4, 0xE3, 0x69, 0x4B, 0xCB, 0x40] // vblendvpd %xmm4, %xmm3, %xmm2, %xmm1
        );
        assert_eq!(
            blend(Reg::Xmm9, Reg::Xmm12, [Reg::Xmm11, Reg::Xmm10], 32),
            [0xC4, 0x43, 0x29, 0x4A, 0xCB, 0xC0] // vblendvps %xmm12, %xmm11, %xmm10, %xmm9
        );
    }

    #[test]
    fn scalar_comparisons_read_memory() {
        let field = at(Reg::Rsi, None, 0);
        assert_eq!(
            encoded(|a| a.float_compare_load(Reg::Xmm4, field, 16, 64)),
            [0x66, 0x0F, 0x2E, 0x66, 0x10] // ucomisd 16(%rsi), %xmm4
        );
        let cell = at(Reg::Rax, Some(Reg::R10), 2);
        assert_eq!(
            encoded(|a| a.float_compare_load(Reg::Xmm12, cell, 0, 32)),
            [0x46, 0x0F, 0x2E, 0x24, 0x90] // ucomiss (%rax,%r10,4), %xmm12
        );
    }

    #[test]
    fn comparisons_read_memory_on_either_side() {
        let compare =
            |width, memory, against| encoded(|a| a.compare_memory(width, memory, against));
        let element = Memory::At(at(Reg::Rax, Some(Reg::R14), 3), 24);
        assert_eq!(
            compare(MemoryWidth::Word, element, Against::Left(Reg::R13)),
            [0x4E, 0x3B, 0x6C, 0xF0, 0x18] // cmp 24(%rax,%r14,8), %r13
        );
        assert_eq!(
            compare(MemoryWidth::Word, element, Against::Right(Reg::R13)),
            [0x4E, 0x39, 0x6C, 0xF0, 0x18] // cmp %r13, 24(%rax,%r14,8)
        );
        let field = Memory::At(at(Reg::Rcx, None, 0), 4);
        assert_eq!(
            compare(MemoryWidth::Bits32, field, Against::Right(Reg::Rdi)),
            [0x39, 0x79, 0x04] // cmp %edi, 4(%rcx)
        );
        assert_eq!(
            compare(MemoryWidth::Bits16, field, Against::Left(Reg::Rdi)),
            [0x66, 0x3B, 0x79, 0x04] // cmp 4(%rcx), %di
        );
        assert_eq!(
            compare(MemoryWidth::Byte, field, Against::Right(Reg::Rdi)),
            [0x48, 0x38, 0x79, 0x04] // cmp %dil, 4(%rcx)
        );
        let slot = Memory::Frame(crate::machine::FrameSlot::at(2));
        assert_eq!(
            compare(MemoryWidth::Word, slot, Against::Left(Reg::Rax)),
            [0x48, 0x3B, 0x44, 0x24, 0x10] // cmp 16(%rsp), %rax
        );
    }

    #[test]
    fn comparisons_of_memory_with_a_constant_are_as_short_as_it_allows() {
        let compare = |width, immediate| {
            let first = Memory::At(at(Reg::R13, None, 0), 0);
            encoded(|a| a.compare_memory(width, first, Against::Immediate(immediate)))
        };
        assert_eq!(
            compare(MemoryWidth::Byte, 0x80),
            [0x41, 0x80, 0x7D, 0, 0x80] // cmpb $0x80, (%r13)
        );
        assert_eq!(
            compare(MemoryWidth::Bits16, 1),
            [0x66, 0x41, 0x83, 0x7D, 0, 1] // cmpw $1, (%r13)
        );
        assert_eq!(
            compare(MemoryWidth::Bits32, 0x80),
            [0x41, 0x81, 0x7D, 0, 0x80, 0, 0, 0] // cmpl $0x80, (%r13)
        );
        assert_eq!(
            compare(MemoryWidth::Word, -1),
            [0x49, 0x83, 0x7D, 0, 0xFF] // cmpq $-1, (%r13)
        );
    }

    #[test]
    fn folded_forms_use_short_encodings() {
        assert_eq!(
            encoded(|a| {
                a.push_imm8(4);
                a.pop(Reg::Rcx);
                assert!(a.fold_alu_immediate(Alu::Add, Reg::Rax, Reg::Rcx, 9));
            }),
            [0x83, 0xC0, 0x04]
        );
    }

    #[test]
    fn folds_constant_multiplier() {
        // Three, five and nine are computed as an address, and a number
        // added next is its displacement.
        assert_eq!(
            encoded(|a| {
                a.push_imm8(9);
                a.pop(Reg::Rax);
                assert!(a.fold_multiply_immediate(Reg::Rcx, Reg::Rax, 32));
                a.push_imm8(100);
                a.pop(Reg::Rax);
                assert!(a.fold_alu_immediate(Alu::Add, Reg::Rcx, Reg::Rax, 32));
            }),
            [0x8D, 0x4C, 0xC9, 0x64]
        );
        // A base of `r13` has no form without a displacement.
        assert_eq!(
            encoded(|a| {
                a.push_imm8(3);
                a.pop(Reg::Rax);
                assert!(a.fold_multiply_immediate(Reg::R13, Reg::Rax, 64));
            }),
            [0x4F, 0x8D, 0x6C, 0x6D, 0x00]
        );
        // Anything else is a three-operand product.
        assert_eq!(
            encoded(|a| {
                a.push_imm8(7);
                a.pop(Reg::Rax);
                assert!(a.fold_multiply_immediate(Reg::Rdi, Reg::Rax, 8));
            }),
            [0x6B, 0xFF, 0x07]
        );
        assert_eq!(
            encoded(|a| {
                a.mov_sext_imm32(Reg::Rax, 1000);
                assert!(a.fold_multiply_immediate(Reg::R9, Reg::Rax, 64));
            }),
            [0x4D, 0x69, 0xC9, 0xE8, 0x03, 0x00, 0x00]
        );
    }

    #[test]
    fn byte_registers_avoid_legacy_high_bytes() {
        assert_eq!(
            encoded(|a| a.set_if(Condition::Below, Reg::Rsi)),
            [0x40, 0x0F, 0x92, 0xC6, 0x40, 0x0F, 0xB6, 0xF6]
        );
        assert_eq!(
            encoded(|a| a.set_if(Condition::Below, Reg::R8)),
            [0x41, 0x0F, 0x92, 0xC0, 0x45, 0x0F, 0xB6, 0xC0]
        );
    }

    #[test]
    fn high_registers_carry_rex_b() {
        assert_eq!(encoded(|a| a.pop(Reg::R11)), [0x41, 0x5B]);
        assert_eq!(encoded(|a| a.xor_self(Reg::R11)), [0x45, 0x31, 0xDB]);
    }

    /// Of the instructions a narrowing is written as, only `and` sets the
    /// flags by what it leaves.
    #[test]
    fn narrowing_sets_flags_exactly_where_it_is_an_and() {
        for bits in 0..=64 {
            for dst in [Reg::Rax, Reg::Rdx, Reg::R12] {
                let bytes = encoded(|a| a.narrow(dst, bits));
                let opcode = bytes.iter().find(|byte| **byte & 0xF0 != 0x40).copied();
                assert_eq!(
                    Narrowing::of(bits).sets_flags(),
                    matches!(opcode, Some(0x25 | 0x81 | 0x83)),
                    "narrowing {dst:?} to {bits} bits is {bytes:02X?}"
                );
            }
        }
    }

    #[test]
    fn encodes_test_of_low_bits_as_byte_test() {
        let tested = |src, bits| {
            encoded(|a| {
                a.mov_reg(Reg::Rax, src, RegisterWidth::Word);
                assert!(a.test_low_bits_of_copied(Reg::Rax, bits));
            })
        };
        assert_eq!(tested(Reg::Rdx, 1), [0xF6, 0xC2, 0x01]);
        assert_eq!(tested(Reg::Rsi, 3), [0x40, 0xF6, 0xC6, 0x07]);
        assert_eq!(tested(Reg::R9, 1), [0x41, 0xF6, 0xC1, 0x01]);
    }
}
