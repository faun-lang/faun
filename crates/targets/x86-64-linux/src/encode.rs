//! Encoding of an already selected x86-64 instruction sequence.
//!
//! Branch widths and data positions are layout facts, so symbolic labels,
//! frame slots, and data references become bytes only here.

use super::machine::{
    Address, Allocated, Alu, Condition, IndexedAddress, Inst, MemoryWidth, Reg, RegisterWidth,
    ScanDirection, ShiftDirection, SlotOffset,
};
use super::{Code, Reloc};
use barb::index::Range;

#[expect(
    clippy::too_many_lines,
    reason = "one exhaustive encoding arm per x86 target instruction"
)]
pub(crate) fn encode(program: &Allocated) -> Code {
    let mut asm = RawEncoder::default();
    let mut positions = Vec::with_capacity(program.instructions().len() + 1);
    let mut branches = Vec::new();
    let mut data_references = Vec::new();

    for inst in program.instructions() {
        positions.push(asm.here());
        match *inst {
            Inst::XorSelf { dst } => asm.xor_self(dst),
            Inst::Move { dst, src, width } => {
                asm.mov_reg(dst, src, width == RegisterWidth::Word);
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
            Inst::Shift {
                direction,
                dst,
                by,
                bits,
            } => asm.shift(direction, dst, by, bits),
            Inst::ShiftByCount { direction, dst } => asm.shift_by_count(direction, dst),
            Inst::RotateLeft { dst, bits, by } => asm.rotate_left(dst, bits, by),
            Inst::Multiply { dst, src } => asm.multiply(dst, src),
            Inst::BitScan {
                direction,
                dst,
                src,
                width,
            } => asm.bit_scan(direction, dst, src, width == RegisterWidth::Word),
            Inst::PopCount { dst, src, width } => {
                asm.pop_count(dst, src, width == RegisterWidth::Word);
            }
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
            Inst::Add3 {
                dst,
                base,
                index,
                plus,
            } => asm.add3(dst, base, index, plus),
            Inst::FloatCompare { left, right, bits } => {
                asm.step();
                if bits == 64 {
                    asm.emit(&[0x66]);
                }
                asm.rex(false, Some(left), right);
                asm.emit(&[0x0f, 0x2e, modrm(left, right)]);
            }
            Inst::Float {
                float,
                dst,
                left,
                right,
            } => asm.float(float, dst, left, right),
            Inst::Divide(width) => asm.divide(width),
            Inst::MultiplyWide => asm.multiply_wide(),
            Inst::Increment { dst } => {
                asm.step();
                asm.rex(true, None, dst);
                asm.emit(&[0xFF, 0xC0 | dst.low()]);
            }
            Inst::Syscall => asm.fixed(&[0x0F, 0x05]),
            Inst::Halt => asm.fixed(&[0xF4]),
            Inst::LoadStack { dst, displacement } => asm.slot(0x8B, dst, displacement),
            Inst::LoadStackNarrow {
                dst,
                displacement,
                bits,
            } => asm.load_stack_narrow(dst, displacement, bits),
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
            Inst::LoadDataAddress { dst, data } => {
                let step = asm.lea_rip(dst);
                data_references.push((step, data));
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

    let (bytes, raw_positions) = asm.finish();
    let functions = program
        .functions()
        .map(|(function, at)| (function, raw_positions[positions[at]]))
        .collect();
    let relocs = data_references
        .into_iter()
        .map(|(step, data)| Reloc {
            // The displacement is the last four bytes of the instruction.
            offset: raw_positions[step + 1] - 4,
            data,
        })
        .collect();
    Code {
        bytes,
        relocs,
        functions,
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

/// One step the lowering asked for, before anything says where it sits.
///
/// Everything but a jump is the same bytes wherever it lands, so it is kept
/// as the bytes it is. A jump is not: how far it reaches decides whether it
/// spends one byte on the displacement or four, and how far it reaches is
/// not known until everything before it has a width.
enum RawInst {
    Fixed(Range),
    Jump {
        cc: Option<u8>,
        to: Option<usize>,
    },
    /// There is no short form of a call, so this is always a full
    /// displacement and never has to be measured.
    Call {
        to: Option<usize>,
    },
}

impl RawInst {
    /// What it costs, given whether a jump was found to need four bytes.
    fn len(&self, far: bool) -> usize {
        match *self {
            Self::Fixed(bytes) => bytes.len(),
            Self::Call { .. } => 5,
            // `EB cb` against `E9 cd`, and `7x cb` against `0F 8x cd`: the
            // near forms are a byte of opcode and a byte of displacement
            // either way, and only the far ones differ.
            Self::Jump { cc: None, .. } if far => 5,
            Self::Jump { cc: Some(_), .. } if far => 6,
            Self::Jump { .. } => 2,
        }
    }
}

#[derive(Default)]
struct RawEncoder {
    /// The steps, in the order they were asked for.
    insts: Vec<RawInst>,
    /// Every fixed step's bytes, end to end.
    pool: Vec<u8>,
    /// Where the step now being written began, if one is open.
    open: Option<usize>,
}

impl RawEncoder {
    /// Close whatever step was being written, keeping what it wrote.
    fn close(&mut self) {
        if let Some(start) = self.open.take()
            && self.pool.len() > start
        {
            self.insts
                .push(RawInst::Fixed(Range::of(start, self.pool.len() - start)));
        }
    }

    /// Close the step being written and begin another. Every method below
    /// starts with this, which is what makes a step a step.
    fn step(&mut self) {
        self.close();
        self.open = Some(self.pool.len());
    }

    /// Where every step lands, and the bytes they come to.
    ///
    /// A jump spends one byte on its displacement where it reaches and
    /// four where it does not, and shortening one can pull another into
    /// reach. So the widths are settled first, by measuring rather than by
    /// writing anything: every jump starts near, and any found not to
    /// reach is widened and the measuring done again. A jump only ever
    /// widens, so this settles.
    ///
    /// # Panics
    ///
    /// If a jump was never aimed, or reaches further than two gigabytes.
    fn finish(mut self) -> (Vec<u8>, Vec<usize>) {
        self.close();
        let (far, at) = self.settle_widths();
        let mut bytes = Vec::with_capacity(at.last().copied().unwrap_or(0));
        for (id, inst) in self.insts.iter().enumerate() {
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
                    let from = at[id] + inst.len(far[id]);
                    let step = i64::try_from(at[to]).expect("a reachable offset")
                        - i64::try_from(from).expect("a reachable offset");
                    match (cc, far[id]) {
                        (None, false) => bytes.push(0xEB),
                        (None, true) => bytes.push(0xE9),
                        (Some(cc), false) => bytes.push(0x70 | cc),
                        (Some(cc), true) => bytes.extend_from_slice(&[0x0F, 0x80 | cc]),
                    }
                    if far[id] {
                        let step = i32::try_from(step).expect("a jump within 2 GiB");
                        bytes.extend_from_slice(&step.to_le_bytes());
                    } else {
                        let step = i8::try_from(step).expect("a jump that reaches");
                        bytes.push(step.cast_unsigned());
                    }
                }
            }
        }
        (bytes, at)
    }

    /// Which jumps need four bytes of displacement, and where every step
    /// lands once they have them.
    ///
    /// # Panics
    ///
    /// If a jump was never aimed.
    fn settle_widths(&self) -> (Vec<bool>, Vec<usize>) {
        let len = |id: usize, far| self.insts[id].len(far);
        faun_core::targets::code::settled(self.insts.len(), len, |at, id| {
            let RawInst::Jump { to, .. } = self.insts[id] else {
                return false;
            };
            let to = to.expect("every jump is aimed");
            let from = at[id] + self.insts[id].len(false);
            let step = i64::try_from(at[to]).expect("a reachable offset")
                - i64::try_from(from).expect("a reachable offset");
            i8::try_from(step).is_err()
        })
    }

    /// The shortest zeroing, and it clears all 64 bits despite naming the
    /// 32-bit half.
    fn xor_self(&mut self, dst: Reg) {
        self.step();
        self.rex(false, Some(dst), dst);
        self.emit(&[0x31, modrm(dst, dst)]);
    }

    /// `xchg left, right` at a word's width: one byte shorter where one of
    /// them is `rax`.
    fn exchange(&mut self, left: Reg, right: Reg) {
        self.step();
        let (left, right) = if right == Reg::Rax {
            (right, left)
        } else {
            (left, right)
        };
        if left == Reg::Rax {
            self.rex(true, None, right);
            self.emit(&[0x90 | right.low()]);
        } else {
            self.rex(true, Some(left), right);
            self.emit(&[0x87, modrm(left, right)]);
        }
    }

    fn mov_reg(&mut self, dst: Reg, src: Reg, wide: bool) {
        self.step();
        match (dst.is_xmm(), src.is_xmm()) {
            (false, false) => {
                self.rex(wide, Some(src), dst);
                self.emit(&[0x89, modrm(src, dst)]);
            }
            (true, false) => {
                self.emit(&[0x66]);
                self.rex(wide, Some(dst), src);
                self.emit(&[0x0F, 0x6E, modrm(dst, src)]);
            }
            (false, true) => {
                self.emit(&[0x66]);
                self.rex(wide, Some(src), dst);
                self.emit(&[0x0F, 0x7E, modrm(src, dst)]);
            }
            (true, true) => {
                if src != dst {
                    self.rex(false, Some(dst), src);
                    self.emit(&[0x0F, 0x28, modrm(dst, src)]);
                }
                if !wide {
                    // Truncate without a GPR scratch, including self copies.
                    for extension in [6, 2] {
                        self.emit(&[0x66]);
                        self.rex(false, None, dst);
                        self.emit(&[0x0F, 0x73, 0xC0 | (extension << 3) | dst.low(), 32]);
                    }
                }
            }
        }
    }

    /// One step of bytes that are the same wherever it lands: a push of a
    /// byte, which sign-extends to a full 64-bit stack slot, a `syscall`, a
    /// `hlt` or a `ret`.
    fn fixed(&mut self, bytes: &[u8]) {
        self.step();
        self.emit(bytes);
    }

    fn push_reg(&mut self, src: Reg) {
        self.step();
        self.rex(false, None, src);
        self.emit(&[0x50 + src.low()]);
    }

    /// `call` through `target`: `FF /2`.
    fn call_register(&mut self, target: Reg) {
        self.step();
        self.rex(false, None, target);
        self.emit(&[0xFF, 0xD0 | target.low()]);
    }

    fn pop(&mut self, dst: Reg) {
        self.step();
        self.rex(false, None, dst);
        self.emit(&[0x58 + dst.low()]);
    }

    /// Zero-extends to 64 bits.
    fn mov_imm32(&mut self, dst: Reg, value: u32) {
        self.step();
        self.rex(false, None, dst);
        self.emit(&[0xB8 + dst.low()]);
        self.emit(&value.to_le_bytes());
    }

    /// Sign-extended to 64 bits, for negative constants.
    fn mov_sext_imm32(&mut self, dst: Reg, value: i32) {
        self.step();
        // ModRM.reg holds the opcode extension /0, not a register.
        self.rex(true, None, dst);
        self.emit(&[0xC7, modrm(Reg::Rax, dst)]);
        self.emit(&value.to_le_bytes());
    }

    /// The only form that carries a full 64-bit value.
    fn mov_imm64(&mut self, dst: Reg, value: u64) {
        self.step();
        self.emit(&[0x48 | u8::from(dst.is_extended()), 0xB8 + dst.low()]);
        self.emit(&value.to_le_bytes());
    }

    /// `dst = [base + disp]` and its mirror, in whole words.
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

    /// `dst = [base + index + disp]`, zero-extended from a narrower width as
    /// [`Self::load_byte`] and the rest are.
    fn load_indexed(&mut self, width: MemoryWidth, dst: Reg, address: IndexedAddress, disp: i32) {
        self.step();
        match width {
            MemoryWidth::Byte => self.emit_indexed(&[0x0F, 0xB6], true, dst, address, disp),
            MemoryWidth::Bits16 => self.emit_indexed(&[0x0F, 0xB7], true, dst, address, disp),
            MemoryWidth::Bits32 if dst.is_xmm() => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x0F, 0x6E], false, dst, address, disp);
            }
            MemoryWidth::Bits32 => self.emit_indexed(&[0x8B], false, dst, address, disp),
            MemoryWidth::Word if dst.is_xmm() => {
                self.emit(&[0xF3]);
                self.emit_indexed(&[0x0F, 0x7E], false, dst, address, disp);
            }
            MemoryWidth::Word => self.emit_indexed(&[0x8B], true, dst, address, disp),
        }
    }

    /// `[base + index + disp] = src`, at the widths [`Self::store_byte`]
    /// and the rest write. A byte store asks for a `REX` prefix whatever
    /// else it needs, so that `sil` and `dil` are not read as `dh` and `bh`.
    fn store_indexed(&mut self, width: MemoryWidth, src: Reg, address: IndexedAddress, disp: i32) {
        self.step();
        match width {
            MemoryWidth::Byte => self.emit_indexed(&[0x88], true, src, address, disp),
            MemoryWidth::Bits16 => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x89], false, src, address, disp);
            }
            MemoryWidth::Bits32 if src.is_xmm() => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x0F, 0x7E], false, src, address, disp);
            }
            MemoryWidth::Bits32 => self.emit_indexed(&[0x89], false, src, address, disp),
            MemoryWidth::Word if src.is_xmm() => {
                self.emit(&[0x66]);
                self.emit_indexed(&[0x0F, 0xD6], false, src, address, disp);
            }
            MemoryWidth::Word => self.emit_indexed(&[0x89], true, src, address, disp),
        }
    }

    /// `[base + index + disp] = immediate`, `C6 /0` for a byte and `C7 /0`
    /// for the rest, the number after the address in as many bytes as are
    /// stored, and no more than four of a word's.
    fn store_immediate(&mut self, width: MemoryWidth, address: Address, disp: i32, immediate: i32) {
        let Address { base, index, scale } = address;
        self.step();
        let (opcode, wide, bytes) = match width {
            MemoryWidth::Byte => (0xC6, false, 1),
            MemoryWidth::Bits16 => {
                self.emit(&[0x66]);
                (0xC7, false, 2)
            }
            MemoryWidth::Bits32 => (0xC7, false, 4),
            MemoryWidth::Word => (0xC7, true, 4),
        };
        // The register field holds the opcode extension /0, not a register.
        if let Some(index) = index {
            self.emit_indexed(
                &[opcode],
                wide,
                Reg::Rax,
                IndexedAddress { base, index, scale },
                disp,
            );
        } else {
            self.rex(wide, None, base);
            self.emit_address(&[opcode], Reg::Rax, base, disp);
        }
        self.emit(&immediate.to_le_bytes()[..bytes]);
    }

    /// An operation on `reg` and `[base + index * 2^scale + disp]`,
    /// through a `SIB` byte; `wide` asks for `REX.W`.
    fn emit_indexed(
        &mut self,
        opcode: &[u8],
        wide: bool,
        reg: Reg,
        address: IndexedAddress,
        disp: i32,
    ) {
        let IndexedAddress { base, index, scale } = address;
        debug_assert!(scale <= 3, "a scaled index multiplies by eight at most");
        let rex = (u8::from(wide) << 3)
            | (u8::from(reg.is_extended()) << 2)
            | (u8::from(index.is_extended()) << 1)
            | u8::from(base.is_extended());
        if rex != 0 {
            self.emit(&[0x40 | rex]);
        }
        self.emit(opcode);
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

    /// The low byte, zero-extended on the way in.
    fn load_byte(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit_memory(&[0x0F, 0xB6], dst, base, disp);
    }

    fn store_byte(&mut self, src: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit_memory(&[0x88], src, base, disp);
    }

    /// Two bytes, zero-extended on the way in.
    fn load_bits16(&mut self, dst: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit_memory(&[0x0F, 0xB7], dst, base, disp);
    }

    /// The low two bytes, which the operand-size prefix asks for.
    fn store_bits16(&mut self, src: Reg, base: Reg, disp: i32) {
        self.step();
        self.emit(&[0x66]);
        self.emit_memory_narrow(&[0x89], src, base, disp);
    }

    /// Four bytes: a 32-bit move zero-extends what it writes.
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
        self.rex(true, Some(reg), base);
        self.emit_address(opcode, reg, base, disp);
    }

    /// The same with no `REX.W`, for an operand narrower than a word.
    fn emit_memory_narrow(&mut self, opcode: &[u8], reg: Reg, base: Reg, disp: i32) {
        self.rex(false, Some(reg), base);
        self.emit_address(opcode, reg, base, disp);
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

    /// `dst` explicitly taken modulo two to the `bits`, including odd widths.
    fn narrow(&mut self, dst: Reg, bits: u16) {
        self.step();
        match bits {
            0 => {
                self.rex(false, Some(dst), dst);
                self.emit(&[0x31, modrm(dst, dst)]);
            }
            8 => {
                self.rex_byte(Some(dst), dst);
                self.emit(&[0x0F, 0xB6, modrm(dst, dst)]);
            }
            16 => {
                self.rex(false, Some(dst), dst);
                self.emit(&[0x0F, 0xB7, modrm(dst, dst)]);
            }
            32 => {
                self.rex(false, Some(dst), dst);
                self.emit(&[0x89, modrm(dst, dst)]);
            }
            64 => {}
            1..=7 => {
                self.rex(false, None, dst);
                self.emit(&[0x83, 0xE0 | dst.low(), (1u8 << bits) - 1]);
            }
            9..=31 => {
                if dst == Reg::Rax {
                    self.emit(&[0x25]);
                } else {
                    self.rex(false, None, dst);
                    self.emit(&[0x81, 0xE0 | dst.low()]);
                }
                self.emit(&((1u32 << bits) - 1).to_le_bytes());
            }
            33..=63 => {
                let by = u8::try_from(64 - bits).expect("a register shift");
                self.emit_shift(ShiftDirection::Left, dst, by, 64);
                self.emit_shift(ShiftDirection::Right, dst, by, 64);
            }
            other => panic!("no {other}-bit form on this target"),
        }
    }

    /// `dst` with its bits moved `by` places, which is a product or quotient
    /// by a power of two.
    fn shift(&mut self, direction: ShiftDirection, dst: Reg, by: u8, bits: u16) {
        self.step();
        self.emit_shift(direction, dst, by, bits);
    }

    /// The bytes of one shift, opening no instruction of its own, so that a
    /// pair of them can stand as the one thing they are written for.
    ///
    /// One place has a form of its own that carries no distance, and it is
    /// the common one: a doubling is a shift by one, and that form is as
    /// short as the addition it stands in for.
    fn emit_shift(&mut self, direction: ShiftDirection, dst: Reg, by: u8, bits: u16) {
        let extension = match direction {
            ShiftDirection::Left => 4,
            ShiftDirection::Right => 5,
        };
        self.rex(bits > 32, None, dst);
        let operand = 0xC0 | (extension << 3) | dst.low();
        if by == 1 {
            self.emit(&[0xD1, operand]);
        } else {
            self.emit(&[0xC1, operand, by]);
        }
    }

    /// `dst` moved by `cl` places, at a word's width, so a distance up to
    /// the word's is the distance itself.
    fn shift_by_count(&mut self, direction: ShiftDirection, dst: Reg) {
        self.step();
        let extension = match direction {
            ShiftDirection::Left => 4,
            ShiftDirection::Right => 5,
        };
        self.rex(true, None, dst);
        self.emit(&[0xD3, 0xC0 | (extension << 3) | dst.low()]);
    }

    fn rotate_left(&mut self, dst: Reg, bits: u16, by: Option<u8>) {
        self.step();
        if bits == 16 {
            self.emit(&[0x66]);
        }
        if bits == 8 {
            self.rex_byte(None, dst);
        } else {
            self.rex(bits == 64, None, dst);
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

    /// The low 64 bits of `dst * src`, leaving every other register alone.
    /// `bsf dst, src` or `bsr dst, src`.
    fn bit_scan(&mut self, direction: ScanDirection, dst: Reg, src: Reg, wide: bool) {
        self.step();
        self.rex(wide, Some(dst), src);
        let opcode = match direction {
            ScanDirection::Forward => 0xBC,
            ScanDirection::Reverse => 0xBD,
        };
        self.emit(&[0x0F, opcode, modrm(dst, src)]);
    }

    /// `popcnt dst, src`, whose mandatory prefix comes before any REX.
    fn pop_count(&mut self, dst: Reg, src: Reg, wide: bool) {
        self.step();
        self.emit(&[0xF3]);
        self.rex(wide, Some(dst), src);
        self.emit(&[0x0F, 0xB8, modrm(dst, src)]);
    }

    fn multiply(&mut self, dst: Reg, src: Reg) {
        self.step();
        self.rex(true, Some(dst), src);
        self.emit(&[0x0F, 0xAF, 0xC0 | (dst.low() << 3) | src.low()]);
    }

    /// The low bits of `src * immediate` in `dst`, at a word's width where
    /// `bits` needs one and at thirty-two otherwise.
    fn multiply_immediate(&mut self, dst: Reg, src: Reg, immediate: i32, bits: u16) {
        self.step();
        self.rex(bits > 32, Some(dst), src);
        if let Ok(immediate) = i8::try_from(immediate) {
            self.emit(&[0x6B, modrm(dst, src), immediate.cast_unsigned()]);
        } else {
            self.emit(&[0x69, modrm(dst, src)]);
            self.emit(&immediate.to_le_bytes());
        }
    }

    /// `lea dst, [base + index + plus]`, through a scaled-index byte so that
    /// any base, `rsp` and `r12` among them, takes the same form; an index of
    /// `rsp`'s number there means none.
    fn add3(&mut self, dst: Reg, base: Reg, index: Option<Reg>, plus: i32) {
        self.step();
        let index_extended = index.is_some_and(Reg::is_extended);
        let rex = 0b1000
            | (u8::from(dst.is_extended()) << 2)
            | (u8::from(index_extended) << 1)
            | u8::from(base.is_extended());
        self.emit(&[0x40 | rex]);
        // A base of `rbp` or `r13` has no form without a displacement.
        let (mode, displacement) = match i8::try_from(plus) {
            Ok(0) if base.low() != 5 => (0b00, Vec::new()),
            Ok(small) => (0b01, vec![small.cast_unsigned()]),
            Err(_) => (0b10, plus.to_le_bytes().to_vec()),
        };
        match index {
            // A base alone names itself in the ModRM byte, except `rsp` or
            // `r12`, whose number there says a SIB byte follows.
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

    /// `lea dst, [src + src * (times - 1) + plus]`.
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

    /// Compute a scalar result in its allocated XMM register. Every value
    /// has a canonical low 64-bit word, including zero above binary32 bits.
    fn float(&mut self, float: barb::float::Float, dst: Reg, left: Reg, right: Option<Reg>) {
        use barb::float::{Format, Operation};
        self.step();
        let wide = float.format == Format::Binary64;
        if !wide && float.operation == Operation::Sqrt && dst != left {
            // sqrtss leaves destination bits 32..127 untouched. They must
            // not leak into a later word spill or integer bit observation.
            self.emit(&[0x66]);
            self.rex(false, Some(dst), dst);
            self.emit(&[0x0F, 0xEF, modrm(dst, dst)]);
        }
        let opcode = match float.operation {
            Operation::Add => 0x58,
            Operation::Mul => 0x59,
            Operation::Sub => 0x5C,
            Operation::Div => 0x5E,
            Operation::Sqrt => 0x51,
        };
        let source = right.unwrap_or(left);
        self.emit(&[if wide { 0xF2 } else { 0xF3 }]);
        self.rex(false, Some(dst), source);
        self.emit(&[0x0F, opcode, modrm(dst, source)]);
    }

    /// `mul rcx`: the unsigned product of RAX and RCX, high in RDX.
    fn multiply_wide(&mut self) {
        self.step();
        self.emit(&[0x48, 0xF7, 0xE1]);
    }

    /// Unsigned quotient in (E)AX and remainder in (E)DX.
    fn divide(&mut self, width: RegisterWidth) {
        self.step();
        if width == RegisterWidth::Word {
            self.emit(&[0x48]);
        }
        self.emit(&[0xF7, 0xF1]);
    }

    fn load_stack_narrow(&mut self, dst: Reg, disp: u32, bits: u16) {
        self.step();
        let mode = match disp {
            0 => 0x00,
            1..=0x7F => 0x40,
            _ => 0x80,
        };
        self.rex(false, Some(dst), Reg::Rax);
        self.emit(&[
            0x0F,
            if bits == 8 { 0xB6 } else { 0xB7 },
            mode | (dst.low() << 3) | 4,
            0x24,
        ]);
        match mode {
            0x00 => {}
            0x40 => self.emit(&[disp.to_le_bytes()[0]]),
            _ => self.emit(&disp.to_le_bytes()),
        }
    }

    /// A load from a stack slot, `0x8B`, or a store to one, `0x89`. The
    /// `ModRM` mode says how much displacement follows, so a slot near the
    /// stack pointer costs less to reach than a distant one; an `rm` of 100
    /// means a SIB byte follows, and 0x24 is rsp as the base with no index.
    fn slot(&mut self, opcode: u8, reg: Reg, disp: u32) {
        self.step();
        let mode = match disp {
            0 => 0x00,
            1..=0x7F => 0x40,
            _ => 0x80,
        };
        if reg.is_xmm() {
            self.emit(&[if opcode == 0x8B { 0xF3 } else { 0x66 }]);
            self.rex(false, Some(reg), Reg::Rsp);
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

    /// `dst = dst op src`, in the narrowest form that leaves nought above
    /// the bits it answers. The eight- and sixteen-bit forms write only
    /// their own half of the register and are no use for that; the
    /// thirty-two-bit one zero-extends into the whole of it, which is both
    /// shorter than the sixty-four-bit form and what keeps a value holding
    /// nothing above what it needs.
    fn alu_sized(&mut self, opcode: u8, dst: Reg, src: Reg, bits: u16) {
        self.step();
        self.rex(bits > 32, Some(src), dst);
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
        self.rex(bits > 32, None, dst);
        let operand = 0xC0 | (extension << 3) | dst.low();
        if let Ok(immediate) = i8::try_from(immediate) {
            self.emit(&[0x83, operand, immediate.cast_unsigned()]);
        } else {
            self.emit(&[0x81, operand]);
            self.emit(&immediate.to_le_bytes());
        }
    }

    /// `dst = 1` when the flags satisfy `cc`, else 0, zero-extended.
    fn set_if(&mut self, cc: u8, dst: Reg) {
        self.step();
        self.rex_byte(None, dst);
        self.emit(&[0x0F, 0x90 | cc, 0xC0 | dst.low()]);
        self.rex_byte(Some(dst), dst);
        self.emit(&[0x0F, 0xB6, modrm(dst, dst)]);
    }

    /// The displacement is measured from the end of this instruction, and
    /// its offset is returned. `REX.W` is not optional: without it the
    /// address truncates to 32 bits, which ASLR makes fatal.
    /// Answers which step it is. What fills the hole is the layout rather
    /// than [`RawEncoder::patch`], so what a caller keeps is the step, and
    /// where in the file it lands is read off the finished positions.
    fn lea_rip(&mut self, dst: Reg) -> usize {
        self.step();
        self.rex(true, Some(dst), Reg::Rax);
        self.emit(&[0x8D, (dst.low() << 3) | 5]);
        self.emit(&[0; 4]);
        self.insts.len()
    }

    /// Leaves a hole for [`RawEncoder::patch`], like any other displacement.
    /// There is no short form of a call, so this is always a full
    /// displacement.
    fn call(&mut self) -> usize {
        self.close();
        self.insts.push(RawInst::Call { to: None });
        self.insts.len() - 1
    }

    /// `sub rsp` or `add rsp`, opening or closing a frame, which differ
    /// only in their `ModRM`. The sign-extended byte form takes three bytes
    /// fewer, so a small frame uses it.
    fn adjust_rsp(&mut self, modrm: u8, bytes: u32) {
        self.step();
        if let Ok(small) = i8::try_from(bytes) {
            self.emit(&[0x48, 0x83, modrm, small.cast_unsigned()]);
        } else {
            self.emit(&[0x48, 0x81, modrm]);
            self.emit(&bytes.to_le_bytes());
        }
    }

    /// Unconditional, or taken when the flags satisfy `cc`: which step it
    /// is, for saying later where it goes.
    fn branch(&mut self, cc: Option<u8>) -> usize {
        self.close();
        self.insts.push(RawInst::Jump { cc, to: None });
        self.insts.len() - 1
    }

    /// Which step comes next, for aiming a jump at it.
    fn here(&mut self) -> usize {
        self.close();
        self.open = Some(self.pool.len());
        self.insts.len()
    }

    /// Where a jump goes, said once there is something to aim it at.
    ///
    /// # Panics
    ///
    /// If what was handed over is not a jump.
    fn patch(&mut self, jump: usize, target: usize) {
        let (RawInst::Jump { to, .. } | RawInst::Call { to }) = &mut self.insts[jump] else {
            panic!("only a jump or a call goes anywhere");
        };
        *to = Some(target);
    }

    /// `reg` is `None` for the forms with no `ModRM` byte. Omitted entirely
    /// when every bit would be zero.
    fn rex(&mut self, wide: bool, reg: Option<Reg>, rm: Reg) {
        let reg = reg.is_some_and(Reg::is_extended);
        let bits = (u8::from(wide) << 3) | (u8::from(reg) << 2) | u8::from(rm.is_extended());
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

fn modrm(reg: Reg, rm: Reg) -> u8 {
    0xC0 | (reg.low() << 3) | rm.low()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::AllocatedBuilder;

    fn encoded(build: impl FnOnce(&mut AllocatedBuilder)) -> Vec<u8> {
        let mut instructions = AllocatedBuilder::default();
        build(&mut instructions);
        encode(&instructions.finish().unwrap()).bytes
    }

    /// A swap is `xchg`, one byte shorter where one side is `rax`:
    /// `xchg %rax,%r14`, `xchg %rcx,%r12` and `xchg %rdx,%rsi`.
    #[test]
    fn a_swap_of_two_registers_is_one_exchange() {
        let swap = |left, right| encoded(|a| a.exchange(left, right));
        assert_eq!(swap(Reg::R14, Reg::Rax), [0x49, 0x96]);
        assert_eq!(swap(Reg::Rax, Reg::R14), [0x49, 0x96]);
        assert_eq!(swap(Reg::Rcx, Reg::R12), [0x49, 0x87, 0xCC]);
        assert_eq!(swap(Reg::Rdx, Reg::Rsi), [0x48, 0x87, 0xD6]);
    }

    /// A sum of a base and a number takes no SIB byte but where the base is
    /// `rsp` or `r12`: `lea 0x1(%rdx),%rcx`, `lea 0x0(%r13),%rax`, `lea
    /// 0x8(%r12),%rax` and `lea 0x100(%rsp),%rdi`.
    #[test]
    fn a_base_and_a_number_add_without_a_sib_byte_where_they_can() {
        let add = |dst, base, plus| encoded(|a| a.add3(dst, base, None, plus));
        assert_eq!(add(Reg::Rcx, Reg::Rdx, 1), [0x48, 0x8D, 0x4A, 0x01]);
        assert_eq!(add(Reg::Rax, Reg::R13, 0), [0x49, 0x8D, 0x45, 0x00]);
        assert_eq!(add(Reg::Rax, Reg::R12, 8), [0x49, 0x8D, 0x44, 0x24, 0x08]);
        assert_eq!(
            add(Reg::Rdi, Reg::Rsp, 0x100),
            [0x48, 0x8D, 0xBC, 0x24, 0x00, 0x01, 0x00, 0x00]
        );
    }

    /// A sum of `r13` and another register stands with the other as its
    /// base, which takes no displacement of nought: `lea (%r12,%r13,1),%rax`.
    #[test]
    fn a_sum_of_r13_and_another_register_takes_no_displacement() {
        assert_eq!(
            encoded(|a| a.add3(Reg::Rax, Reg::R13, Some(Reg::R12), 0)),
            [0x4B, 0x8D, 0x04, 0x2C]
        );
    }

    /// A load adding its index: `movzbq 0x38(%rax,%r10,1),%rax`, `mov
    /// 0x38(%rdi,%r10,1),%rdx`, and a base of `r13`, which has no form
    /// without a displacement.
    #[test]
    fn an_indexed_load_adds_its_index_through_a_sib_byte() {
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

    /// A store adding its index mirrors the load: `mov %rdx,0x38(%rdi,%r10,1)`,
    /// `mov %sil,(%rax,%rcx,1)`, which needs a `REX` prefix to name `sil`,
    /// and `mov %ax,(%r13,%rcx,1)`, the operand-size prefix ahead of `REX`.
    #[test]
    fn an_indexed_store_adds_its_index_through_a_sib_byte() {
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

    /// An index shifted up is read through the scale of the `SIB` byte:
    /// `mov 0x38(%r13,%r9,8),%r13`, `movzbq 0x38(%rsi,%rdx,2),%rax`,
    /// `mov %rdx,(%rdi,%r10,4)` and `movb $7,(%rax,%rcx,4)`.
    #[test]
    fn a_scaled_index_is_shifted_in_the_sib_byte() {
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

    /// A number stored as itself: `movb $7,(%rax,%rcx,1)`, `movq $-1,8(%rdi)`
    /// and `movw $0x1234,(%r12)`.
    #[test]
    fn a_stored_number_follows_its_address() {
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
        assert_eq!(
            encoded(|a| a.divide(RegisterWidth::Word)),
            [0x48, 0xF7, 0xF1]
        );
        assert_eq!(encoded(|a| a.divide(RegisterWidth::Low32)), [0xF7, 0xF1]);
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

    /// `popcnt`'s mandatory prefix comes before the REX byte.
    #[test]
    fn bit_scans_and_counts_encode_at_both_widths() {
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
    fn scalar_sse_operands_encode_at_both_widths() {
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

    #[test]
    fn folded_ladder_forms_use_the_short_encodings() {
        assert_eq!(
            encoded(|a| {
                a.load_stack(Reg::Rax, 0);
                a.narrow(Reg::Rax, 8);
            }),
            [0x0F, 0xB6, 0x04, 0x24]
        );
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
    fn a_known_multiplier_is_taken_into_the_instruction() {
        // Three, five and nine are an address worked out, and a number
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
    fn byte_registers_that_need_rex_never_name_legacy_high_bytes() {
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
}
