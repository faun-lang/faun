//! Writes instructions, usually one for each method.
//!
//! The methods in [`folds`] can replace the instructions before with shorter
//! ones. [`Contents`] tracks which registers hold a known constant, so that
//! [`Assembler::materialize`] can use it again.

mod folds;

use faun_machine::ir::{DataId, FunctionId, Line};
use faun_machine::targets::code::Code;

use super::contents::{Contents, Known};
use super::{
    Address, Against, Allocated, Alu, Bitwise, ByteVector, Condition, Constants, FloatTest,
    FrameSlot, IndexedAddress, Inst, Label, Lanes, Memory, MemoryWidth, Packed, Reg, RegisterWidth,
    ScanDirection, ShiftDirection, StringMove,
};

#[derive(Clone, Debug, Default)]
pub(crate) struct Assembler {
    code: Code<Inst>,
    functions: Vec<(FunctionId, Label)>,
    /// What the registers hold after the last instruction.
    contents: Contents,
    runs: Runs,
}

/// How often the code being written runs. A small constant takes fewer bytes
/// as a push and a pop, which are slower than one move.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Runs {
    #[default]
    Once,
    Repeatedly,
}

impl Assembler {
    pub(crate) fn label(&mut self) -> Label {
        self.code.label()
    }

    /// # Panics
    ///
    /// If the label is already bound, or was made by another assembler.
    pub(crate) fn bind(&mut self, label: Label) {
        // The registers can hold anything else after a jump to the label.
        self.contents = Contents::default();
        self.code.bind(label);
    }

    /// Writes code that a jump skips if `condition` holds.
    ///
    /// Unlike after [`Self::bind`], a register that `skipped` doesn't change
    /// still has a known value.
    pub(crate) fn unless(&mut self, condition: Condition, skipped: impl FnOnce(&mut Self)) {
        let end = self.label();
        self.jump_if(condition, end);
        let before = self.contents.clone();
        skipped(self);
        self.contents.keep_common(&before);
        self.code.bind(end);
    }

    /// Writes code that runs `then` if `condition` holds and `otherwise` if
    /// not.
    pub(crate) fn choose(
        &mut self,
        condition: Condition,
        then: impl FnOnce(&mut Self),
        otherwise: impl FnOnce(&mut Self),
    ) {
        let (holds, end) = (self.label(), self.label());
        self.jump_if(condition, holds);
        let before = self.contents.clone();
        otherwise(self);
        self.jump(end);
        let after_otherwise = std::mem::replace(&mut self.contents, before);
        self.code.bind(holds);
        then(self);
        self.contents.keep_common(&after_otherwise);
        self.code.bind(end);
    }

    pub(crate) fn starts(&mut self, function: FunctionId, label: Label) {
        self.functions.push((function, label));
    }

    /// # Errors
    /// Returns one if a label is not bound, or if x86-64 has no such
    /// instruction.
    pub(crate) fn finish(self) -> Result<Allocated, String> {
        if let Some((label, _)) = self.code.labels().find(|(_, position)| position.is_none()) {
            return Err(format!("x86 label l{} is not bound", label.index()));
        }
        let mut code = self.code;
        crate::jumps::finish(&mut code);
        let program = Allocated {
            code,
            functions: self.functions,
            constants: Constants::default(),
        };
        program.verify()?;
        Ok(program)
    }

    pub(crate) fn push(&mut self, inst: Inst) {
        self.contents.update(&inst);
        self.code.push(inst);
    }

    /// Sets how often the code after this runs.
    pub(crate) const fn write_for(&mut self, runs: Runs) {
        self.runs = runs;
    }

    /// Sets `dst` to `value`, by a copy if another register holds it.
    pub(crate) fn materialize(&mut self, dst: Reg, value: u64) {
        let known = Known::Integer(value);
        if self.contents.of(dst) == Some(known) {
            return;
        }
        match self.contents.register_with(known) {
            Some(source) if value != 0 => {
                let width = RegisterWidth::holding(value);
                self.mov_reg(dst, source, width);
            }
            _ => self.materialize_afresh(dst, value),
        }
    }

    /// Sets `dst` to zero with a `mov`, because `xor` would change the flags.
    pub(crate) fn zero_keeping_flags(&mut self, dst: Reg) {
        if self.contents.of(dst) != Some(Known::Integer(0)) {
            self.mov_imm32(dst, 0);
        }
    }

    /// Sets `dst` to `value` without a copy, so that a fold can remove the
    /// instruction and use the value in its place.
    pub(crate) fn materialize_afresh(&mut self, dst: Reg, value: u64) {
        let known = Known::Integer(value);
        if self.contents.of(dst) == Some(known) {
            return;
        }
        if value == 0 {
            self.xor_self(dst);
        } else if self.runs == Runs::Once
            && let Ok(small) = i8::try_from(value.cast_signed())
        {
            self.push_imm8(small);
            self.pop(dst);
            self.contents.set(dst, Some(known));
        } else if let Ok(unsigned) = u32::try_from(value) {
            self.mov_imm32(dst, unsigned);
        } else if let Ok(signed) = i32::try_from(value.cast_signed()) {
            self.mov_sext_imm32(dst, signed);
        } else {
            self.mov_imm64(dst, value);
        }
    }

    /// Sets the source line of the code after this.
    pub(crate) const fn write_at(&mut self, line: Line) {
        self.code.write_at(line);
    }

    pub(crate) fn xor_self(&mut self, dst: Reg) {
        self.push(Inst::XorSelf { dst });
    }

    pub(crate) fn mov_reg(&mut self, dst: Reg, src: Reg, width: RegisterWidth) {
        self.push(Inst::Move { dst, src, width });
    }

    pub(crate) fn exchange(&mut self, left: Reg, right: Reg) {
        self.push(Inst::Exchange { left, right });
    }

    pub(crate) fn push_imm8(&mut self, value: i8) {
        self.push(Inst::PushImmediate(value));
    }

    pub(crate) fn push_reg(&mut self, src: Reg) {
        self.push(Inst::PushRegister { src });
    }

    pub(crate) fn pop(&mut self, dst: Reg) {
        self.push(Inst::Pop { dst });
    }

    pub(crate) fn mov_imm32(&mut self, dst: Reg, value: u32) {
        self.push(Inst::MoveImmediate32 { dst, value });
    }

    pub(crate) fn mov_sext_imm32(&mut self, dst: Reg, value: i32) {
        self.push(Inst::MoveSignExtendedImmediate32 { dst, value });
    }

    /// Also writes `vzeroupper` after a [`Packed::StoreFloats`], which ends a
    /// batch.
    pub(crate) fn packed(&mut self, op: Packed, dst: Reg, src: Reg) {
        self.push(Inst::Packed { op, dst, src });
        if matches!(op, Packed::StoreFloats(..)) {
            self.bytes(ByteVector::ZeroUpper, Lanes::ThirtyTwo);
        }
    }

    pub(crate) fn bytes(&mut self, op: ByteVector, lanes: Lanes) {
        self.push(Inst::Bytes { op, lanes });
    }

    pub(crate) fn mov_imm64(&mut self, dst: Reg, value: u64) {
        self.push(Inst::MoveImmediate64 { dst, value });
    }

    pub(crate) fn load_indexed(
        &mut self,
        width: MemoryWidth,
        dst: Reg,
        address: IndexedAddress,
        displacement: i32,
    ) {
        let IndexedAddress { base, index, scale } = address;
        self.push(Inst::LoadIndexed {
            width,
            dst,
            base,
            index,
            scale,
            displacement,
        });
    }

    pub(crate) fn load(&mut self, width: MemoryWidth, dst: Reg, base: Reg, displacement: i32) {
        self.push(Inst::Load {
            width,
            dst,
            base,
            displacement,
        });
    }

    pub(crate) fn store_indexed(
        &mut self,
        width: MemoryWidth,
        src: Reg,
        address: IndexedAddress,
        displacement: i32,
    ) {
        let IndexedAddress { base, index, scale } = address;
        self.push(Inst::StoreIndexed {
            width,
            src,
            base,
            index,
            scale,
            displacement,
        });
    }

    pub(crate) fn store_immediate(
        &mut self,
        width: MemoryWidth,
        address: Address,
        displacement: i32,
        immediate: i32,
    ) {
        let Address { base, index, scale } = address;
        self.push(Inst::StoreImmediate {
            width,
            base,
            index,
            scale,
            displacement,
            immediate,
        });
    }

    pub(crate) fn store(&mut self, width: MemoryWidth, src: Reg, base: Reg, displacement: i32) {
        self.push(Inst::Store {
            width,
            src,
            base,
            displacement,
        });
    }

    pub(crate) fn rotate_left(&mut self, dst: Reg, src: Reg, bits: u16, by: Option<u8>) {
        self.push(Inst::RotateLeft { dst, src, bits, by });
    }

    pub(crate) fn shift_by_count(&mut self, direction: ShiftDirection, dst: Reg) {
        self.push(Inst::ShiftByCount { direction, dst });
    }

    pub(crate) fn shift_anywhere(
        &mut self,
        direction: ShiftDirection,
        dst: Reg,
        src: Reg,
        count: Reg,
    ) {
        self.push(Inst::ShiftAnywhere {
            direction,
            dst,
            src,
            count,
        });
    }

    pub(crate) fn bit_scan(
        &mut self,
        direction: ScanDirection,
        dst: Reg,
        src: Reg,
        width: RegisterWidth,
    ) {
        self.push(Inst::BitScan {
            direction,
            dst,
            src,
            width,
        });
    }

    pub(crate) fn pop_count(&mut self, dst: Reg, src: Reg, width: RegisterWidth) {
        self.push(Inst::PopCount { dst, src, width });
    }

    pub(crate) fn swap_bytes(&mut self, dst: Reg, width: RegisterWidth) {
        self.push(Inst::SwapBytes { dst, width });
    }

    pub(crate) fn multiply(&mut self, dst: Reg, src: Reg) {
        self.push(Inst::Multiply { dst, src });
    }

    pub(crate) fn divide(&mut self, divisor: Reg, width: RegisterWidth) {
        self.push(Inst::Divide { divisor, width });
    }

    pub(crate) fn increment(&mut self, dst: Reg) {
        self.push(Inst::Increment { dst });
    }

    pub(crate) fn multiply_wide(&mut self) {
        self.push(Inst::MultiplyWide);
    }

    pub(crate) fn high_product(&mut self, dst: Reg, src: Reg) {
        self.push(Inst::HighProduct { dst, src });
    }

    pub(crate) fn float_compare(&mut self, left: Reg, right: Reg, bits: u16) {
        self.push(Inst::FloatCompare { left, right, bits });
    }

    pub(crate) fn truncate(&mut self, bits: u16, dst: Reg, src: Reg) {
        self.push(Inst::Truncate { dst, src, bits });
    }

    /// The conversion keeps the upper lanes of `dst`, so without clearing them
    /// first it would have to wait for the instruction that wrote them.
    pub(crate) fn float_of_whole(&mut self, bits: u16, dst: Reg, src: Reg) {
        self.float_bits(Bitwise::Xor, dst, dst, dst);
        self.push(Inst::FloatOfWhole { dst, src, bits });
    }

    pub(crate) fn float_mask(
        &mut self,
        test: FloatTest,
        dst: Reg,
        [left, right]: [Reg; 2],
        bits: u16,
    ) {
        self.push(Inst::FloatMask {
            test,
            dst,
            left,
            right,
            bits,
        });
    }

    pub(crate) fn float_blend(
        &mut self,
        dst: Reg,
        mask: Reg,
        [then, otherwise]: [Reg; 2],
        bits: u16,
    ) {
        self.push(Inst::FloatBlend {
            dst,
            mask,
            then,
            otherwise,
            bits,
        });
    }

    pub(crate) fn float_bits(&mut self, op: Bitwise, dst: Reg, left: Reg, right: Reg) {
        self.push(Inst::FloatBits {
            op,
            dst,
            left,
            right,
        });
    }

    pub(crate) fn compare_memory(&mut self, width: MemoryWidth, memory: Memory, against: Against) {
        self.push(Inst::CompareMemory {
            width,
            memory,
            against,
        });
    }

    pub(crate) fn float_load(
        &mut self,
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        address: Address,
        displacement: i32,
    ) {
        self.push(Inst::FloatLoad {
            float,
            dst,
            left,
            address,
            displacement,
        });
    }

    pub(crate) fn float_compare_load(
        &mut self,
        left: Reg,
        address: Address,
        displacement: i32,
        bits: u16,
    ) {
        self.push(Inst::FloatCompareLoad {
            left,
            address,
            displacement,
            bits,
        });
    }

    pub(crate) fn float_with_constant(
        &mut self,
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        value: u64,
    ) {
        self.push(Inst::FloatWithConstant {
            float,
            dst,
            left,
            value,
        });
    }

    pub(crate) fn float_compare_constant(&mut self, left: Reg, value: u64, bits: u16) {
        self.push(Inst::FloatCompareConstant { left, value, bits });
    }

    pub(crate) fn float_constant(&mut self, dst: Reg, value: u64) {
        if value == 0 {
            self.float_bits(Bitwise::Xor, dst, dst, dst);
        } else {
            self.push(Inst::LoadConstant { dst, value });
        }
    }

    pub(crate) fn float(
        &mut self,
        float: barb::float::Float,
        dst: Reg,
        left: Reg,
        right: Option<Reg>,
    ) {
        self.push(Inst::Float {
            float,
            dst,
            left,
            right,
        });
    }

    pub(crate) fn syscall(&mut self) {
        self.push(Inst::Syscall);
    }

    pub(crate) fn load_thread(&mut self, dst: Reg, displacement: i32) {
        self.push(Inst::LoadThread { dst, displacement });
    }

    pub(crate) fn load_shared(&mut self, dst: Reg, base: Reg) {
        self.push(Inst::LoadShared { dst, base });
    }

    pub(crate) fn exchange_memory(&mut self, base: Reg, with: Reg) {
        self.push(Inst::ExchangeMemory { base, with });
    }

    pub(crate) fn cpuid(&mut self) {
        self.push(Inst::Cpuid);
    }

    pub(crate) fn xgetbv(&mut self) {
        self.push(Inst::Xgetbv);
    }

    pub(crate) fn repeat_string(&mut self, string: StringMove) {
        self.push(Inst::RepeatString(string));
    }

    pub(crate) fn halt(&mut self) {
        self.push(Inst::Halt);
    }

    pub(crate) fn load_slot(&mut self, dst: Reg, slot: FrameSlot) {
        self.push(Inst::LoadFrame { dst, slot });
    }

    pub(crate) fn store_slot(&mut self, src: Reg, slot: FrameSlot) {
        self.push(Inst::StoreFrame { src, slot });
    }

    pub(crate) fn open_frame(&mut self, slots: u32) {
        self.push(Inst::OpenFrame { slots });
    }

    pub(crate) fn close_frame(&mut self, slots: u32) {
        self.push(Inst::CloseFrame { slots });
    }

    pub(crate) fn alu(&mut self, op: Alu, dst: Reg, src: Reg, bits: u16) {
        self.push(Inst::Alu { op, dst, src, bits });
    }

    pub(crate) fn alu_immediate(&mut self, op: Alu, dst: Reg, immediate: i32, bits: u16) {
        self.push(Inst::AluImmediate {
            op,
            dst,
            immediate,
            bits,
        });
    }

    /// Writes `dst = base + index + plus` without changing the flags.
    pub(crate) fn add3(&mut self, dst: Reg, base: Reg, index: Option<Reg>, plus: i32) {
        let (base, index) = match index {
            // `rsp` cannot be an index, so it must be the base.
            Some(Reg::Rsp) => (Reg::Rsp, Some(base)),
            // An address with `rbp` or `r13` as its base always has a
            // displacement, even of zero. With the other register as its base
            // it is shorter.
            Some(other) if base != Reg::Rsp && plus == 0 && base.low() == 5 && other.low() != 5 => {
                (other, Some(base))
            }
            _ => (base, index),
        };
        self.push(Inst::Add3 {
            dst,
            base,
            index,
            plus,
            width: RegisterWidth::Word,
        });
    }

    pub(crate) fn scaled_add(
        &mut self,
        dst: Reg,
        address: IndexedAddress,
        plus: i32,
        width: RegisterWidth,
    ) {
        self.push(Inst::ScaledAdd {
            dst,
            address,
            plus,
            width,
        });
    }

    /// Writes `dst = base + index + plus` for numbers of `bits`. For 32 or
    /// fewer, this clears the high half of `dst`, as `add` does.
    pub(crate) fn sum(&mut self, dst: Reg, base: Reg, index: Option<Reg>, plus: i32, bits: u16) {
        self.add3(dst, base, index, plus);
        if bits <= 32 {
            self.narrow(dst, 32);
        }
    }

    pub(crate) fn set_if(&mut self, condition: Condition, dst: Reg) {
        self.push(Inst::SetIf { condition, dst });
    }

    pub(crate) fn move_if(&mut self, condition: Condition, dst: Reg, src: Reg) {
        self.push(Inst::MoveIf {
            condition,
            dst,
            src,
        });
    }

    /// Sets `dst` to the address of `data`, by a copy if another register
    /// holds it.
    pub(crate) fn load_data_address(&mut self, dst: Reg, data: DataId) {
        let known = Known::Data(data);
        if self.contents.of(dst) == Some(known) {
            return;
        }
        match self.contents.register_with(known) {
            Some(source) => self.mov_reg(dst, source, RegisterWidth::Word),
            None => self.push(Inst::LoadDataAddress { dst, data }),
        }
    }

    /// Sets `dst` to the address `offset` bytes into the thread's own copy of
    /// the globals. The thread's block starts with the address of that copy.
    pub(crate) fn load_thread_data_address(&mut self, dst: Reg, data: DataId, offset: i32) {
        let known = Known::Data(data);
        if self.contents.of(dst) == Some(known) {
            return;
        }
        self.load_thread(dst, 0);
        if offset != 0 {
            self.add3(dst, dst, None, offset);
        }
        self.contents.set(dst, Some(known));
    }

    pub(crate) fn call_register(&mut self, target: Reg) {
        self.push(Inst::CallRegister { target });
    }

    pub(crate) fn call(&mut self, target: Label) {
        self.push(Inst::Call { target });
    }

    pub(crate) fn ret(&mut self) {
        self.push(Inst::Return);
    }

    pub(crate) fn jump(&mut self, target: Label) {
        self.push(Inst::Jump {
            condition: None,
            target,
        });
    }

    pub(crate) fn jump_if(&mut self, condition: Condition, target: Label) {
        self.push(Inst::Jump {
            condition: Some(condition),
            target,
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_unbound_label() {
        let mut builder = Assembler::default();
        let target = builder.label();
        builder.jump(target);
        let error = builder.finish().unwrap_err();
        assert_eq!(error, "x86 label l0 is not bound");
    }

    #[test]
    fn frame_slots_stay_symbolic() {
        let mut builder = Assembler::default();
        let slot = FrameSlot::at(3);
        builder.load_slot(Reg::Rax, slot);
        let program = builder.finish().unwrap();
        assert_eq!(
            program.instructions(),
            &[Inst::LoadFrame {
                dst: Reg::Rax,
                slot
            }]
        );
    }

    #[test]
    fn rejects_unencodable_frame_slot() {
        // The offset of the last slot is the largest multiple of eight that
        // is positive as a signed 32-bit number.
        let last = 0x7FFF_FFF8 / 8;
        let load = |slot| {
            let mut builder = Assembler::default();
            builder.load_slot(Reg::Rax, FrameSlot::at(slot));
            builder.finish()
        };
        assert!(load(last).is_ok());
        let error = load(last + 1).unwrap_err();
        assert!(error.contains("past the 2 GiB frame limit"), "{error}");

        let open = |slots| {
            let mut builder = Assembler::default();
            builder.open_frame(slots);
            builder.finish()
        };
        assert!(open(last).is_ok());
        let error = open(last + 1).unwrap_err();
        assert!(error.contains("a frame over 2 GiB"), "{error}");
    }
}
