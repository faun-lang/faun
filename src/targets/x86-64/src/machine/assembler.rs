//! Writes allocated code, one instruction to a method.
//!
//! The methods in [`folds`] look back at what was just written, and may write
//! something shorter in its place.

mod folds;

use faun_machine::ir::{DataId, FunctionId, Line};
use faun_machine::targets::code::Code;

use super::{
    Address, Against, Allocated, Alu, Bitwise, ByteVector, Condition, Constants, FloatTest,
    FrameSlot, IndexedAddress, Inst, Label, Lanes, Memory, MemoryWidth, Packed, Reg, RegisterWidth,
    ScanDirection, ShiftDirection, StringMove,
};

#[derive(Debug, Default)]
pub(crate) struct Assembler {
    code: Code<Inst>,
    functions: Vec<(FunctionId, Label)>,
}

impl Assembler {
    pub(crate) fn label(&mut self) -> Label {
        self.code.label()
    }

    /// # Panics
    ///
    /// If the label is already bound, or was made by another builder.
    pub(crate) fn bind(&mut self, label: Label) {
        self.code.bind(label);
    }

    pub(crate) fn starts(&mut self, function: FunctionId, label: Label) {
        self.functions.push((function, label));
    }

    /// # Errors
    /// Reports an unbound label or an instruction x86-64 does not have.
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
        self.code.push(inst);
    }

    /// Write what follows for what source wrote at `line`.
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

    /// Writes directly the instruction that [`Self::fold_store_immediate`]
    /// leaves.
    #[cfg(test)]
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

    /// Clear the register first: the conversion keeps the lanes above, and
    /// would wait for whatever wrote them last.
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

    /// Zero is written by clearing the register, and any other number loaded.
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

    /// The flags are unchanged.
    pub(crate) fn add3(&mut self, dst: Reg, base: Reg, index: Option<Reg>, plus: i32) {
        let (base, index) = match index {
            // `rsp` cannot be an index, so it must be the base.
            Some(Reg::Rsp) => (Reg::Rsp, Some(base)),
            // `rbp` or `r13` as a base needs a displacement, even of zero.
            // The other register as the base needs none.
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

    /// [`Self::add3`] of numbers of `bits`, which in 32 or fewer clears the
    /// high half as `add` does.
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

    pub(crate) fn load_data_address(&mut self, dst: Reg, data: DataId) {
        self.push(Inst::LoadDataAddress { dst, data });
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
        let mut builder = Assembler::default();
        builder.load_slot(Reg::Rax, FrameSlot::at(u32::MAX));
        let error = builder.finish().unwrap_err();
        assert!(error.contains("past the 4 GiB frame limit"), "{error}");
    }
}
