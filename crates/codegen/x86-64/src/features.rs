//! What a program asks the processor as it starts: whether it has FMA3.

use faun_machine::ir::{DataId, Function, Program};
use faun_machine::platform::FMA_AVAILABLE;

use crate::emitter::Emitter;
use crate::machine::{Alu, Condition, MemoryWidth, Reg, RegisterWidth};

/// CPUID leaf 1 sets ECX bit 12 for FMA3 and bit 27 where the system lets
/// a program read XCR0.
const FMA_AND_OSXSAVE: i32 = (1 << 12) | (1 << 27);
/// XCR0 bits 1 and 2: the system saves the XMM and YMM registers, without
/// which a VEX instruction faults.
const XMM_AND_YMM: i32 = 0b110;

/// The byte where the start of a program that asks whether the processor
/// has FMA3 writes the answer, reserved in the program's globals.
pub fn fma_slot(program: &mut Program) -> Option<DataId> {
    program
        .functions()
        .iter()
        .filter_map(Function::external)
        .any(|symbol| program.name(symbol) == FMA_AVAILABLE)
        .then(|| program.global(&[0]))
}

/// Writes one to `slot` where the processor has FMA3 and the system keeps
/// its registers. This runs before the system's own start, while nothing is
/// live; `rbx` is the system's, and CPUID writes it.
pub(crate) fn detect_fma(out: &mut Emitter, slot: DataId) {
    out.forget_all();
    let done = out.asm.label();
    out.asm.mov_reg(Reg::R8, Reg::Rbx, RegisterWidth::Word);
    out.materialize(Reg::Rax, 1);
    out.asm.cpuid();
    out.asm.mov_reg(Reg::Rbx, Reg::R8, RegisterWidth::Word);
    out.asm
        .alu_immediate(Alu::And, Reg::Rcx, FMA_AND_OSXSAVE, 32);
    out.asm
        .alu_immediate(Alu::Compare, Reg::Rcx, FMA_AND_OSXSAVE, 32);
    out.asm.jump_if(Condition::NotEqual, done);
    out.asm.xor_self(Reg::Rcx);
    out.asm.xgetbv();
    out.asm.alu_immediate(Alu::And, Reg::Rax, XMM_AND_YMM, 32);
    out.asm
        .alu_immediate(Alu::Compare, Reg::Rax, XMM_AND_YMM, 32);
    out.asm.jump_if(Condition::NotEqual, done);
    out.asm.load_data_address(Reg::Rcx, slot);
    out.asm.mov_imm32(Reg::Rax, 1);
    out.asm.store(MemoryWidth::Byte, Reg::Rax, Reg::Rcx, 0);
    out.asm.bind(done);
    out.forget_all();
}
