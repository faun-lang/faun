//! Each expected half is what GNU `as` writes for the instruction beside it.

use super::{Access, Alu, HIGH_SCRATCH, Inst, LowRegs, Reg, STACK, Size, Sum, half_word};

const fn r(number: u8) -> Reg {
    Reg::low(number)
}

const fn memory(access: Access, size: Size, offset: u32) -> Inst {
    Inst::Memory {
        access,
        size,
        reg: r(2),
        base: r(3),
        offset,
    }
}

const fn indexed(access: Access, size: Size) -> Inst {
    Inst::MemoryIndexed {
        access,
        size,
        reg: r(1),
        base: r(2),
        index: r(3),
    }
}

const fn alu(op: Alu) -> Inst {
    Inst::Alu {
        op,
        dst: r(1),
        src: r(2),
    }
}

const fn sum(op: Sum, dst: u8, left: u8, right: u8) -> Inst {
    Inst::Sum {
        op,
        dst: r(dst),
        left: r(left),
        right: r(right),
    }
}

const fn sum_small(op: Sum, dst: u8, left: u8, number: u8) -> Inst {
    Inst::SumSmall {
        op,
        dst: r(dst),
        left: r(left),
        number,
    }
}

const fn any(dst: Reg, src: Reg) -> [Inst; 2] {
    [Inst::Move { dst, src }, Inst::AddAny { dst, src }]
}

fn assert_encodings(cases: &[(&str, &Inst, u16)]) {
    for (text, inst, expected) in cases {
        assert_eq!(half_word(inst), *expected, "{text}");
    }
}

#[test]
fn encodes_sums() {
    let [add, less] = [Sum::Add, Sum::Subtract];
    let [add_number, less_number] = [add, less].map(|op| Inst::SumNumber {
        op,
        reg: r(5),
        number: 250,
    });
    assert_encodings(&[
        ("adds r1, r2, r3", &sum(add, 1, 2, 3), 0x18D1),
        ("subs r4, r5, r6", &sum(less, 4, 5, 6), 0x1BAC),
        ("adds r1, r2, #7", &sum_small(add, 1, 2, 7), 0x1DD1),
        ("subs r7, r0, #1", &sum_small(less, 7, 0, 1), 0x1E47),
        ("adds r5, #250", &add_number, 0x35FA),
        ("subs r5, #250", &less_number, 0x3DFA),
    ]);
}

#[test]
fn encodes_numbers_and_shifts() {
    let (dst, src, number) = (r(3), r(4), 200);
    let moved = Inst::MoveNumber { dst, number };
    let (reg, number) = (r(6), 255);
    let compared = Inst::CompareNumber { reg, number };
    let up = Inst::ShiftUp { dst, src, by: 31 };
    let down = Inst::ShiftDown { dst, src, by: 1 };
    let [byte, half] = [Size::Byte, Size::Half].map(|size| Inst::Extend {
        dst: r(1),
        src: r(6),
        size,
    });
    assert_encodings(&[
        ("movs r3, #200", &moved, 0x23C8),
        ("cmp r6, #255", &compared, 0x2EFF),
        ("lsls r3, r4, #31", &up, 0x07E3),
        ("lsrs r3, r4, #1", &down, 0x0863),
        ("uxtb r1, r6", &byte, 0xB2F1),
        ("uxth r1, r6", &half, 0xB2B1),
    ]);
}

#[test]
fn encodes_two_register_operations() {
    assert_encodings(&[
        ("ands r1, r2", &alu(Alu::And), 0x4011),
        ("eors r1, r2", &alu(Alu::Xor), 0x4051),
        ("lsls r1, r2", &alu(Alu::ShiftUp), 0x4091),
        ("lsrs r1, r2", &alu(Alu::ShiftDown), 0x40D1),
        ("adcs r1, r2", &alu(Alu::AddCarry), 0x4151),
        ("sbcs r1, r2", &alu(Alu::SubtractCarry), 0x4191),
        ("rsbs r1, r2, #0", &alu(Alu::Negate), 0x4251),
        ("cmp r1, r2", &alu(Alu::Compare), 0x4291),
        ("orrs r1, r2", &alu(Alu::Or), 0x4311),
        ("muls r1, r2, r1", &alu(Alu::Multiply), 0x4351),
        ("bics r1, r2", &alu(Alu::ClearBits), 0x4391),
        ("mov r12, r1", &any(HIGH_SCRATCH, r(1))[0], 0x468C),
        ("mov r2, r12", &any(r(2), HIGH_SCRATCH)[0], 0x4662),
        ("add sp, r7", &any(STACK, r(7))[1], 0x44BD),
        ("add r7, sp", &any(r(7), STACK)[1], 0x446F),
    ]);
}

#[test]
fn encodes_memory_accesses() {
    let [load, store] = [Access::Load, Access::Store];
    let [from_stack, to_stack] =
        [(load, 1020), (store, 8)].map(|(access, offset)| Inst::StackMemory {
            access,
            reg: r(6),
            offset,
        });
    assert_encodings(&[
        ("ldr r2, [r3, #124]", &memory(load, Size::Word, 124), 0x6FDA),
        ("str r2, [r3, #4]", &memory(store, Size::Word, 4), 0x605A),
        ("ldrh r2, [r3, #62]", &memory(load, Size::Half, 62), 0x8FDA),
        ("strh r2, [r3, #2]", &memory(store, Size::Half, 2), 0x805A),
        ("ldrb r2, [r3, #31]", &memory(load, Size::Byte, 31), 0x7FDA),
        ("strb r2, [r3, #1]", &memory(store, Size::Byte, 1), 0x705A),
        ("ldr r1, [r2, r3]", &indexed(load, Size::Word), 0x58D1),
        ("str r1, [r2, r3]", &indexed(store, Size::Word), 0x50D1),
        ("ldrh r1, [r2, r3]", &indexed(load, Size::Half), 0x5AD1),
        ("strh r1, [r2, r3]", &indexed(store, Size::Half), 0x52D1),
        ("ldrb r1, [r2, r3]", &indexed(load, Size::Byte), 0x5CD1),
        ("strb r1, [r2, r3]", &indexed(store, Size::Byte), 0x54D1),
        ("ldr r6, [sp, #1020]", &from_stack, 0x9EFF),
        ("str r6, [sp, #8]", &to_stack, 0x9602),
    ]);
}

#[test]
fn encodes_frames() {
    let regs = LowRegs::of(&[r(4), r(6)]);
    let one = LowRegs::of(&[r(5)]);
    let [open, close] =
        [(Sum::Subtract, 508), (Sum::Add, 16)].map(|(op, bytes)| Inst::MoveStack { op, bytes });
    assert_encodings(&[
        ("sub sp, #508", &open, 0xB0FF),
        ("add sp, #16", &close, 0xB004),
        ("push {r4, r6, lr}", &Inst::Push { regs }, 0xB550),
        ("pop {r4, r6, pc}", &Inst::PopReturn { regs }, 0xBD50),
        ("push {r5}", &Inst::PushWithoutLink { regs: one }, 0xB420),
        ("pop {r5}", &Inst::Pop { regs: one }, 0xBC20),
        ("bx lr", &Inst::Return, 0x4770),
        ("cpsid i", &Inst::MaskInterrupts, 0xB672),
        ("wfi", &Inst::WaitForInterrupt, 0xBF30),
    ]);
}
