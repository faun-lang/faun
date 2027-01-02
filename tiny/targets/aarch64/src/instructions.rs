//! Extra instructions for the shared word operations.
use super::{Code, DOUBLES, Exact, Loc, Mask, PRIMITIVE, System, WORDS};
use crate::encode::{
    ADD, ANDS, FRAME, HEAP, LINK, LOAD, LOAD_ITEM, LOAD_PAIR_BEFORE, MUL_HIGH_UNSIGNED, NOT_EQUAL,
    POP_PAIR, PUSH_PAIR, SHL, SHR, SP, SUB, SUBS, TO_DOUBLE, X0, X16, X17, ZERO,
};
use crate::runtime::{Callee, Op};
use faun_tiny::ssa::{Bin, Val};

impl Code {
    pub(super) const fn fixed(_: Op, _: bool) -> Mask {
        0
    }
    pub(super) fn exit(&mut self) {
        if self.system == System::Linux {
            self.put(0xd400_0001);
            self.number(8, 94);
        } else {
            self.put(0xd400_1001);
            self.number(X16, 1);
        }
    }
    pub(super) fn syscall(&mut self) {
        self.ret();
        if self.system == System::Linux {
            self.put(0xd400_0001);
            self.number(4, -1);
        } else {
            self.put(0xda80_3400); // csneg x0,x0,x0,cc
            self.put(0xd400_1001);
            self.put(0xda9f_13e4); // csetm x4,eq
            self.apply(SUBS, ZERO, X16, Loc::Num(197));
        }
        self.number(5, 0);
        for r in (0..4).rev() {
            // The moves must read the low registers first.
            self.copy(Loc::Reg(r), Loc::Reg(r + 2));
        }
        self.copy(
            Loc::Reg(if self.system == System::Linux { 8 } else { X16 }),
            Loc::Reg(1),
        );
    }
    /// A system call whose six arguments are in memory.
    pub(super) fn syscall_with_words(&mut self) {
        self.ret();
        let number = if self.system == System::Linux {
            self.put(0xd400_0001);
            8
        } else {
            self.put(0xda80_3400); // csneg x0,x0,x0,cc
            self.put(0xd400_1001);
            X16
        };
        for r in [2, 5, 4, 3, 1, 0] {
            self.memory(LOAD, r, 2, 8 * i32::from(r));
        }
        self.copy(Loc::Reg(number), Loc::Reg(1));
    }
    pub(super) fn point_to_argc(&mut self) {
        self.copy_stack(HEAP, SP);
        if self.system == System::Macos {
            self.pair(PUSH_PAIR, 0, 1, -16);
        }
    }
    pub(super) fn enter_heap(&mut self) {
        self.copy_stack(SP, HEAP);
        self.copy(Loc::Reg(HEAP), Loc::Reg(X0));
        self.call(Exact::Start);
        if self.system == System::Linux {
            self.memory(LOAD, 1, SP, 0);
            self.apply(ADD, 2, SP, Loc::Num(8));
        } else {
            self.copy(Loc::Reg(1), Loc::Reg(X0));
            self.copy(Loc::Reg(2), Loc::Reg(1));
        }
    }
    /// Continue on the stack that ends at `top`, with a copy of the frame and up to
    /// six arguments above it.
    pub(super) fn enter_stack(&mut self, value: Val, top: Val) {
        self.homes.written |= WORDS | DOUBLES;
        let saved = self.saved(PRIMITIVE);
        if value != Val::NONE {
            self.give(value, X0);
        }
        self.homes.read(top, 3);
        self.restore(saved);
        self.apply(SUB, FRAME, X0, Loc::Num(64));
        self.copy_stack(SP, 3);
        let again = self.back(Some(NOT_EQUAL));
        self.apply(SUBS, ZERO, X17, Loc::Reg(1));
        self.pair_at(PUSH_PAIR, 2, 4, 3, -16);
        self.pair_at(LOAD_PAIR_BEFORE, 2, 4, X17, -16);
        self.patch(again, self.position());
        self.apply(ADD, X17, FRAME, Loc::Num(64));
        self.copy_stack(1, SP);
        self.copy(Loc::Reg(X0), Loc::Reg(3));
        self.copy(Loc::Reg(3), self.homes.loc(top));
        self.save(saved);
    }
    pub(super) fn leave_to(&mut self, frame: Val, value: Val) {
        self.homes.written |= WORDS | DOUBLES;
        self.homes.read(frame, 0);
        self.homes.read(value, 0);
        self.ret();
        self.pair(POP_PAIR, FRAME, LINK, 16);
        self.copy_stack(SP, 1);
        self.queue(Loc::Reg(X0), self.homes.loc(value));
        self.queue(Loc::Reg(1), self.homes.loc(frame));
        self.shuffle();
    }
    /// The address of a jump to the helper, which the code here skips.
    pub(super) fn helper_address(&mut self, r: u8, helper: Callee) {
        self.go(helper, false);
        self.put(0x1400_0002); // b .+8
        self.put(0x1000_0040 | u32::from(r)); // adr r, .+8
    }
    pub(super) fn stack_address(&mut self, r: u8, bytes: i32) {
        self.apply(SUB, r, FRAME, Loc::Num(bytes));
    }
    /// Compare 16 bytes at `x` with the byte that fills `y`, with a bit for each.
    fn same(&mut self, out: u8, x: u8, y: u8) {
        self.op(0xaa00_2000, out, out, X17); // orr, lsl 8
        self.unary(0x0e01_3c00, out, 0); // umov from b[0]
        self.unary(0x0e11_3c00, X17, 0); // umov from b[8]
        // Move the high bit of each byte together in both halves.
        self.unary(0x6f64_1400, 0, 0); // usra .2d, 28
        self.unary(0x6f32_1400, 0, 0); // usra .4s, 14
        self.unary(0x6f19_1400, 0, 0); // usra .8h, 7
        self.unary(0x6f09_0400, 0, 0); // ushr .16b, 7
        self.op(0x6e20_8c00, 0, 0, 1); // cmeq .16b
        self.unary(0x4e08_0c00, 1, y); // dup .2d
        self.unary(0x3dc0_0000, 0, x); // ldr q
    }
    /// Set the flags for the bits that two words have in common.
    pub(super) fn test_common(&mut self, a: Loc, b: Loc) {
        self.apply(ANDS, ZERO, Self::source(a, X0), b);
        self.bring(a, X0);
    }
    /// Compare the low 32 bits with all ones.
    pub(super) fn test_ones(&mut self, a: Loc) {
        self.unary(0x3100_0400, ZERO, Self::source(a, X0)); // cmn w, 1
        self.bring(a, X0);
    }
    /// Copy 16 bytes between addresses at the same offset.
    pub(super) fn copy_double_word(&mut self, to: u8, from: u8, offset: i32) {
        let offset = (offset.cast_unsigned() / 16) << 10;
        self.unary(0x3d80_0000 | offset, 0, to); // str q
        self.unary(0x3dc0_0000 | offset, 0, from); // ldr q
    }
    pub(super) fn load_word(&mut self, to: u8, list: Loc, index: Loc, offset: i32) {
        let base = Self::source(list, X0);
        if offset == 0 {
            self.op(LOAD_ITEM, to, base, Self::source(index, X17));
            self.bring(index, X17);
        } else {
            self.memory(LOAD, to, X17, offset);
            self.item_address(base, index, 8, X17);
        }
        self.bring(list, X0);
    }
    pub(super) fn compute(&mut self, op: Op, out: u8, a: Loc, b: Loc) {
        let x = Self::source(a, X0);
        match (op, b) {
            (Op::Log, _) => {
                self.unary(0xd240_1400, out, out); // eor out, out, 63
                self.unary(0xdac0_1000, out, x);
            }
            (Op::Ctz, _) => {
                self.unary(0xdac0_1000, out, out);
                self.unary(0xdac0_0000, out, x);
            }
            (Op::Float, _) => {
                self.copy(Loc::Reg(out), Loc::Double(0));
                self.unary(TO_DOUBLE, 0, x);
            }
            (Op::Binary(bin @ (Bin::Shl | Bin::Shr)), Loc::Num(n)) => {
                self.shift_by(bin, out, x, n.cast_unsigned() & 63);
            }
            _ => {
                let y = Self::source(b, X17);
                match op {
                    Op::Binary(bin @ (Bin::Div | Bin::Rem)) => {
                        self.divide_unsigned(bin == Bin::Div, out, x, y);
                    }
                    Op::High => self.op(MUL_HIGH_UNSIGNED, out, x, y),
                    Op::Same => self.same(out, x, y),
                    Op::Binary(Bin::Shl) => self.op(SHL, out, x, y),
                    Op::Binary(Bin::Shr) => self.op(SHR, out, x, y),
                    Op::Sar => self.op(0x9ac0_2800, out, x, y),
                    _ => unreachable!(),
                }
                self.bring(b, X17);
            }
        }
        self.bring(a, X0);
    }
}
