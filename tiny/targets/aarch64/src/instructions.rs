//! Extra instructions for the shared word operations.
use super::{Code, Exact, Loc, System};
use crate::encode::{
    ADD, FRAME, HEAP, LOAD, MUL_HIGH_UNSIGNED, SHL, SHR, SP, SUB, SUBS, TO_DOUBLE, X0, X16, X17,
    ZERO,
};
use crate::runtime::{Callee, Op};
use faun_tiny::ssa::Bin;

impl Code {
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
            self.pair(crate::encode::PUSH_PAIR, 0, 1, -16);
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
    /// The address of a jump to the helper, which the code here skips.
    pub(super) fn helper_address(&mut self, r: u8, helper: Callee) {
        self.go(helper, false);
        self.put(0x1400_0002); // b .+8
        self.put(0x1000_0040 | u32::from(r)); // adr r, .+8
    }
    pub(super) fn stack_address(&mut self, r: u8, bytes: i32) {
        self.apply(SUB, r, FRAME, Loc::Num(bytes));
    }
    pub(super) fn compute(&mut self, op: Op, out: u8, a: Loc, b: Loc) {
        let x = Self::source(a, X0);
        match (op, b) {
            (Op::Clz, _) => self.unary(0xdac0_1000, out, x),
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
