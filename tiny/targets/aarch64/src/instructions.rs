//! Extra instructions for the shared word operations.
use super::{Code, Exact, Loc, System};
use crate::encode::{
    ADD, AND, DIV_UNSIGNED, FRAME, HEAP, LOAD, LOAD_BYTE, LOAD_HALF, LOAD_SHORT, MUL,
    MUL_HIGH_UNSIGNED, OR, SHL, SHR, SP, STORE, STORE_BYTE, STORE_HALF, STORE_SHORT, SUB, SUBS, X0,
    X16, X17, XOR, ZERO,
};

use crate::runtime::Op;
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
    pub(super) fn fail_exit(&mut self) {
        self.exit();
        self.copy(Loc::Reg(X0), Loc::Reg(1));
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
    pub(super) fn stack_address(&mut self, r: u8, bytes: i32) {
        self.apply(SUB, r, FRAME, Loc::Num(bytes));
    }
    pub(super) fn read_memory(&mut self, r: u8, base: u8, n: u8, offset: i32) {
        self.memory(
            match n {
                1 => LOAD_BYTE,
                2 => LOAD_SHORT,
                4 => LOAD_HALF,
                _ => LOAD,
            },
            r,
            base,
            offset,
        );
    }
    pub(super) fn write_memory(&mut self, base: u8, r: u8, n: u8, offset: i32) {
        self.memory(
            match n {
                1 => STORE_BYTE,
                2 => STORE_SHORT,
                4 => STORE_HALF,
                _ => STORE,
            },
            r,
            base,
            offset,
        );
    }
    pub(super) fn compute(&mut self, op: Op, out: u8, a: Loc, b: Loc) {
        let x = Self::source(a, X0);
        match op {
            Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor => {
                let opcode = match op {
                    Op::Add => ADD,
                    Op::Sub => SUB,
                    Op::And => AND,
                    Op::Or => OR,
                    _ => XOR,
                };
                self.apply(opcode, out, x, b);
            }
            Op::Clz => self.unary(0xdac0_1000, out, x),
            Op::Ctz => {
                self.unary(0xdac0_1000, out, out);
                self.unary(0xdac0_0000, out, x);
            }
            Op::Float => {
                self.copy(Loc::Reg(out), Loc::Double(0));
                self.unary(0x9e62_0000, 0, x);
            }
            _ => {
                self.product_or_shift(op, out, x, b);
            }
        }
        self.bring(a, X0);
    }
    fn product_or_shift(&mut self, op: Op, out: u8, x: u8, b: Loc) {
        let y = Self::source(b, X17);
        if op == Op::Rem {
            self.op(0x9b00_8000 | u32::from(x) << 10, out, X16, y);
            self.op(DIV_UNSIGNED, X16, x, y);
        } else {
            let opcode = match op {
                Op::High => MUL_HIGH_UNSIGNED,
                Op::Mul => MUL,
                Op::Div => DIV_UNSIGNED,
                Op::Shl => SHL,
                Op::Shr => SHR,
                Op::Sar => 0x9ac0_2800,
                _ => unreachable!(),
            };
            self.op(opcode, out, x, y);
        }
        self.bring(b, X17);
    }
}
