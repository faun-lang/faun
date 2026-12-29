//! Operations needed by generated helpers. Like the rest of the emitter,
//! each sequence starts with the last instruction to run.
use super::x86::{LEA, LOAD, LOAD_BYTE, LOAD_SHORT, R14, RAX, RBP, RDX, RSP, Rm};
use super::{Bin, Code, Exact, Loc};
use crate::runtime::Op;

impl Code {
    pub(super) fn exit(&mut self) {
        self.put([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
    }
    pub(super) fn fail_exit(&mut self) {
        self.exit();
        self.copy(Loc::Reg(RAX), Loc::Reg(6));
    }
    pub(super) fn point_to_argc(&mut self) {
        self.copy(Loc::Reg(super::HEAP), Loc::Reg(RSP));
    }
    pub(super) fn enter_heap(&mut self) {
        self.copy(Loc::Reg(RSP), Loc::Reg(RAX));
        self.copy(Loc::Reg(super::HEAP), Loc::Reg(RAX));
        self.call(Exact::Start);
        self.op(LEA, RDX, Rm::Mem(RSP, 8));
        self.op(LOAD, 6, Rm::Mem(RSP, 0));
    }
    pub(super) fn syscall(&mut self) {
        let saved = 1 << 7 | 1 << 10 | 1 << 11;
        self.ret();
        self.restore(saved);
        self.put([0x0f, 0x05]);
        self.number(9, 0);
        self.number(8, -1);
        for (dst, src) in [(10, 9), (RDX, 8), (6, 1), (7, RDX), (RAX, 6)] {
            self.copy(Loc::Reg(dst), Loc::Reg(src));
        }
        self.save(saved);
    }
    pub(super) fn stack_address(&mut self, r: u8, bytes: i32) {
        self.op(LEA, r, Rm::Mem(RBP, -bytes));
    }
    pub(super) fn read_memory(&mut self, r: u8, base: u8, n: u8, offset: i32) {
        let (rex, opcode) = match n {
            1 => (0x40, LOAD_BYTE),
            2 => (0x40, LOAD_SHORT),
            4 => (0x40, LOAD),
            _ => (0x48, LOAD),
        };
        self.encode(rex, opcode, r, Rm::Mem(base, offset));
    }
    pub(super) fn write_memory(&mut self, base: u8, r: u8, n: u8, offset: i32) {
        self.put_item(r, Rm::Mem(base, offset), n);
    }
    pub(super) fn compute(&mut self, op: Op, out: u8, a: Loc, b: Loc) {
        let dest = Loc::Reg(out);
        match op {
            Op::High | Op::Div | Op::Rem => {
                self.copy(dest, Loc::Reg(if op == Op::Div { RAX } else { RDX }));
                self.op(
                    0xf7,
                    if op == Op::High { 4 } else { 6 },
                    Rm::Reg(Self::source(b, R14)),
                );
                if op != Op::High {
                    self.put([0x31, 0xd2]);
                }
                self.bring(b, R14);
                self.copy(Loc::Reg(RAX), a);
            }
            Op::Ctz | Op::Clz => {
                if op == Op::Clz {
                    self.group(6, Rm::Reg(out), 63);
                }
                self.op(if op == Op::Ctz { 0x0fbc } else { 0x0fbd }, out, self.rm(a));
            }
            Op::Float => {
                self.copy(dest, Loc::Double(0));
                self.op(0x0f2a, 0, self.rm(a));
                self.put([0xf2]);
            }
            _ => self.binary_word(op, out, a, b),
        }
    }
    fn binary_word(&mut self, op: Op, out: u8, a: Loc, b: Loc) {
        let dest = Loc::Reg(out);
        match op {
            Op::Add | Op::Sub | Op::And | Op::Or | Op::Xor | Op::Mul => {
                let binary = match op {
                    Op::Add => Bin::Add,
                    Op::Sub => Bin::Sub,
                    Op::Mul => Bin::Mul,
                    Op::And => Bin::And,
                    Op::Or => Bin::Or,
                    _ => Bin::Xor,
                };
                let r = if b == dest && a != b { RAX } else { out };
                self.copy(dest, Loc::Reg(r));
                self.word(binary, a, b, r);
            }
            Op::Shl | Op::Shr | Op::Sar => {
                let extension = match op {
                    Op::Shl => 4,
                    Op::Shr => 5,
                    _ => 7,
                };
                if let Loc::Num(n) = b {
                    self.shift_by(extension, out, n.cast_unsigned());
                } else {
                    self.op(0xd3, extension, Rm::Reg(out));
                }
                self.copy(dest, a);
                if !matches!(b, Loc::Num(_)) {
                    self.copy(Loc::Reg(1), b);
                }
            }
            _ => unreachable!(),
        }
    }
}
