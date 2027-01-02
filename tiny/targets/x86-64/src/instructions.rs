//! Operations needed by generated helpers. Like the rest of the emitter,
//! each sequence starts with the last instruction to run.
use super::x86::{LEA, LOAD, R14, RAX, RBP, RDX, RSP, Rm};
use super::{Bin, Code, DOUBLES, Exact, Loc, Mask, Val, WORDS};
use crate::runtime::{Callee, Op};
use faun_tiny::ssa::{narrow, wide};

impl Code {
    /// The registers that an operation changes besides its result.
    pub(super) const fn fixed(op: Op, constant: bool) -> Mask {
        match op {
            Op::High | Op::Binary(Bin::Div | Bin::Rem) => 1 << RDX,
            Op::Binary(Bin::Shl | Bin::Shr) | Op::Sar if !constant => 1 << 1,
            _ => 0,
        }
    }
    pub(super) fn exit(&mut self) {
        self.put([0x89, 0xc7, 0x6a, 60, 0x58, 0x0f, 0x05]); // exit(eax)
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
    /// A system call whose six arguments are in memory.
    pub(super) fn syscall_with_words(&mut self) {
        let saved = 1 << 7 | 1 << 10 | 1 << 11;
        self.ret();
        self.restore(saved);
        self.put([0x0f, 0x05]);
        for (dst, at) in [(RDX, 16), (9, 40), (8, 32), (10, 24), (6, 8), (7, 0)] {
            self.op(LOAD, dst, Rm::Mem(RDX, at));
        }
        self.copy(Loc::Reg(RAX), Loc::Reg(6));
        self.save(saved);
    }
    /// Continue on the stack that ends at `top`, with a copy of the frame and up to
    /// six arguments above it.
    pub(super) fn enter_stack(&mut self, v: Val, top: Val) {
        self.homes.written |= WORDS | DOUBLES;
        let saved = self.saved(1 << 7 | 1 << 6 | 1 << 1);
        if v != Val::NONE {
            self.give(v, RAX);
        }
        self.homes.read(top, 7);
        self.restore(saved);
        self.put([0xf3, 0xa4]); // rep movsb
        self.copy(Loc::Reg(RSP), Loc::Reg(7));
        self.op(LEA, RBP, Rm::Mem(RAX, -64));
        self.put([0x48, 0x29, 0xcf]); // sub rdi,rcx
        self.put([0x48, 0x29, 0xf1]); // sub rcx,rsi
        self.op(LEA, 1, Rm::Mem(RBP, 64));
        self.copy(Loc::Reg(6), Loc::Reg(RSP));
        self.copy(Loc::Reg(RAX), Loc::Reg(7));
        self.copy(Loc::Reg(7), self.homes.loc(top));
        self.save(saved);
    }
    pub(super) fn leave_to(&mut self, frame: Val, value: Val) {
        self.homes.written |= WORDS | DOUBLES;
        self.homes.read(frame, 0);
        self.homes.read(value, 0);
        self.put([0x5d, 0xc3]); // pop rbp; ret
        self.copy(Loc::Reg(RSP), Loc::Reg(RDX));
        self.queue(Loc::Reg(RAX), self.homes.loc(value));
        self.queue(Loc::Reg(RDX), self.homes.loc(frame));
        self.shuffle();
    }
    pub(super) fn helper_address(&mut self, r: u8, Callee(helper): Callee) {
        let at = self.position() + 4;
        self.put(narrow(helper).to_le_bytes());
        self.put([0x48 | r >> 3 << 2, 0x8d, (r & 7) << 3 | 5]); // lea r, [rip+helper]
        self.calls.push(narrow(at));
    }
    pub(super) fn stack_address(&mut self, r: u8, bytes: i32) {
        self.op(LEA, r, Rm::Mem(RBP, -bytes));
    }
    /// Set the flags for the bits that two words have in common.
    pub(super) fn test_common(&mut self, a: Loc, b: Loc) {
        let x = Self::source(a, RAX);
        let constant = match b {
            Loc::Num(n) => Some(n.into()),
            Loc::Wide(i) => Some(self.homes.wide[wide(i)]),
            _ => None,
        };
        if let Some(bits) = constant.and_then(|n| u32::try_from(n).ok()) {
            self.put(bits.to_le_bytes());
            self.encode(0x40, 0xf7, 0, Rm::Reg(x));
        } else {
            let y = Self::source(b, R14);
            self.op(0x85, y, Rm::Reg(x));
            self.bring(b, R14);
        }
        self.bring(a, RAX);
    }
    /// Compare the low 32 bits with all ones.
    pub(super) fn test_ones(&mut self, a: Loc) {
        self.sized_group(0x40, 7, Rm::Reg(Self::source(a, RAX)), -1);
        self.bring(a, RAX);
    }
    /// Copy 16 bytes between addresses at the same offset.
    pub(super) fn copy_double_word(&mut self, to: u8, from: u8, offset: i32) {
        self.sse(0xf3, 0x7f, 0, Rm::Mem(to, offset)); // movdqu
        self.sse(0xf3, 0x6f, 0, Rm::Mem(from, offset));
    }
    pub(super) fn load_word(&mut self, to: u8, list: Loc, index: Loc, offset: i32) {
        let [base, item] = [Self::source(list, RAX), Self::source(index, R14)];
        self.op(LOAD, to, Rm::Index(base, item, 8, offset));
        self.bring(index, R14);
        self.bring(list, RAX);
    }
    pub(super) fn compute(&mut self, op: Op, out: u8, a: Loc, b: Loc) {
        let dest = Loc::Reg(out);
        match op {
            Op::High | Op::Binary(Bin::Div | Bin::Rem) => {
                let r = if op == Op::Binary(Bin::Div) { RAX } else { RDX };
                self.copy(dest, Loc::Reg(r));
                let by = Rm::Reg(Self::source(b, R14));
                self.op(0xf7, if op == Op::High { 4 } else { 6 }, by);
                if op != Op::High {
                    self.put([0x31, 0xd2]);
                }
                self.bring(b, R14);
                self.copy(Loc::Reg(RAX), a);
            }
            Op::Ctz | Op::Log => {
                self.op(if op == Op::Ctz { 0x0fbc } else { 0x0fbd }, out, self.rm(a));
            }
            Op::Same => {
                self.sse(0x66, 0xd7, out, Rm::Reg(0)); // pmovmskb
                self.sse(0x66, 0x74, 0, Rm::Reg(1)); // pcmpeqb
                self.sse(0xf3, 0x6f, 0, Rm::Mem(Self::source(a, RAX), 0)); // movdqu
                self.sse(0x66, 0x6c, 1, Rm::Reg(1)); // punpcklqdq
                self.copy(Loc::Double(1), b);
                self.bring(a, RAX);
            }
            Op::Float => {
                self.copy(dest, Loc::Double(0));
                self.op(0x0f2a, 0, self.rm(a));
                self.put([0xf2]);
            }
            Op::Binary(Bin::Shl) => self.shift_word(4, out, a, b),
            Op::Binary(Bin::Shr) => self.shift_word(5, out, a, b),
            Op::Sar => self.shift_word(7, out, a, b),
            _ => unreachable!(),
        }
    }

    fn shift_word(&mut self, extension: u8, out: u8, a: Loc, b: Loc) {
        if let Loc::Num(n) = b {
            self.shift_by(extension, out, n.cast_unsigned());
            self.copy(Loc::Reg(out), a);
        } else {
            self.op(0xd3, extension, Rm::Reg(out));
            self.copy(Loc::Reg(out), a);
            self.copy(Loc::Reg(1), b);
        }
    }
}
