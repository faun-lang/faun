//! Arithmetic on values in their homes. rax, r14, xmm0 and xmm1 are scratch.
//! Each function writes its last instruction first.
use super::x86::{LEA, LOAD, R14, RAX, Rm};
use super::{Bin, Code, Host, LESS, Val, homes::Loc, host};
use crate::{
    check::{INT, U8, U16, U32},
    ssa::{Exact, Repr},
};

impl Code {
    /// The general register that will hold the value, once it's fetched.
    pub(super) fn input(&self, v: Val, scratch: u8) -> u8 {
        match self.homes.loc(v) {
            Loc::Reg(r) => r,
            _ => scratch,
        }
    }

    /// Load a value into the scratch register given to `input`, if it's needed.
    pub(super) fn fetch(&mut self, v: Val, scratch: u8) {
        let loc = self.homes.loc(v);
        if !matches!(loc, Loc::Reg(_)) {
            self.copy(Loc::Reg(scratch), loc);
        }
    }

    // A small constant, a general register or a slot. Others go through r14.
    const fn source(loc: Loc) -> Loc {
        match loc {
            Loc::Wide(_) | Loc::Xmm(_) => Loc::Reg(R14),
            loc => loc,
        }
    }

    /// The register that should receive a value.
    pub(super) fn output(&self, v: Val) -> u8 {
        self.input(v, RAX)
    }

    pub(super) fn give(&mut self, v: Val, r: u8) {
        self.copy(self.homes.loc(v), Loc::Reg(r));
    }

    /// The condition code to test after `compare`.
    pub(super) fn condition(&self, op: Bin, a: Val, b: Val) -> Option<u8> {
        let (x, y) = (self.homes.ty(a), self.homes.ty(b));
        // Naturals are never negative as words, and an index can use the top bit.
        let unsigned =
            x == Repr::DOUBLE || (x.wraps() || y.wraps()) && x.ty() != INT && y.ty() != INT;
        Some(match op {
            Bin::Eq => 4,
            Bin::Ne => 5,
            Bin::Lt if unsigned => 2,
            Bin::Ge if unsigned => 3,
            Bin::Le if unsigned => 6,
            Bin::Gt if unsigned => 7,
            Bin::Lt => LESS,
            Bin::Ge => 13,
            Bin::Le => 14,
            Bin::Gt => 15,
            _ => return None,
        })
    }

    pub(super) fn compare(&mut self, a: Val, b: Val) {
        let (x, y) = (self.homes.loc(a), self.homes.loc(b));
        if self.homes.double(a) {
            self.external(0xe8, host(Host::CompareF64));
            self.copy(Loc::Xmm(1), y);
            self.copy(Loc::Xmm(0), x);
        } else if self.homes.small(a) || self.homes.small(b) {
            self.compare_words(x, y);
        } else {
            self.compare_exact(x, y);
        }
    }

    pub(super) fn comparison(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let out = self.output(v);
        let cc = self.condition(op, a, b).unwrap();
        self.give(v, out);
        self.encode(0x40, 0x0fb6, out, Rm::Reg(RAX));
        self.put([0x0f, 0x90 | cc, 0xc0]); // setcc al
        self.compare(a, b);
    }

    pub(super) fn compare_words(&mut self, a: Loc, b: Loc) {
        let right = Self::source(b);
        let left = match (a, right) {
            (Loc::Reg(_), _) | (Loc::Slot(_), Loc::Num(_)) => a,
            _ => Loc::Reg(RAX),
        };
        match (left, right) {
            (_, Loc::Num(n)) => self.group(7, self.rm(left), n),
            (Loc::Reg(r), _) => self.op(0x3b, r, self.rm(right)),
            _ => unreachable!("only a constant is compared with a slot"),
        }
        self.copy(left, a);
        self.copy(right, b);
    }

    /// Drop the bits above a word's width.
    pub(super) fn truncate(&mut self, ty: Repr, r: u8) {
        match ty.ty() {
            U8 => self.group(4, Rm::Reg(r), 255),
            U16 => self.group(4, Rm::Reg(r), 0xffff),
            U32 => self.encode(0x40, LOAD, r, Rm::Reg(r)),
            _ => {}
        }
    }

    pub(super) fn binary(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let out = self.output(v);
        let (mut a, mut b) = (self.homes.loc(a), self.homes.loc(b));
        if op != Bin::Sub && b == Loc::Reg(out) {
            (a, b) = (b, a);
        }
        // Work in rax if the output still holds the right operand.
        let r = if b == Loc::Reg(out) && a != b {
            RAX
        } else {
            out
        };
        self.give(v, r);
        if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            self.truncate(self.homes.ty(v), r);
        }
        self.word(op, a, b, r);
    }

    /// Compute in a register that can hold the left operand but not the right.
    pub(super) fn word(&mut self, op: Bin, mut a: Loc, mut b: Loc, r: u8) {
        if op != Bin::Sub && matches!(a, Loc::Num(_) | Loc::Wide(_)) {
            (a, b) = (b, a);
        }
        let right = Self::source(b);
        match (op, a, right) {
            (Bin::Mul, Loc::Reg(left), Loc::Num(n)) => {
                self.immediate(n);
                let opcode = if i8::try_from(n).is_ok() { 0x6b } else { 0x69 };
                return self.op(opcode, r, Rm::Reg(left));
            }
            (Bin::Add, Loc::Reg(left), Loc::Num(n)) if left != r => {
                return self.op(LEA, r, Rm::Mem(left, n));
            }
            (Bin::Add, Loc::Reg(left), Loc::Reg(right)) if left != r && b == Loc::Reg(right) => {
                return self.op(LEA, r, Rm::Index(left, right, 0, 0));
            }
            _ => {}
        }
        let (opcode, extension): (u16, _) = match op {
            Bin::Add => (0x03, 0),
            Bin::Or => (0x0b, 1),
            Bin::And => (0x23, 4),
            Bin::Sub => (0x2b, 5),
            Bin::Xor => (0x33, 6),
            _ => (0x0faf, 0),
        };
        match right {
            Loc::Num(n) if op == Bin::Mul => {
                self.put(n.to_le_bytes());
                self.op(0x69, r, Rm::Reg(r));
            }
            Loc::Num(n) => self.group(extension, Rm::Reg(r), n),
            _ => self.op(opcode, r, self.rm(right)),
        }
        self.copy(Loc::Reg(r), a);
        self.copy(right, b);
    }

    // x86 shifts use the low six bits. Larger amounts give zero.
    pub(super) fn shift(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let extension = if op == Bin::Shl { 4 } else { 5 };
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        if let Loc::Num(n) = b {
            let out = self.output(v);
            self.give(v, out);
            if (0..64).contains(&n) {
                if op == Bin::Shl {
                    self.truncate(self.homes.ty(v), out);
                }
                self.shift_by(extension, out, n.cast_unsigned());
                self.copy(Loc::Reg(out), a);
            } else {
                self.number(out, 0);
            }
            return;
        }
        self.give(v, RAX);
        if op == Bin::Shl {
            self.truncate(self.homes.ty(v), RAX);
        }
        // cmp rcx,64; jb +2; xor eax,eax; pop rcx
        self.put([0x48, 0x83, 0xf9, 64, 0x72, 2, 0x31, 0xc0, 0x59]);
        self.op(0xd3, extension, Rm::Reg(RAX));
        self.put([0x51, 0x4c, 0x89, 0xf1]); // push rcx; mov rcx,r14
        self.copy(Loc::Reg(RAX), a);
        self.copy(Loc::Reg(R14), b);
    }

    pub(super) fn shift_by(&mut self, extension: u8, r: u8, n: u32) {
        self.put([n.to_le_bytes()[0]]);
        self.op(0xc1, extension, Rm::Reg(r));
    }

    /// `ready` says that the instruction before divides the same operands.
    pub(super) fn divide(&mut self, op: Bin, a: Val, b: Val, v: Val, ready: bool) {
        let quotient = op == Bin::Div;
        let ty = self.homes.ty(v);
        let small = self.homes.small(a);
        // With both operands small, a natural is a machine word.
        let natural = ty.ty() != INT;
        let word = natural && small && self.homes.small(b);
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        // Rounding down makes division by a power of two a shift.
        if let Loc::Num(n) = b
            && n > 0
            && n & (n - 1) == 0
        {
            let out = self.output(v);
            self.give(v, out);
            let end = self.out.position();
            if quotient {
                self.shift_by(if natural { 5 } else { 7 }, out, n.trailing_zeros());
            } else {
                self.group(4, Rm::Reg(out), n - 1);
            }
            self.copy(Loc::Reg(out), a);
            if ty.exact() && !small {
                let test = self.check(a);
                let routine = if natural { Exact::NatDiv } else { Exact::Div };
                let routine = match (quotient, natural) {
                    (true, _) => routine,
                    (false, true) => Exact::NatRem,
                    (false, false) => Exact::Rem,
                };
                self.leave_fast(routine, [a, b], Loc::Reg(out), end, [test, 0]);
            }
            return;
        }
        self.give(v, if quotient { RAX } else { R14 });
        if !ready {
            if word {
                self.external(0xe8, host(Host::UDivide));
            } else {
                self.routine(if natural { Exact::NatDiv } else { Exact::Div });
            }
            self.copy(Loc::Reg(RAX), a);
            self.copy(Loc::Reg(R14), b);
        }
    }

    const fn double(loc: Loc, scratch: u8) -> u8 {
        match loc {
            Loc::Xmm(x) => x,
            _ => scratch,
        }
    }

    // An XMM register, a slot or a constant. General registers go through xmm1.
    const fn double_source(loc: Loc) -> Loc {
        match loc {
            Loc::Reg(_) => Loc::Xmm(1),
            loc => loc,
        }
    }

    pub(super) fn float(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let home = self.homes.loc(v);
        let out = Self::double(home, 0);
        let (from, mut a, mut b) = (a, self.homes.loc(a), self.homes.loc(b));
        let opcode = match op {
            Bin::To => {
                self.copy(home, Loc::Xmm(out));
                let end = self.out.position();
                let slot = matches!(a, Loc::Slot(_));
                let rm = if slot {
                    a
                } else {
                    Loc::Reg(self.input(from, RAX))
                };
                self.op(0x0f2a, out, self.rm(rm));
                self.put([0xf2]);
                // The conversion keeps the upper half. Clear it first.
                self.encode(0x40, 0x0f57, out, Rm::Reg(out));
                self.copy(rm, a);
                if !self.homes.small(from) {
                    let test = self.check(a);
                    self.leave_fast(Exact::Double, [a, a], Loc::Xmm(out), end, [test, 0]);
                }
                return;
            }
            Bin::Add => 0x58,
            Bin::Mul => 0x59,
            Bin::Sub => 0x5c,
            Bin::Div => 0x5e,
            _ => 0x51, // sqrt, with both operands the same
        };
        if matches!(op, Bin::Add | Bin::Mul) && b == home {
            (a, b) = (b, a);
        }
        let right = Self::double_source(b);
        let x = if b == home && a != home { 0 } else { out };
        self.copy(home, Loc::Xmm(x));
        self.sse(0xf2, opcode, x, self.rm(right));
        self.copy(Loc::Xmm(x), a);
        self.copy(right, b);
    }
}
