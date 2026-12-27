//! Arithmetic on values in their homes. rax, r14, xmm0 and xmm1 are scratch.
use super::x86::{LEA, R14, RAX, Rm};
use super::{Bin, Code, DIVIDE, UDIVIDE, homes::Loc};

impl Bin {
    pub(crate) const fn floating(self) -> bool {
        matches!(
            self,
            Self::FCompare(_)
                | Self::FAdd
                | Self::FSub
                | Self::FMul
                | Self::FDiv
                | Self::Float
                | Self::Sqrt
        )
    }

    /// The condition code of a comparison.
    pub(super) const fn condition(self) -> Option<u8> {
        Some(match self {
            Self::Ult => 2,
            Self::Uge => 3,
            Self::Eq => 4,
            Self::Ne => 5,
            Self::Ule => 6,
            Self::Ugt => 7,
            Self::Lt => 12,
            Self::Ge => 13,
            Self::Le => 14,
            Self::Gt => 15,
            _ => return None,
        })
    }
}

impl Code {
    /// A general register that holds the value.
    pub(super) fn input(&mut self, v: usize, scratch: u8) -> u8 {
        if let Loc::Reg(r) = self.homes.loc(v) {
            return r;
        }
        self.copy(Loc::Reg(scratch), self.homes.loc(v));
        scratch
    }

    /// A small constant, a general register or a slot.
    fn source(&mut self, v: usize) -> Loc {
        match self.homes.loc(v) {
            Loc::Wide(_) | Loc::Xmm(_) => Loc::Reg(self.input(v, R14)),
            loc => loc,
        }
    }

    /// The register that should receive a value.
    pub(super) fn output(&self, v: usize) -> u8 {
        match self.homes.loc(v) {
            Loc::Reg(r) => r,
            _ => RAX,
        }
    }

    pub(super) fn give(&mut self, v: usize, r: u8) {
        self.copy(self.homes.loc(v), Loc::Reg(r));
    }

    /// Compare two values and return the condition code to test.
    pub(super) fn compare(&mut self, op: Bin, a: usize, b: usize) -> u8 {
        if let Bin::FCompare(code) = op {
            // Unordered inputs set carry, so test above or at least.
            let (a, b) = if code > 4 { (a, b) } else { (b, a) };
            let left = self.double(a, 0);
            let right = self.homes.loc(b);
            let right = self.double_source(right);
            self.sse(0x66, 0x2e, left, right); // ucomisd
            return if code & 1 != 0 { 7 } else { 3 };
        }
        let right = self.source(b);
        let left = match self.homes.loc(a) {
            loc @ Loc::Slot(_) if matches!(right, Loc::Num(_)) => self.rm(loc),
            _ => Rm::Reg(self.input(a, RAX)),
        };
        match (left, right) {
            (left, Loc::Num(n)) => self.group(7, left, n),
            (Rm::Reg(r), _) => self.op(0x3b, r, self.rm(right)),
            _ => unreachable!("only a constant is compared with a slot"),
        }
        op.condition().expect("comparison")
    }

    pub(super) fn binary(&mut self, op: Bin, a: usize, b: usize, v: usize) {
        if op.condition().is_some() {
            let cc = self.compare(op, a, b);
            self.out.extend([0x0f, 0x90 | cc, 0xc0]); // setcc al
            let out = self.output(v);
            self.encode(0x40, 0x0fb6, out, Rm::Reg(RAX));
            return self.give(v, out);
        }
        let home = self.homes.loc(v);
        let (mut a, mut b) = (a, b);
        if !matches!(op, Bin::Sub | Bin::NatSub)
            && (matches!(self.homes.loc(a), Loc::Num(_) | Loc::Wide(_))
                || self.homes.loc(b) == home)
        {
            (a, b) = (b, a);
        }
        let right = self.source(b);
        let out = self.output(v);
        if let (Loc::Reg(left), Loc::Num(n)) = (self.homes.loc(a), right) {
            if op == Bin::Mul {
                let opcode = if i8::try_from(n).is_ok() { 0x6b } else { 0x69 };
                self.op(opcode, out, Rm::Reg(left));
                self.immediate(n);
                return self.give(v, out);
            }
            if op == Bin::Add && left != out {
                self.op(LEA, out, Rm::Mem(left, n));
                return self.give(v, out);
            }
        }
        // Work in rax if the output still holds the right operand.
        let r = if right == Loc::Reg(out) && self.homes.loc(a) != right {
            RAX
        } else {
            out
        };
        self.copy(Loc::Reg(r), self.homes.loc(a));
        let (opcode, extension): (u16, _) = match op {
            Bin::Add => (0x03, 0),
            Bin::Or => (0x0b, 1),
            Bin::And => (0x23, 4),
            Bin::Sub | Bin::NatSub => (0x2b, 5),
            Bin::Xor => (0x33, 6),
            _ => (0x0faf, 0),
        };
        match right {
            Loc::Num(n) if op == Bin::Mul => {
                self.op(0x69, r, Rm::Reg(r));
                self.out.extend(n.to_le_bytes());
            }
            Loc::Num(n) => self.group(extension, Rm::Reg(r), n),
            _ => self.op(opcode, r, self.rm(right)),
        }
        if op == Bin::NatSub {
            self.out.extend([0x73, 3]); // Skip the xor when subtraction did not borrow.
            self.op(0x33, r, Rm::Reg(r));
        }
        self.give(v, r);
    }

    // x86 shifts use the low six bits. Larger amounts give zero.
    pub(super) fn shift(&mut self, op: Bin, a: usize, b: usize, v: usize) {
        let extension = if op == Bin::Shl { 4 } else { 5 };
        if let Loc::Num(n) = self.homes.loc(b) {
            let out = self.output(v);
            if (0..64).contains(&n) {
                self.copy(Loc::Reg(out), self.homes.loc(a));
                self.op(0xc1, extension, Rm::Reg(out));
                self.out.push(u8::try_from(n).unwrap());
            } else {
                self.number(out, 0);
            }
            return self.give(v, out);
        }
        self.copy(Loc::Reg(R14), self.homes.loc(b));
        self.copy(Loc::Reg(RAX), self.homes.loc(a));
        self.out.extend([0x51, 0x4c, 0x89, 0xf1]); // push rcx; mov rcx,r14
        self.op(0xd3, extension, Rm::Reg(RAX));
        // cmp rcx,64; jb +2; xor eax,eax; pop rcx
        self.out
            .extend([0x48, 0x83, 0xf9, 64, 0x72, 2, 0x31, 0xc0, 0x59]);
        self.give(v, RAX);
    }

    /// `ready` says that the instruction before divided the same operands.
    pub(super) fn divide(&mut self, op: Bin, a: usize, b: usize, v: usize, ready: bool) {
        let signed = matches!(op, Bin::Div | Bin::Rem);
        let quotient = matches!(op, Bin::Div | Bin::UDiv);
        // Rounding down makes division by a power of two a shift.
        if let Loc::Num(n) = self.homes.loc(b)
            && n > 0
            && n & (n - 1) == 0
        {
            let out = self.output(v);
            self.copy(Loc::Reg(out), self.homes.loc(a));
            if quotient {
                self.op(0xc1, if signed { 7 } else { 5 }, Rm::Reg(out));
                self.out.push(n.trailing_zeros().to_le_bytes()[0]);
            } else {
                self.group(4, Rm::Reg(out), n - 1);
            }
            return self.give(v, out);
        }
        if !ready {
            self.copy(Loc::Reg(R14), self.homes.loc(b));
            self.copy(Loc::Reg(RAX), self.homes.loc(a));
            self.external(0xe8, if signed { DIVIDE } else { UDIVIDE });
        }
        self.give(v, if quotient { RAX } else { R14 });
    }

    /// An XMM register that holds the value.
    fn double(&mut self, v: usize, scratch: u8) -> u8 {
        if let Loc::Xmm(x) = self.homes.loc(v) {
            return x;
        }
        self.copy(Loc::Xmm(scratch), self.homes.loc(v));
        scratch
    }

    fn double_source(&mut self, loc: Loc) -> Rm {
        if let Loc::Reg(_) = loc {
            self.copy(Loc::Xmm(1), loc);
            return Rm::Reg(1);
        }
        self.rm(loc)
    }

    pub(super) fn float(&mut self, op: Bin, a: usize, b: usize, v: usize) {
        let home = self.homes.loc(v);
        let out = match home {
            Loc::Xmm(x) => x,
            _ => 0,
        };
        let (mut a, mut b) = (a, b);
        let opcode = match op {
            Bin::Float => {
                let from = match self.homes.loc(a) {
                    loc @ Loc::Slot(_) => self.rm(loc),
                    _ => Rm::Reg(self.input(a, RAX)),
                };
                // The conversion keeps the upper half. Clear it first.
                self.encode(0x40, 0x0f57, out, Rm::Reg(out));
                self.out.push(0xf2);
                self.op(0x0f2a, out, from);
                return self.copy(home, Loc::Xmm(out));
            }
            Bin::FCompare(code) => {
                if code > 4 {
                    (a, b) = (b, a);
                }
                self.copy(Loc::Xmm(0), self.homes.loc(a));
                let right = self.double_source(self.homes.loc(b));
                self.sse(0xf2, 0xc2, 0, right);
                self.out.push(if code > 4 { code - 4 } else { code });
                self.copy(Loc::Reg(RAX), Loc::Xmm(0));
                self.group(4, Rm::Reg(RAX), 1);
                return self.give(v, RAX);
            }
            Bin::FAdd => 0x58,
            Bin::FMul => 0x59,
            Bin::FSub => 0x5c,
            Bin::FDiv => 0x5e,
            _ => 0x51, // sqrt, with both operands the same
        };
        if matches!(op, Bin::FAdd | Bin::FMul) && self.homes.loc(b) == home {
            (a, b) = (b, a);
        }
        let right = self.double_source(self.homes.loc(b));
        let x = if self.homes.loc(b) == home && self.homes.loc(a) != home {
            0
        } else {
            out
        };
        self.copy(Loc::Xmm(x), self.homes.loc(a));
        self.sse(0xf2, opcode, x, right);
        self.copy(home, Loc::Xmm(x));
    }
}
