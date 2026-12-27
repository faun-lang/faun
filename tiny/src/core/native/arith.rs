//! Arithmetic on values in their homes. rax, r14, xmm0 and xmm1 are scratch.
//! Each function writes its last instruction first.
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

    /// The condition code that a branch can test after `compare`.
    pub(super) const fn branch(self) -> Option<u8> {
        match self {
            // Unordered inputs set carry, so test above or at least.
            Self::FCompare(1 | 5) => Some(7),
            Self::FCompare(2 | 6) => Some(3),
            _ => self.condition(),
        }
    }
}

impl Code {
    /// The general register that will hold the value, once it's fetched.
    pub(super) fn input(&self, v: usize, scratch: u8) -> u8 {
        match self.homes.loc(v) {
            Loc::Reg(r) => r,
            _ => scratch,
        }
    }

    /// Load a value into the scratch register given to `input`, if it's needed.
    pub(super) fn fetch(&mut self, v: usize, scratch: u8) {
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
    pub(super) fn output(&self, v: usize) -> u8 {
        self.input(v, RAX)
    }

    pub(super) fn give(&mut self, v: usize, r: u8) {
        self.copy(self.homes.loc(v), Loc::Reg(r));
    }

    /// Set the flags for `Bin::branch`.
    pub(super) fn compare(&mut self, op: Bin, a: Loc, b: Loc) {
        if let Bin::FCompare(code) = op {
            let (a, b) = if code > 4 { (a, b) } else { (b, a) };
            let (left, right) = (Self::double(a, 0), Self::double_source(b));
            self.sse(0x66, 0x2e, left, self.rm(right)); // ucomisd
            self.copy(right, b);
            return self.copy(Loc::Xmm(left), a);
        }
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

    pub(super) fn binary(&mut self, op: Bin, a: usize, b: usize, v: usize) {
        let home = self.homes.loc(v);
        let out = self.output(v);
        let (mut a, mut b) = (self.homes.loc(a), self.homes.loc(b));
        if let Some(cc) = op.condition() {
            self.give(v, out);
            self.encode(0x40, 0x0fb6, out, Rm::Reg(RAX));
            self.put([0x0f, 0x90 | cc, 0xc0]); // setcc al
            return self.compare(op, a, b);
        }
        if !matches!(op, Bin::Sub | Bin::NatSub)
            && (matches!(a, Loc::Num(_) | Loc::Wide(_)) || b == home)
        {
            (a, b) = (b, a);
        }
        let right = Self::source(b);
        if let (Loc::Reg(left), Loc::Num(n)) = (a, right) {
            if op == Bin::Mul {
                self.give(v, out);
                self.immediate(n);
                let opcode = if i8::try_from(n).is_ok() { 0x6b } else { 0x69 };
                return self.op(opcode, out, Rm::Reg(left));
            }
            if op == Bin::Add && left != out {
                self.give(v, out);
                return self.op(LEA, out, Rm::Mem(left, n));
            }
        }
        // Work in rax if the output still holds the right operand.
        let r = if right == Loc::Reg(out) && a != right {
            RAX
        } else {
            out
        };
        self.give(v, r);
        if op == Bin::NatSub {
            self.op(0x33, r, Rm::Reg(r));
            self.put([0x73, 3]); // Skip the xor when subtraction did not borrow.
        }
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
    pub(super) fn shift(&mut self, op: Bin, a: usize, b: usize, v: usize) {
        let extension = if op == Bin::Shl { 4 } else { 5 };
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        if let Loc::Num(n) = b {
            let out = self.output(v);
            self.give(v, out);
            if (0..64).contains(&n) {
                self.shift_by(extension, out, n.cast_unsigned());
                self.copy(Loc::Reg(out), a);
            } else {
                self.number(out, 0);
            }
            return;
        }
        self.give(v, RAX);
        // cmp rcx,64; jb +2; xor eax,eax; pop rcx
        self.put([0x48, 0x83, 0xf9, 64, 0x72, 2, 0x31, 0xc0, 0x59]);
        self.op(0xd3, extension, Rm::Reg(RAX));
        self.put([0x51, 0x4c, 0x89, 0xf1]); // push rcx; mov rcx,r14
        self.copy(Loc::Reg(RAX), a);
        self.copy(Loc::Reg(R14), b);
    }

    fn shift_by(&mut self, extension: u8, r: u8, n: u32) {
        self.put([n.to_le_bytes()[0]]);
        self.op(0xc1, extension, Rm::Reg(r));
    }

    /// `ready` says that the instruction before divides the same operands.
    pub(super) fn divide(&mut self, op: Bin, a: usize, b: usize, v: usize, ready: bool) {
        let signed = matches!(op, Bin::Div | Bin::Rem);
        let quotient = matches!(op, Bin::Div | Bin::UDiv);
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        // Rounding down makes division by a power of two a shift.
        if let Loc::Num(n) = b
            && n > 0
            && n & (n - 1) == 0
        {
            let out = self.output(v);
            self.give(v, out);
            if quotient {
                self.shift_by(if signed { 7 } else { 5 }, out, n.trailing_zeros());
            } else {
                self.group(4, Rm::Reg(out), n - 1);
            }
            return self.copy(Loc::Reg(out), a);
        }
        self.give(v, if quotient { RAX } else { R14 });
        if !ready {
            self.external(0xe8, if signed { DIVIDE } else { UDIVIDE });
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

    pub(super) fn float(&mut self, op: Bin, a: usize, b: usize, v: usize) {
        let home = self.homes.loc(v);
        let out = Self::double(home, 0);
        let (from, mut a, mut b) = (a, self.homes.loc(a), self.homes.loc(b));
        let opcode = match op {
            Bin::Float => {
                self.copy(home, Loc::Xmm(out));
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
                return self.copy(rm, a);
            }
            Bin::FCompare(code) => {
                if code > 4 {
                    (a, b) = (b, a);
                }
                self.give(v, RAX);
                self.group(4, Rm::Reg(RAX), 1);
                self.copy(Loc::Reg(RAX), Loc::Xmm(0));
                self.put([if code > 4 { code - 4 } else { code }]);
                // The offset of a constant would have to allow for the last byte.
                let right = Self::double(b, 1);
                self.sse(0xf2, 0xc2, 0, Rm::Reg(right));
                self.copy(Loc::Xmm(right), b);
                return self.copy(Loc::Xmm(0), a);
            }
            Bin::FAdd => 0x58,
            Bin::FMul => 0x59,
            Bin::FSub => 0x5c,
            Bin::FDiv => 0x5e,
            _ => 0x51, // sqrt, with both operands the same
        };
        if matches!(op, Bin::FAdd | Bin::FMul) && b == home {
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
