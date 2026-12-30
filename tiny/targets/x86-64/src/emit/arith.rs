//! Arithmetic on values in their homes. rax, r14, xmm0 and xmm1 are scratch.
//! Each function writes its last instruction first.
use super::select::{Insts, field};
use super::x86::{HALF, LEA, LOAD, LOAD_BYTE, LOAD_SHORT, QUAD, R14, RAX, RCX, RDX, Rm};
use super::{BITS, Bin, Code, EQUAL, Exact, Host, Val, homes::Loc};
use faun_tiny::ssa::{Inst, Repr, wide};

impl Code {
    // A small constant, a general register or a slot. Others go through r14.
    const fn operand(loc: Loc) -> Loc {
        match loc {
            Loc::Wide(_) | Loc::Double(_) => Loc::Reg(R14),
            loc => loc,
        }
    }

    pub(super) fn compare_doubles(&mut self, a: Val, b: Val) {
        let end = self.position();
        // ucomisd sets ZF for both equal and unordered operands.
        let equal = self.back(Some(EQUAL));
        let operands = [a, b].map(|v| self.homes.loc(v));
        let [x, y] = operands;
        self.sse(0x66, 0x2e, Self::double(x, 0), Rm::Reg(Self::double(y, 1)));
        self.copy(Loc::Double(Self::double(y, 1)), y);
        self.copy(Loc::Double(Self::double(x, 0)), x);
        self.leave_fast(Host::CompareF64, operands, Loc::None, end, [equal, 0]);
    }

    pub(super) fn set(&mut self, cc: u8, out: u8) {
        self.encode(0x40, 0x0fb6, out, Rm::Reg(RAX));
        self.put([0x0f, 0x90 | cc, 0xc0]); // setcc al
    }

    pub(super) fn compare_words(&mut self, a: Loc, b: Loc) {
        let right = Self::operand(b);
        let left = match (a, right) {
            (Loc::Reg(_), _) | (Loc::Slot(_), Loc::Num(_)) => a,
            _ => Loc::Reg(RAX),
        };
        match (left, right) {
            (Loc::Reg(r), Loc::Num(0)) => self.op(0x85, r, Rm::Reg(r)),
            (_, Loc::Num(n)) => self.group(7, self.rm(left), n),
            (Loc::Reg(r), _) => self.op(0x3b, r, self.rm(right)),
            _ => unreachable!("only a constant is compared with a slot"),
        }
        self.copy(left, a);
        self.copy(right, b);
    }

    /// Compare a value with one that the code before loads just for this. Give
    /// back the code before the load.
    pub(super) fn compare_in_place<'a>(
        &mut self,
        code: Insts<'a>,
        a: Val,
        b: Val,
    ) -> Option<Insts<'a>> {
        let i = code.iter().rposition(|c| !matches!(c.1, Inst::Num(_)))?;
        let (v, load) = code[i];
        let other = if v == a { b } else { a };
        if v != a && v != b
            || a == b
            || self.homes.loc(v) != Loc::None
            || self.homes.double(v)
            || !self.homes.small(a) && !self.homes.small(b)
        {
            return None;
        }
        let (base, index, size) = match load {
            Inst::Length(base) | Inst::Field(base, _) => (base, None, self.width(v)),
            Inst::Read(list, index, _) => (list, Some(index), self.stride(list)),
            _ => return None,
        };
        let (x, y) = (self.homes.ty(v), self.homes.ty(other));
        if size != 8 && x != Repr::BOOL && (!x.wraps() || y == Repr::INT) {
            return None; // A signed comparison would read the sign elsewhere.
        }
        // A part of a word can only be compared with a number of its size.
        let number = match self.homes.loc(other) {
            Loc::Num(n) if v == a && (size == 8 || (0..128).contains(&n)) => Some(n),
            _ if size != 8 || self.homes.is_number(other) => return None,
            _ => None,
        };
        if number.is_none() && !matches!(self.homes.read(other, 0), Loc::Reg(_)) {
            return None;
        }
        self.homes.read(base, 0);
        if let Some(index) = index {
            self.homes.read(index, 0);
        }
        let from = match load {
            Inst::Field(_, i) => Rm::Mem(self.input(base, RAX), field(wide(i))),
            Inst::Read(list, index, i) => self.item(list, index, i).0,
            _ => Rm::Mem(self.input(base, RAX), 0),
        };
        match (number, self.homes.loc(other)) {
            (Some(n), _) => self.compare_memory(size, from, n),
            (_, Loc::Reg(r)) => self.op(if v == a { 0x39 } else { 0x3b }, r, from),
            _ => unreachable!("the other value has a register"),
        }
        match index {
            Some(index) => self.locate(base, index),
            None => self.fetch(base, RAX),
        }
        Some(&code[..i])
    }

    fn compare_memory(&mut self, size: u8, at: Rm, n: i32) {
        match size {
            1 => {
                self.put([n.to_le_bytes()[0]]);
                self.encode(HALF, 0x80, 7, at);
            }
            2 => {
                self.put([n.to_le_bytes()[0]]);
                self.encode(HALF, 0x83, 7, at);
                self.put([0x66]);
            }
            4 => self.sized_group(HALF, 7, at, n),
            _ => self.group(7, at, n),
        }
    }

    /// Drop the bits above a word's width.
    pub(super) fn truncate(&mut self, ty: Repr, r: u8) {
        match ty {
            Repr::U8 | Repr::U16 | Repr::U32 => self.copy_low(ty, r, Loc::Reg(r)),
            _ => {}
        }
    }

    /// Copy as many bits as a type has.
    pub(super) fn copy_low(&mut self, ty: Repr, to: u8, from: Loc) {
        let ready = matches!(from, Loc::Reg(_) | Loc::Slot(_));
        let rm = self.rm(if ready { from } else { Loc::Reg(to) });
        match ty {
            Repr::U8 => self.op(LOAD_BYTE, to, rm),
            Repr::U16 => self.op(LOAD_SHORT, to, rm),
            Repr::U32 => self.sized(HALF, LOAD, to, rm),
            _ => return self.copy(Loc::Reg(to), from),
        }
        if !ready {
            self.copy(Loc::Reg(to), from);
        }
    }

    /// Add the opposite of a constant, which can write another register. Unlike
    /// a subtraction this doesn't set the carry flag for a borrow.
    pub(super) const fn add_instead(op: Bin, b: Loc) -> (Bin, Loc) {
        match (op, b) {
            (Bin::Sub, Loc::Num(n)) if n != i32::MIN => (Bin::Add, Loc::Num(-n)),
            _ => (op, b),
        }
    }

    pub(super) fn binary_word(&mut self, op: Bin, mut a: Loc, b: Loc, to: Loc, ty: Repr) {
        let out = Self::source(to, RAX);
        let (op, mut b) = Self::add_instead(op, b);
        if op != Bin::Sub && b == Loc::Reg(out) {
            (a, b) = (b, a);
        }
        // Work in rax if the output still holds the right operand.
        let r = if b == Loc::Reg(out) && a != b {
            RAX
        } else {
            out
        };
        self.copy(to, Loc::Reg(r));
        if ty == Repr::U32 {
            return self.word(HALF, op, a, b, r);
        }
        if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            self.truncate(ty, r);
        }
        self.word(QUAD, op, a, b, r);
    }

    /// Compute in a register that can hold the left operand but not the right.
    pub(super) fn word(&mut self, rex: u8, op: Bin, mut a: Loc, mut b: Loc, r: u8) {
        if op != Bin::Sub && matches!(a, Loc::Num(_) | Loc::Wide(_)) {
            (a, b) = (b, a);
        }
        let right = Self::operand(b);
        match (op, a, right) {
            (Bin::Mul, Loc::Reg(left), Loc::Num(n)) => {
                self.immediate(n);
                let opcode = if i8::try_from(n).is_ok() { 0x6b } else { 0x69 };
                return self.sized(rex, opcode, r, Rm::Reg(left));
            }
            (Bin::Add, Loc::Reg(left), Loc::Num(n)) if left != r => {
                return self.sized(rex, LEA, r, Rm::Mem(left, n));
            }
            (Bin::Add, Loc::Reg(left), Loc::Reg(right)) if left != r && b == Loc::Reg(right) => {
                return self.sized(rex, LEA, r, Rm::Index(left, right, 1, 0));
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
                self.sized(rex, 0x69, r, Rm::Reg(r));
            }
            Loc::Num(n) => self.sized_group(rex, extension, Rm::Reg(r), n),
            _ => self.sized(rex, opcode, r, self.rm(right)),
        }
        self.copy(Loc::Reg(r), a);
        self.copy(right, b);
    }

    // x86 shifts use the low six bits. Larger amounts give zero.
    pub(super) fn shift(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let extension = if op == Bin::Shl { 4 } else { 5 };
        let below = self.homes.within(b, 63);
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
        let amount = Loc::Reg(RCX);
        let out = self.output(v);
        let r = if [amount, b].contains(&Loc::Reg(out)) {
            RAX
        } else {
            out
        };
        self.give(v, r);
        if op == Bin::Shl {
            self.truncate(self.homes.ty(v), r);
        }
        let saved = if b == amount { 0 } else { self.borrow(RCX) };
        self.restore(saved);
        if !below {
            self.op(0x33, r, Rm::Reg(r));
            self.put([0x48, 0x83, 0xf9, 64, 0x72, 3]); // cmp rcx,64; jb +3
        }
        self.op(0xd3, extension, Rm::Reg(r));
        self.copy(amount, b);
        self.save(saved);
        self.copy(Loc::Reg(r), a);
    }

    /// The mask of a register to save around code that changes it, if a value
    /// in it is needed later.
    const fn borrow(&mut self, r: u8) -> u32 {
        self.homes.written |= 1 << r;
        self.homes.after & 1 << r
    }

    pub(super) fn shift_by(&mut self, extension: u8, r: u8, n: u32) {
        self.put([n.to_le_bytes()[0]]);
        self.op(0xc1, extension, Rm::Reg(r));
    }

    /// `ready` says that the instruction before divides the same operands. It
    /// then leaves the quotient in rax and the remainder in r14.
    pub(super) fn divide(&mut self, op: Bin, a: Val, b: Val, v: Val, ready: bool) {
        let quotient = op == Bin::Div;
        let small = self.homes.small(a);
        let bits = if small { self.homes.bits(a) } else { BITS };
        // With both operands small, a natural is a machine word.
        let natural = self.homes.ty(v) != Repr::INT;
        let word = natural && small && self.homes.small(b);
        let zero = !self.homes.positive(b);
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        if let Loc::Num(n) = b
            && u32::try_from(n).is_ok_and(u32::is_power_of_two)
        {
            return self.divide_by_power(op, a, n, v, small);
        }
        if ready {
            self.pair = true;
            return self.give(v, if quotient { RAX } else { R14 });
        }
        let pair = std::mem::take(&mut self.pair);
        let saved = self.borrow(RDX);
        let by = match b {
            Loc::Num(n) if natural => reciprocal(n, bits).map(|r| (n, r)),
            _ => None,
        };
        // The routine returns the remainder in r14 too.
        let slow = if by.is_some() { !small } else { !word };
        let both = pair || slow || saved != 0 || by.is_some();
        let remainder = if both { R14 } else { RDX };
        self.give(v, if quotient { RAX } else { remainder });
        let end = self.position();
        self.restore(saved);
        if let Some((n, reciprocal)) = by {
            self.multiply_back(a, n, reciprocal, [quotient || pair, !quotient || pair]);
            self.save(saved);
            if !small {
                let test = self.check(a);
                self.leave_fast(Exact::Div, [a, b], Loc::Reg(RAX), end, [test, 0]);
            }
            return;
        }
        if both && (pair || !quotient) {
            self.copy(Loc::Reg(R14), Loc::Reg(RDX));
        }
        let by = match b {
            Loc::Reg(r) if r != RDX => r,
            _ => R14,
        };
        self.op(0xf7, 6, Rm::Reg(by));
        if zero {
            // A zero divisor leaves the dividend as the remainder.
            self.put([0x75, 4, 0x48, 0x92, 0xeb, 3]); // jne +4; xchg rax,rdx; jmp +3
            self.op(0x85, by, Rm::Reg(by));
        }
        self.put([0x31, 0xd2]); // xor edx,edx
        self.copy(Loc::Reg(by), b);
        self.save(saved);
        let mut tests = [0; 2];
        if !word {
            // A negative operand or a large integer goes to the runtime.
            tests[0] = self.back(Some(5));
            self.shift_by(5, R14, BITS);
            self.op(0x0b, R14, Rm::Reg(RAX));
            self.copy(Loc::Reg(R14), b);
        }
        self.copy(Loc::Reg(RAX), a);
        self.leave_fast(Exact::Div, [a, b], Loc::Reg(RAX), end, tests);
    }

    fn divide_by_power(&mut self, op: Bin, a: Loc, n: i32, v: Val, small: bool) {
        let quotient = op == Bin::Div;
        let ty = self.homes.ty(v);
        let natural = ty != Repr::INT;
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
            let routine = if quotient { Exact::Div } else { Exact::Rem };
            self.leave_fast(routine, [a, Loc::Num(n)], Loc::Reg(out), end, [test, 0]);
        }
    }

    /// Divide by a constant with a multiplication, which is several times
    /// faster. Changes rdx, and leaves the quotient in rax and the remainder in
    /// r14, if they're wanted.
    fn multiply_back(&mut self, a: Loc, n: i32, (factor, shift): (u64, u32), wants: [bool; 2]) {
        let [quotient, remainder] = wants;
        if remainder {
            self.op(0x2b, R14, Rm::Reg(RDX));
            self.immediate(n);
            let opcode = if i8::try_from(n).is_ok() { 0x6b } else { 0x69 };
            self.op(opcode, RDX, Rm::Reg(RDX));
        }
        if quotient {
            self.copy(Loc::Reg(RAX), Loc::Reg(RDX));
        }
        self.shift_by(5, RDX, shift);
        let from = match a {
            Loc::Reg(_) | Loc::Slot(_) if !remainder => a,
            _ => Loc::Reg(R14),
        };
        self.op(0xf7, 4, self.rm(from));
        self.number(RAX, factor.cast_signed());
        self.copy(from, a);
    }

    const fn double(loc: Loc, scratch: u8) -> u8 {
        match loc {
            Loc::Double(x) => x,
            _ => scratch,
        }
    }

    // An XMM register, a slot or a constant. General registers go through xmm1.
    const fn double_source(loc: Loc) -> Loc {
        match loc {
            Loc::Reg(_) => Loc::Double(1),
            loc => loc,
        }
    }

    pub(super) fn float(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let home = self.homes.loc(v);
        let out = Self::double(home, 0);
        let (from, mut a, mut b) = (a, self.homes.loc(a), self.homes.loc(b));
        let opcode = match op {
            Bin::To => {
                self.copy(home, Loc::Double(out));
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
                    let inputs = [a, Loc::None];
                    self.leave_fast(Exact::Double, inputs, Loc::Double(out), end, [test, 0]);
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
        self.copy(home, Loc::Double(x));
        self.sse(0xf2, opcode, x, self.rm(right));
        self.copy(Loc::Double(x), a);
        self.copy(right, b);
    }
}

/// The factor and shift that divide any number with this many bits by `n`:
/// the quotient is `(x * factor) >> (64 + shift)`.
fn reciprocal(n: i32, bits: u32) -> Option<(u64, u32)> {
    let n = u128::try_from(n).ok().filter(|n| !n.is_power_of_two())?;
    let shift = n.checked_ilog2()?;
    let power = 1_u128 << (64 + shift);
    let factor = power.div_ceil(n);
    // Rounding the factor up adds this much too often.
    let excess = factor * n - power;
    let exact = bits < 64 || excess <= 1 << shift;
    exact.then_some((u64::try_from(factor).ok()?, shift))
}

#[test]
fn reciprocals_divide_exactly() {
    for n in (3..2000).chain([139_968, 1_000_000_007, i32::MAX - 1, i32::MAX]) {
        for bits in [8, 48, 61, 64] {
            let Some((factor, shift)) = reciprocal(n, bits) else {
                continue;
            };
            let n = u64::try_from(n).unwrap();
            let most = u64::MAX >> (64 - bits);
            let last = most / n * n; // the last multiple
            for x in [0, 1, n - 1, n, last.saturating_sub(1), last, most] {
                let quotient = (u128::from(x) * u128::from(factor)) >> (64 + shift);
                assert_eq!(quotient, u128::from(x / n), "{x} / {n}");
            }
        }
    }
}
