//! Arithmetic on values in their homes. rax, r14, xmm0 and xmm1 are scratch.
//! Each function writes its last instruction first.
use super::exact::BITS;
use super::x86::{LEA, LOAD, R14, RAX, RDX, Rm};
use super::{Bin, Code, EQUAL, Exact, Host, Val, homes::Loc};
use faun_tiny::ssa::Repr;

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

    /// Drop the bits above a word's width.
    pub(super) fn truncate(&mut self, ty: Repr, r: u8) {
        match ty {
            Repr::U8 => self.group(4, Rm::Reg(r), 255),
            Repr::U16 => self.group(4, Rm::Reg(r), 0xffff),
            Repr::U32 => self.encode(0x40, LOAD, r, Rm::Reg(r)),
            _ => {}
        }
    }

    pub(super) fn binary_word(&mut self, op: Bin, mut a: Loc, mut b: Loc, to: Loc, ty: Repr) {
        let out = Self::source(to, RAX);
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
        if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            self.truncate(ty, r);
        }
        self.word(op, a, b, r);
    }

    /// Compute in a register that can hold the left operand but not the right.
    pub(super) fn word(&mut self, op: Bin, mut a: Loc, mut b: Loc, r: u8) {
        if op != Bin::Sub && matches!(a, Loc::Num(_) | Loc::Wide(_)) {
            (a, b) = (b, a);
        }
        let right = Self::operand(b);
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
                return self.op(LEA, r, Rm::Index(left, right, 1, 0));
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
        let small = self.homes.small(a);
        let bits = if small { self.homes.bits(a) } else { BITS };
        // With both operands small, a natural is a machine word.
        let natural = self.homes.ty(v) != Repr::INT;
        let word = natural && small && self.homes.small(b);
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        if let Loc::Num(n) = b
            && u32::try_from(n).is_ok_and(u32::is_power_of_two)
        {
            return self.divide_by_power(op, a, n, v, small);
        }
        self.give(v, if quotient { RAX } else { R14 });
        if ready {
            return;
        }
        if let Loc::Num(n) = b
            && natural
            && let Some(reciprocal) = reciprocal(n, bits)
        {
            let end = self.out.position();
            self.multiply_back(a, n, reciprocal);
            if !small {
                let test = self.check(a);
                self.leave_fast(Exact::Div, [a, b], Loc::Reg(RAX), end, [test, 0]);
            }
            return;
        }
        let end = self.position();
        // A zero divisor leaves the dividend as the remainder.
        self.put([0x52, 0x31, 0xd2, 0x49, 0xf7, 0xf6, 0x49, 0x89, 0xd6, 0x5a]);
        self.put([0x4d, 0x85, 0xf6, 0x75, 4, 0x49, 0x96, 0xeb, 10]);
        self.copy(Loc::Reg(R14), b);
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
    /// faster. Like the routine, leave the quotient in rax and the remainder
    /// in r14.
    fn multiply_back(&mut self, a: Loc, n: i32, (factor, shift): (u64, u32)) {
        self.op(0x03, R14, self.rm(a));
        self.op(0xf7, 3, Rm::Reg(R14)); // neg
        self.put(n.to_le_bytes());
        self.op(0x69, R14, Rm::Reg(RAX));
        self.copy(Loc::Reg(RAX), Loc::Reg(R14));
        self.shift_by(5, R14, shift);
        // The high half goes to rdx, which may hold a value.
        self.op(0x87, RDX, Rm::Reg(R14));
        self.op(0xf7, 4, Rm::Reg(RDX));
        self.op(0x87, RDX, Rm::Reg(R14));
        self.number(R14, factor.cast_signed());
        self.copy(Loc::Reg(RAX), a);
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
