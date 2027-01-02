//! Arithmetic on values in their homes. rax, r14, xmm0 and xmm1 are scratch.
//! Each function writes its last instruction first.
use super::select::Insts;
use super::x86::{HALF, LEA, LOAD, LOAD_BYTE, LOAD_SHORT, QUAD, R14, RAX, RCX, RDX, Rm};
use super::{
    BITS, Bin, Code, EQUAL, Exact, Host, Val,
    homes::{Homes, Loc},
};
use faun_tiny::ssa::{Inst, Repr};

impl Homes {
    fn positive(&self, v: Val) -> bool {
        self.ranges[v.index()].min > 0
    }
}

impl Code {
    // A general register, a slot or a constant. XMM values go through r14.
    const fn operand(&self, loc: Loc) -> Loc {
        match loc {
            // Standalone helpers have no constant pool.
            Loc::Wide(_) if self.helpers.is_empty() => Loc::Reg(R14),
            Loc::Double(_) => Loc::Reg(R14),
            loc => loc,
        }
    }

    pub(super) fn compare_doubles(&mut self, a: Val, b: Val) {
        let end = self.position();
        // ucomisd sets ZF for both equal and unordered operands.
        let equal = self.back(Some(EQUAL));
        let operands = [a, b].map(|v| self.homes.loc(v));
        let [x, y] = operands;
        let right = Self::double_source(y);
        self.sse(0x66, 0x2e, Self::double(x, 0), self.rm(right));
        self.copy(right, y);
        self.copy(Loc::Double(Self::double(x, 0)), x);
        self.leave_fast(Host::CompareF64, operands, Loc::None, end, [equal]);
    }

    pub(super) fn order(&mut self, gt: u8, ge: u8, out: u8) {
        if ge == super::BELOW ^ 1 {
            // Add one to (a > b), minus the borrow from comparing a and b.
            self.put([0xff]);
            self.encode(0x40, 0x83, 3, Rm::Reg(out)); // sbb out, -1
            self.set(gt, out);
        } else {
            self.encode(0x40, 0x0fb6, out, Rm::Reg(RAX));
            self.put([0x44, 0x00, 0xf0]); // add al, r14b
            self.put([0x41, 0x0f, 0x90 | ge, 0xc6]); // setge r14b
            self.put([0x0f, 0x90 | gt, 0xc0]); // setg al
        }
    }

    pub(super) fn set(&mut self, cc: u8, out: u8) {
        self.encode(0x40, 0x0fb6, out, Rm::Reg(RAX));
        self.put([0x0f, 0x90 | cc, 0xc0]); // setcc al
    }

    pub(super) fn compare_words(&mut self, a: Loc, b: Loc) {
        let right = self.operand(b);
        let left = match (a, right) {
            (Loc::Reg(_), _) | (Loc::Slot(_), Loc::Num(_) | Loc::Reg(_)) => a,
            _ => Loc::Reg(RAX),
        };
        match (left, right) {
            (Loc::Reg(r), Loc::Num(0)) => self.op(0x85, r, Rm::Reg(r)),
            (_, Loc::Num(n)) => self.group(7, self.rm(left), n),
            (Loc::Reg(r), _) => self.op(0x3b, r, self.rm(right)),
            (Loc::Slot(_), Loc::Reg(r)) => self.op(0x39, r, self.rm(left)),
            _ => unreachable!("an operand must be a register or a constant"),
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
        let (loaded, load) = code[i];
        let (base, index, size) = match load {
            Inst::Length(base) => (base, None, self.width(loaded)),
            Inst::Field(base, i) => (base, None, self.place(base, loaded, i).1),
            Inst::Read(list, index, i) => (list, Some(index), self.part(list, i).1),
            _ => return None,
        };
        let number = self.compares_with(loaded, size, a, b, index.is_none())?;
        self.homes.read(base, 0);
        self.homes.locate(index.into_iter().chain([base]));
        if let Some(index) = index {
            self.homes.read(index, 0);
        }
        let from = match load {
            Inst::Field(_, i) => Rm::Mem(self.input(base, RAX), self.place(base, loaded, i).0),
            Inst::Read(list, index, i) => self.item(list, index, i).0,
            _ => Rm::Mem(self.input(base, RAX), 0),
        };
        match number {
            Loc::Num(n) => self.compare_memory(size, from, n),
            loc => {
                let opcode = if loaded == a { 0x39 } else { 0x3b };
                let r = Self::source(loc, R14);
                self.op(opcode, r, from);
                self.copy(Loc::Reg(r), loc);
            }
        }
        match index {
            Some(index) => self.locate(base, index),
            None => self.fetch(base, RAX),
        }
        Some(&code[..i])
    }

    /// The small number or the register that `loaded` can be compared with while
    /// it's still in memory, where it takes `size` bytes. A number in the frame needs
    /// `spare`, a register that the address of `loaded` doesn't take.
    fn compares_with(&mut self, loaded: Val, size: u8, a: Val, b: Val, spare: bool) -> Option<Loc> {
        let other = if loaded == a { b } else { a };
        if loaded != a && loaded != b
            || a == b
            || self.homes.loc(loaded) != Loc::None
            || self.homes.double(loaded)
            || !self.homes.small(a) && !self.homes.small(b)
        {
            return None;
        }
        let (ty, with) = (self.homes.ty(loaded), self.homes.ty(other));
        if size != 8 && ty != Repr::BOOL && (!ty.wraps() || with == Repr::INT) {
            return None; // A signed comparison would read the sign elsewhere.
        }
        // A part of a word can only be compared with a number of its size.
        match self.homes.loc(other) {
            Loc::Num(n) if loaded == a && (size == 8 || (0..128).contains(&n)) => Some(Loc::Num(n)),
            Loc::Num(_) | Loc::Wide(_) => None,
            _ if size != 8 => None,
            _ => Some(self.homes.read(other, 0))
                .filter(|loc| matches!(loc, Loc::Reg(_)) || spare && matches!(loc, Loc::Slot(_))),
        }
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
        let right = self.operand(b);
        match (op, a, right) {
            (Bin::Mul, Loc::Reg(_) | Loc::Slot(_), Loc::Num(n)) => {
                self.immediate(n);
                let opcode = if i8::try_from(n).is_ok() { 0x6b } else { 0x69 };
                return self.sized(rex, opcode, r, self.rm(a));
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

    pub(super) fn shift(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        self.shift_or_rotate(if op == Bin::Shl { 4 } else { 5 }, a, b, v);
    }

    // Rotates want x86's masked count. Shifts past the width give zero.
    pub(super) fn shift_or_rotate(&mut self, extension: u8, a: Val, b: Val, v: Val) {
        let rotate = extension == 1;
        let ty = self.homes.ty(v);
        let half = rotate || ty == Repr::U32 && self.homes.within(b, 31);
        let width = if half { HALF } else { QUAD };
        let below = rotate || self.homes.within(b, 63);
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        let amount = Loc::Reg(RCX);
        let out = self.output(v);
        let scratch = !matches!(b, Loc::Num(_)) && [amount, b].contains(&Loc::Reg(out));
        let r = if scratch { RAX } else { out };
        self.give(v, r);
        if extension == 4 && !half {
            self.truncate(ty, r);
        }
        if let Loc::Num(n) = b {
            if !rotate && !(0..64).contains(&n) {
                return self.number(out, 0);
            }
            self.put([n.to_le_bytes()[0]]);
            self.sized(width, 0xc1, extension, Rm::Reg(r));
        } else {
            let saved = if b == amount { 0 } else { self.borrow(RCX) };
            self.restore(saved);
            if !below {
                self.op(0x33, r, Rm::Reg(r));
                self.put([0x48, 0x83, 0xf9, 64, 0x72, 3]); // cmp rcx,64; jb +3
            }
            self.sized(width, 0xd3, extension, Rm::Reg(r));
            self.copy(amount, b);
            self.save(saved);
        }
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

    /// Without a routine, the instruction before gives this result too. It then
    /// leaves the quotient in rax and the remainder in r14.
    #[expect(clippy::too_many_lines, reason = "most of it shares the registers")]
    pub(super) fn divide(
        &mut self,
        op: Bin,
        [a, b]: [Val; 2],
        v: Val,
        routine: Option<Exact>,
        sum: bool,
    ) {
        let quotient = op == Bin::Div;
        let small = self.homes.small(a);
        // A word that isn't a number can use all its bits.
        let bits = match self.homes.ranges[a.index()].bits() {
            _ if !small => BITS,
            bits if bits > BITS => 64,
            bits => bits,
        };
        // With both operands small, a natural is a machine word.
        let natural = self.homes.ty(v) != Repr::INT;
        let word = natural && small && self.homes.small(b);
        let from = a;
        let zero = !self.homes.positive(b);
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        if let Loc::Num(n) = b
            && u32::try_from(n).is_ok_and(u32::is_power_of_two)
        {
            return self.divide_by_power(op, from, n, v);
        }
        let Some(routine) = routine else {
            return self.give(v, if quotient { RAX } else { R14 });
        };
        let pair = routine == Exact::DivRem;
        let saved = self.borrow(RDX);
        let by = match b {
            Loc::Num(n) if natural => reciprocal(n, bits).map(|r| (n, r)),
            _ => None,
        };
        // Let a slow remainder return to rdx too when it is free.
        let moves = pair || saved != 0 || by.is_some();
        let remainder = if moves { R14 } else { RDX };
        self.give(v, if quotient { RAX } else { remainder });
        let end = self.position();
        self.restore(saved);
        let mut tests = [0; 2];
        if let Some((n, reciprocal)) = by {
            self.multiply_back(a, n, reciprocal, [quotient || pair, !quotient || pair]);
            self.save(saved);
            tests[0] = self.check_large(from);
        } else {
            if moves && (pair || !quotient) {
                self.copy(Loc::Reg(R14), Loc::Reg(RDX));
            }
            let dividend = if word { a } else { Loc::Reg(RAX) };
            self.divide_words(dividend, b, [zero, sum && !quotient && !pair]);
            self.save(saved);
            if !word {
                tests[0] = self.check_naturals(b);
                self.copy(Loc::Reg(RAX), a);
            }
        }
        let to = if pair || quotient { RAX } else { remainder };
        self.leave_fast(routine, [a, b], Loc::Reg(to), end, tests);
    }

    /// Leave negative operands and large integers to the runtime. The other operand
    /// is in rax.
    fn check_naturals(&mut self, b: Loc) -> usize {
        let test = self.back(Some(5));
        self.shift_by(5, R14, BITS);
        self.op(0x0b, R14, Rm::Reg(RAX));
        self.copy(Loc::Reg(R14), b);
        test
    }

    /// Divide `a` by `b`. Leave the quotient in rax and the remainder in rdx. If
    /// the dividend probably `wraps` past `b` at most once, first try to do without the
    /// division. Then rax doesn't get the quotient.
    fn divide_words(&mut self, a: Loc, b: Loc, [zero, wraps]: [bool; 2]) {
        let by = match b {
            Loc::Reg(r) if r != RDX => r,
            _ => R14,
        };
        let end = self.position();
        self.op(0xf7, 6, Rm::Reg(by));
        if zero {
            // A zero divisor leaves the dividend as the remainder.
            self.put([0x75, 4, 0x48, 0x92, 0xeb, 3]); // jne +4; xchg rax,rdx; jmp +3
            self.op(0x85, by, Rm::Reg(by));
        }
        self.put([0x31, 0xd2]); // xor edx,edx
        // Load rax last, but before the subtraction changes `a`.
        let changes = wraps && a == Loc::Reg(RDX);
        if !changes {
            self.copy(Loc::Reg(RAX), a);
        }
        if wraps {
            self.below(by, end);
            self.op(0x2b, RDX, Rm::Reg(by));
            if changes {
                self.copy(Loc::Reg(RAX), a);
            }
            self.below(by, end);
            self.copy(Loc::Reg(RDX), a);
        }
        self.copy(Loc::Reg(by), b);
    }

    /// Skip to `end` if rdx is less than `by`.
    fn below(&mut self, by: u8, end: usize) {
        let skip = u8::try_from(self.position() - end).unwrap();
        self.put([0x72, skip]); // jb
        self.op(0x3b, RDX, Rm::Reg(by));
    }

    fn divide_by_power(&mut self, op: Bin, from: Val, n: i32, v: Val) {
        let a = self.homes.loc(from);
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
        if ty.exact() {
            let test = self.check_large(from);
            let routine = if quotient { Exact::Div } else { Exact::Rem };
            self.leave_fast(routine, [a, Loc::Num(n)], Loc::Reg(out), end, [test]);
        }
    }

    /// Divide by a constant with a multiplication, which is several times
    /// faster. Changes rdx, and leaves the quotient in rax and the remainder in
    /// r14, if they're wanted.
    fn multiply_back(
        &mut self,
        a: Loc,
        n: i32,
        (factor, shift, wide): Reciprocal,
        wants: [bool; 2],
    ) {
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
        // The product goes over a dividend in rdx.
        let from = match a {
            Loc::Reg(RDX) if wide => Loc::Reg(R14),
            Loc::Reg(_) | Loc::Slot(_) if !remainder => a,
            _ => Loc::Reg(R14),
        };
        if wide {
            // Add the dividend without losing the highest bit of the sum. Half of
            // the difference plus the smaller number is half of the sum.
            self.op(0x03, RDX, Rm::Reg(RAX));
            self.shift_by(5, RAX, 1);
            self.op(0x2b, RAX, Rm::Reg(RDX));
            self.copy(Loc::Reg(RAX), from);
        }
        self.op(0xf7, 4, self.rm(from));
        self.number(RAX, factor.cast_signed());
        self.copy(from, a);
    }

    pub(super) const fn double(loc: Loc, scratch: u8) -> u8 {
        match loc {
            Loc::Double(x) => x,
            _ => scratch,
        }
    }

    // An XMM register, a slot or a constant. General registers go through xmm1.
    pub(super) const fn double_source(loc: Loc) -> Loc {
        match loc {
            Loc::Reg(_) => Loc::Double(1),
            loc => loc,
        }
    }

    fn double_from(&mut self, from: Val, v: Val) {
        let (a, home) = (self.homes.loc(from), self.homes.loc(v));
        let out = Self::double(home, 0);
        let to = Loc::Double(out);
        self.copy(home, to);
        let end = self.out.position();
        let rm = if let Loc::Slot(_) = a {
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
            let test = self.check(from);
            self.leave_fast(Exact::Double, [a, Loc::None], to, end, [test]);
        }
    }

    pub(super) fn float(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let home = self.homes.loc(v);
        let out = Self::double(home, 0);
        let (from, mut a, mut b) = (a, self.homes.loc(a), self.homes.loc(b));
        let opcode = match op {
            Bin::To => return self.double_from(from, v),
            Bin::Add => 0x58,
            Bin::Mul => 0x59,
            Bin::Sub => 0x5c,
            Bin::Div => 0x5e,
            Bin::Min | Bin::Max => return self.bound(op, a, b, home),
            _ => 0x51, // sqrt, with both operands the same
        };
        if matches!(op, Bin::Add | Bin::Mul) && (b == home || b == Loc::Double(out)) {
            (a, b) = (b, a);
        }
        let right = Self::double_source(b);
        if let Loc::Double(left) = a
            && left != out
        {
            // The form with three operands needs no copy.
            self.copy(home, Loc::Double(out));
            self.avx(false, 0xf2, (1, opcode), out, left, self.rm(right));
            return self.copy(right, b);
        }
        let x = if b == home && a != home { 0 } else { out };
        self.copy(home, Loc::Double(x));
        self.sse(0xf2, opcode.into(), x, self.rm(right));
        self.copy(Loc::Double(x), a);
        self.copy(right, b);
    }

    /// The smaller or larger of a double and a constant other than -0.0 and NaN.
    fn bound(&mut self, op: Bin, x: Loc, n: Loc, home: Loc) {
        let out = Self::double(home, 0);
        self.copy(home, Loc::Double(out));
        // Both give the second operand if one of them is NaN or both are zeros.
        if op == Bin::Min {
            let left = Self::double(x, 0);
            self.avx(false, 0xf2, (1, 0x5d), out, left, self.rm(n));
            return self.copy(Loc::Double(left), x);
        }
        let right = Self::double_source(x);
        let most = if n == Loc::Num(0) {
            self.avx(false, 0xf2, (1, 0x58), out, 0, Rm::Reg(1)); // -0.0 + 0.0 is 0.0.
            1
        } else {
            out
        };
        self.avx(false, 0xf2, (1, 0x5f), most, 0, self.rm(right));
        self.copy(Loc::Double(0), n);
        self.copy(right, x);
    }
}

/// A factor, a shift and whether the factor is `2^64` more than the first number.
type Reciprocal = (u64, u32, bool);

/// Divide any number with this many bits by `n`: the quotient is
/// `(x * factor) >> (64 + shift)`. A factor of 65 bits needs one more shift,
/// which the addition of the dividend does.
fn reciprocal(n: i32, bits: u32) -> Option<Reciprocal> {
    let n = u128::try_from(n).ok().filter(|n| !n.is_power_of_two())?;
    let shift = n.checked_ilog2()?;
    let power = 1_u128 << (64 + shift);
    let factor = power.div_ceil(n);
    // Rounding the factor up adds this much too often.
    let excess = factor * n - power;
    if bits < 64 || excess <= 1 << shift {
        return Some((u64::try_from(factor).ok()?, shift, false));
    }
    let factor = (2 * power).div_ceil(n) - (1 << 64);
    Some((u64::try_from(factor).ok()?, shift, true))
}

#[test]
fn reciprocals_divide_exactly() {
    for n in (3..2000).chain([139_968, 1_000_000_007, i32::MAX - 1, i32::MAX]) {
        for bits in [8, 48, 61, 64] {
            let Some((factor, shift, wide)) = reciprocal(n, bits) else {
                continue;
            };
            let n = u64::try_from(n).unwrap();
            let most = u64::MAX >> (64 - bits);
            let last = most / n * n; // the last multiple
            for x in [0, 1, n - 1, n, last.saturating_sub(1), last, most] {
                let high = (u128::from(x) * u128::from(factor)) >> 64;
                let quotient = if wide {
                    u128::midpoint(high, u128::from(x))
                } else {
                    high
                } >> shift;
                assert_eq!(quotient, u128::from(x / n), "{x} / {n}");
            }
        }
    }
}
