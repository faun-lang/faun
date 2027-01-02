//! Arithmetic on values in their homes. x0, x17, d0 and d1 are scratch. Each
//! function writes its last instruction first.
use crate::emit::{Code, Insts};
use crate::encode::{
    ADD, ADD_DOUBLE, AND, COMPARE_DOUBLE, DIV, DIV_DOUBLE, DIV_UNSIGNED, EQUAL, LESS, MAX_DOUBLE,
    MIN_NUMBER, MUL, MUL_DOUBLE, NO_BORROW, OR, OVERFLOW, SHL, SHR, SQRT, SUB, SUB_DOUBLE, SUBS,
    TO_DOUBLE, WIDE, X0, X16, X17, XOR, ZERO, shifted_right_signed,
};
use crate::homes::Loc;
use crate::runtime::Own;
use faun_tiny::ssa::{Bin, Host, Repr, Val};

impl Code {
    pub(super) fn double_source(&self, v: Val, scratch: u8) -> u8 {
        match self.homes.loc(v) {
            Loc::Double(x) => x,
            _ => scratch,
        }
    }

    pub(super) fn bring_double(&mut self, v: Val, scratch: u8) {
        let loc = self.homes.loc(v);
        if !matches!(loc, Loc::Double(_)) {
            self.copy(Loc::Double(scratch), loc);
        }
    }

    pub(super) fn double_output(&self, v: Val) -> u8 {
        self.double_source(v, 0)
    }

    pub(super) fn compare_words(&mut self, a: Loc, b: Loc) {
        self.apply(SUBS, ZERO, Self::source(a, X0), b);
        self.bring(a, X0);
    }

    /// The machine can't compare with memory.
    #[expect(clippy::unused_self, reason = "other targets need it")]
    pub(super) const fn compare_in_place<'a>(
        &self,
        _: Insts<'a>,
        _: Val,
        _: Val,
    ) -> Option<Insts<'a>> {
        None
    }

    // The flags work for unsigned conditions. Zeros differ by their sign and
    // every NaN is the same, so a routine compares what seems equal or doesn't
    // have an order.
    pub(super) fn compare_doubles(&mut self, a: Val, b: Val) {
        let end = self.position();
        let unordered = self.back(Some(OVERFLOW));
        let equal = self.back(Some(EQUAL));
        let (x, y) = (self.double_source(a, 0), self.double_source(b, 1));
        self.op(COMPARE_DOUBLE, 0, x, y);
        self.bring_double(b, 1);
        self.bring_double(a, 0);
        self.leave_fast(
            Host::CompareF64,
            [a, b].map(|v| self.homes.loc(v)),
            Loc::None,
            end,
            [unordered, equal],
        );
    }

    /// Drop the bits above a word's width.
    pub(super) fn truncate(&mut self, ty: Repr, r: u8) {
        match ty {
            Repr::U8 => self.apply(AND, r, r, Loc::Num(255)),
            Repr::U16 => self.apply(AND, r, r, Loc::Num(0xffff)),
            Repr::U32 => self.op(OR & !WIDE, r, ZERO, r),
            _ => {}
        }
    }

    /// Drop the bits above a result's width, unless an operation on 32 bits
    /// can do that. Return the operation to use.
    fn narrowed(&mut self, op: u32, ty: Repr, r: u8) -> u32 {
        if ty == Repr::U32 {
            return op & !WIDE;
        }
        self.truncate(ty, r);
        op
    }

    pub(super) fn binary_word(&mut self, op: Bin, a: Loc, b: Loc, to: Loc, ty: Repr) {
        let out = Self::source(to, X0);
        self.copy(to, Loc::Reg(out));
        let mut code = operation(op);
        if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
            code = self.narrowed(code, ty, out);
        }
        self.word(code, a, b, out);
    }

    /// Compute in a register. A constant goes on the right if it can.
    pub(super) fn word(&mut self, op: u32, mut a: Loc, mut b: Loc, r: u8) {
        if op | WIDE != SUB && op != SUBS && matches!(a, Loc::Num(_) | Loc::Wide(_)) {
            (a, b) = (b, a);
        }
        let left = Self::source(a, X0);
        if op | WIDE == MUL {
            self.op(op, r, left, Self::source(b, X17));
            self.bring(b, X17);
        } else {
            self.apply(op, r, left, b);
        }
        self.bring(a, X0);
    }

    // The machine uses the low six bits of an amount. From 64 on, the result
    // is zero.
    pub(super) fn shift(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let out = self.output(v);
        self.give(v, out);
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        if op == Bin::Shl {
            self.truncate(self.homes.ty(v), out);
        }
        if let Loc::Num(n) = b {
            if let Ok(n @ 0..64) = u32::try_from(n) {
                self.shift_by(op, out, Self::source(a, X0), n);
                self.bring(a, X0);
            } else {
                self.number(out, 0);
            }
            return;
        }
        let amount = Self::source(b, X17);
        self.select(NO_BORROW, out, ZERO, X16);
        self.apply(SUBS, ZERO, amount, Loc::Num(64));
        let code = if op == Bin::Shl { SHL } else { SHR };
        self.op(code, X16, Self::source(a, X0), amount);
        self.bring(b, X17);
        self.bring(a, X0);
    }

    pub(super) fn shift_by(&mut self, op: Bin, to: u8, from: u8, n: u32) {
        if op == Bin::Shl {
            self.shift_left(to, from, n);
        } else {
            self.shift_right(to, from, n);
        }
    }

    /// The machine divides by zero as Faun does: the quotient is zero and the
    /// remainder is the dividend.
    #[expect(clippy::many_single_char_names, reason = "these are operands")]
    pub(super) fn divide(
        &mut self,
        op: Bin,
        [a, b]: [Val; 2],
        v: Val,
        routine: Option<Own>,
        _: bool,
    ) {
        let quotient = op == Bin::Div;
        let Some(routine) = routine else {
            return;
        };
        let signed = self.homes.ty(v) == Repr::INT;
        let (x, y) = (self.homes.loc(a), self.homes.loc(b));
        // The quotient of the smallest number by -1 isn't small.
        if signed && quotient && !matches!(y, Loc::Num(1..)) {
            return self.call_exact(v, routine, a, b);
        }
        let reg = self.apart(v, x, y);
        self.give(v, reg);
        let end = self.position();
        let left = Self::source(x, X0);
        if let Loc::Num(n) = y
            && let Ok(power) = u32::try_from(n)
            && power.is_power_of_two()
        {
            // Rounding down makes division by a power of two a shift.
            match (quotient, signed, power.trailing_zeros()) {
                (false, _, 0) => self.number(reg, 0),
                (false, ..) => self.apply(AND, reg, left, Loc::Num(n - 1)),
                (true, true, bits) => self.shift_right_signed(reg, left, bits),
                (true, false, bits) => self.shift_right(reg, left, bits),
            }
        } else {
            let by = Self::source(y, X17);
            if signed {
                self.divide_signed(quotient, reg, left, by);
            } else {
                self.divide_unsigned(quotient, reg, left, by);
            }
            self.bring(y, X17);
        }
        let [left, right] = [a, b].map(|v| self.check_large(v));
        self.bring(x, X0);
        self.leave_fast(routine, [x, y], Loc::Reg(reg), end, [left, right]);
    }

    pub(super) fn divide_unsigned(&mut self, quotient: bool, reg: u8, left: u8, by: u8) {
        if quotient {
            self.op(DIV_UNSIGNED, reg, left, by);
        } else {
            self.multiply_subtract(reg, X16, by, left);
            self.op(DIV_UNSIGNED, X16, left, by);
        }
    }

    // The machine rounds towards zero, but the remainder must not be negative.
    fn divide_signed(&mut self, quotient: bool, reg: u8, left: u8, by: u8) {
        if quotient {
            // The divisor is positive. Subtract 1 if the remainder is negative.
            self.op(shifted_right_signed(ADD, 63), reg, X16, reg);
        } else {
            // Add the size of the divisor if the remainder is negative.
            self.op(ADD, reg, reg, X16);
            self.select(LESS, X16, X16, ZERO);
            self.apply(SUBS, ZERO, reg, Loc::Num(0));
            self.negate_if(LESS, X16, by);
            self.apply(SUBS, ZERO, by, Loc::Num(0));
        }
        self.multiply_subtract(reg, X16, by, left);
        self.op(DIV, X16, left, by);
    }

    /// The register for a result, or x0 if that still has an operand which the
    /// slow path needs.
    pub(super) fn apart(&self, v: Val, a: Loc, b: Loc) -> u8 {
        let out = self.output(v);
        if [a, b].contains(&Loc::Reg(out)) {
            X0
        } else {
            out
        }
    }

    #[expect(clippy::many_single_char_names, reason = "these are operands")]
    pub(super) fn float(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let out = self.double_output(v);
        self.copy(self.homes.loc(v), Loc::Double(out));
        let code = match op {
            Bin::To => {
                let end = self.position();
                let from = self.homes.loc(a);
                self.unary(TO_DOUBLE, out, Self::source(from, X0));
                if !self.homes.small(a) {
                    let test = self.check(a);
                    self.leave_fast(Own::Double, [from; 2], Loc::Double(out), end, [test]);
                }
                return self.bring(from, X0);
            }
            Bin::Add => ADD_DOUBLE,
            Bin::Mul => MUL_DOUBLE,
            Bin::Sub => SUB_DOUBLE,
            Bin::Div => DIV_DOUBLE,
            // These order the zeros by their sign. Only the larger keeps NaN.
            Bin::Min => MIN_NUMBER,
            Bin::Max => MAX_DOUBLE,
            _ => {
                self.unary(SQRT, out, self.double_source(a, 0));
                return self.bring_double(a, 0);
            }
        };
        let (x, y) = (self.double_source(a, 0), self.double_source(b, 1));
        self.op(code, out, x, y);
        self.bring_double(b, 1);
        self.bring_double(a, 0);
    }
}

pub(super) const fn operation(op: Bin) -> u32 {
    match op {
        Bin::Add => ADD,
        Bin::Sub => SUB,
        Bin::And => AND,
        Bin::Or => OR,
        Bin::Xor => XOR,
        _ => MUL,
    }
}

/// The compiler makes no vectors for this target.
#[expect(
    clippy::missing_const_for_fn,
    clippy::needless_pass_by_ref_mut,
    clippy::unused_self,
    reason = "another target needs them"
)]
impl Code {
    pub(super) fn end_vectors(&mut self) {}
    pub(super) fn load_vector(&mut self, _: Val, _: crate::emit::Memory) {
        unreachable!()
    }
    pub(super) fn store_vector(&mut self, _: Val, _: crate::emit::Memory) {
        unreachable!()
    }
    pub(super) fn wide(&mut self, _: Bin, _: Val, _: Val, _: Val) {
        unreachable!()
    }
}
