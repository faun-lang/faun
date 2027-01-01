//! Integers of any size. A number in `-2^61..2^61` is a machine word. Any
//! other points to its digits, with the sign in the two highest bits:
//! `2^62 + address` above zero and `2^60 - 2^63 + address` below.
//!
//! An operation first computes as if its operands were small. The tags are
//! placed so that the sum of a pointer and anything else is out of range
//! too. One test of the result then covers an addition and its operands.
//! After a failed test, code outside the function calls a routine in big.ops
//! with the original operands.
use crate::arith::operation;
use crate::emit::{Code, integer_routine};
use crate::encode::{
    ADD, ADDS, LESS, LOAD, LOAD_HALF, MUL, MUL_HIGH, MUL_HIGH_UNSIGNED, NO_BORROW, NOT_EQUAL, OR,
    OVERFLOW, STORE, STORE_HALF, SUBS, X0, X16, X17, XOR, ZERO, shifted_left, shifted_right,
    shifted_right_signed,
};
use crate::homes::{BITS, Loc};
use crate::runtime::Own;
use faun_tiny::ssa::{Bin, Repr, Val};

/// The bits that a small natural leaves clear.
const ABOVE: u64 = !0 << BITS;

impl Code {
    /// Jump away if an integer isn't small. This can change x17.
    pub(super) fn check(&mut self, v: Val) -> usize {
        let loc = self.homes.loc(v);
        let r = Self::source(loc, X17);
        let test = if self.homes.ty(v) == Repr::NAT {
            self.check_natural(r)
        } else {
            self.check_integer(r)
        };
        self.bring(loc, X17);
        test
    }

    fn check_integer(&mut self, r: u8) -> usize {
        // A pointer is the only one whose two highest bits differ.
        let test = self.back(Some(OVERFLOW));
        self.op(ADDS, ZERO, r, r);
        test
    }

    fn check_natural(&mut self, r: u8) -> usize {
        let test = self.back(Some(NOT_EQUAL));
        self.test_bits(r, ABOVE);
        test
    }

    /// Jump away if a result is out of range. This can change x17.
    fn check_result(&mut self, ty: Repr, r: u8) -> usize {
        if ty == Repr::NAT {
            return self.check_natural(r);
        }
        // The three highest bits are the same in a small number.
        let test = self.back(Some(NOT_EQUAL));
        self.test_bits(X17, 3 << 62);
        self.op(shifted_left(XOR, 1), X17, r, r);
        test
    }

    /// Give back a large number in a list, before another one takes its place.
    pub(super) fn drop_slot(&mut self, list: Val, index: Val, field: u8) {
        if self.homes.ty(list).pointers() >> field & 1 != 0 {
            return self.drop_pointer(list, index, field);
        }
        let end = self.position();
        let test = self.check_integer(X17);
        let ((base, offset), _) = self.item(list, index, field);
        self.memory(LOAD, X17, base, offset);
        self.locate(list, index);
        let operands = [self.homes.loc(list), self.homes.loc(index), Loc::None];
        self.leave_with(
            Own::DropSlot,
            operands,
            Loc::None,
            end,
            &[test],
            field.into(),
        );
    }

    /// Jump away unless nothing else refers to a list.
    pub(super) fn check_private(&mut self, list: u8) -> usize {
        let test = self.back(Some(NOT_EQUAL));
        self.compare_words(Loc::Reg(X17), Loc::Num(1));
        self.memory(LOAD_HALF, X17, list, -8);
        test
    }

    /// Jump away unless an index is below the length of a list.
    pub(super) fn check_bound(&mut self, list: u8, index: Loc) -> usize {
        let test = self.back(Some(NO_BORROW));
        self.op(SUBS, ZERO, Self::source(index, X17), X16);
        self.memory(LOAD, X16, list, 0);
        self.bring(index, X17);
        test
    }

    /// Jump away unless a list with `count` items has room for `size` more bytes. A
    /// list that doesn't start its allocation has a negative number as its size.
    pub(super) fn check_room(&mut self, list: u8, count: Loc, stride: i32, size: i32) -> usize {
        let test = self.back(Some(LESS));
        self.op(SUBS, ZERO, X16, X17);
        self.memory(LOAD, X16, list, -16);
        self.apply(ADD, X17, X17, Loc::Num(size));
        self.op(MUL, X17, X17, X16);
        self.number(X16, stride.into());
        self.copy(Loc::Reg(X17), count);
        test
    }

    /// Count one more item.
    pub(super) fn add_one(&mut self, list: u8) {
        self.memory(STORE, X17, list, 0);
        self.apply(ADD, X17, X17, Loc::Num(1));
        self.memory(LOAD, X17, list, 0);
    }

    /// Add bits to the kind of a list.
    pub(super) fn add_kind(&mut self, list: u8, kind: i32) {
        self.memory(STORE_HALF, X17, list, -4);
        self.op(OR, X17, X17, X16);
        self.memory(LOAD_HALF, X17, list, -4);
        self.number(X16, kind.into());
    }

    pub(super) fn set_kind(&mut self, list: u8, kind: i32) {
        self.memory(STORE_HALF, X17, list, -4);
        self.number(X17, kind.into());
    }

    pub(super) fn compare_exact(&mut self, a: Val, b: Val) {
        let end = self.position();
        let operands = [a, b].map(|v| self.homes.loc(v));
        self.compare_words(operands[0], operands[1]);
        // A pointer is above or below every small number, as its sign says.
        let test = self.check(a);
        self.leave_fast(Own::Compare, operands, Loc::None, end, [test]);
    }

    /// An integer as another type of integer.
    pub(super) fn convert(&mut self, a: Val, v: Val) {
        let (from, to) = (self.homes.ty(a), self.homes.ty(v));
        let loc = self.homes.loc(a);
        let out = self.output(v);
        self.give(v, out);
        self.truncate(to, out);
        let end = self.position();
        self.copy(Loc::Reg(out), loc);
        let (routine, test) = if !self.homes.small(a) {
            (Own::Word, self.check(a))
        } else if to.exact() && from.wraps() && !self.homes.within(a, (1 << BITS) - 1) {
            (Own::Nat, self.high_bits(loc, BITS))
        } else {
            return;
        };
        self.leave_fast(routine, [loc, Loc::None], Loc::Reg(out), end, [test]);
    }

    /// Jump away if a word has any bits from `bit` on. This can change x17.
    fn high_bits(&mut self, loc: Loc, bit: u32) -> usize {
        let r = Self::source(loc, X17);
        let test = self.back(Some(NOT_EQUAL));
        self.test_bits(r, !0 << bit);
        self.bring(loc, X17);
        test
    }

    pub(super) fn exact(&mut self, op: Bin, left: Val, right: Val, result: Val) {
        let ty = self.homes.ty(result);
        let routine = integer_routine(op, ty);
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        let amount = match (op, b) {
            (Bin::Shl | Bin::Shr, Loc::Num(n)) if n.cast_unsigned() < BITS => n.cast_unsigned(),
            (Bin::Shl | Bin::Shr, _) => {
                return self.call_exact(result, routine, left, right);
            }
            _ => 0,
        };
        // The slow path needs both operands, so leave them alone until the end.
        let reg = self.apart(result, a, b);
        self.give(result, reg);
        let end = self.position();
        let [first, second] = match op {
            Bin::Shl | Bin::Shr => [self.small_shift(op, left, amount, reg), 0],
            Bin::And | Bin::Or | Bin::Xor => {
                self.word(operation(op), a, b, reg);
                // The operation can hide a pointer tag. Test the inputs first.
                [left, right].map(|v| self.check_large(v))
            }
            Bin::Min | Bin::Max => {
                let plain = self.takes == 0;
                let tests = match ty {
                    // A large natural is a greater word than any small one. If the
                    // runtime has to give one back, look for it in both.
                    Repr::NAT if plain && self.homes.small(result) => [0; 2],
                    Repr::NAT if plain => [self.check_natural(reg), 0],
                    _ => [left, right].map(|v| self.check_large(v)),
                };
                self.extreme(op, left, right, reg);
                tests
            }
            Bin::Mul => self.small_product(left, right, ty, reg),
            _ => self.small_sum(op, left, right, ty, reg),
        };
        let [third, last] = self.check_taken(op, left, right, result);
        let tests = [first, second, third, last];
        self.leave_fast(routine, [a, b], Loc::Reg(reg), end, tests);
    }

    /// Copy the smaller or larger operand to `r` without a jump.
    pub(super) fn extreme(&mut self, op: Bin, a: Val, b: Val, r: u8) {
        let less = if op == Bin::Min { Bin::Lt } else { Bin::Gt };
        let cc = self.better(less, a, b);
        let [a, b] = [a, b].map(|v| self.homes.loc(v));
        let from = [Self::source(a, X0), Self::source(b, X17)];
        self.select(cc, r, from[0], from[1]);
        self.compare_words(Loc::Reg(from[0]), Loc::Reg(from[1]));
        self.bring(b, X17);
        self.bring(a, X0);
    }

    fn small_shift(&mut self, op: Bin, input: Val, amount: u32, reg: u8) -> usize {
        let from = self.homes.loc(input);
        self.shift_by(op, reg, Self::source(from, X0), amount);
        self.bring(from, X0);
        match op {
            Bin::Shl if self.homes.bits(input) + amount > BITS => {
                self.high_bits(from, BITS - amount)
            }
            Bin::Shr if !self.homes.small(input) => self.check(input),
            _ => 0,
        }
    }

    fn small_product(&mut self, left: Val, right: Val, ty: Repr, reg: u8) -> [usize; 2] {
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        let (x, y) = (Self::source(a, X0), Self::source(b, X17));
        let test = if ty == Repr::NAT {
            // No bits from 61 on.
            let test = self.back_zero(X16, false);
            self.op(shifted_right(OR, BITS), X16, X16, reg);
            test
        } else {
            let test = self.back(Some(NOT_EQUAL));
            if ty.exact() {
                // The bits from 61 on are the same.
                self.op(shifted_right_signed(SUBS, 63), ZERO, X16, X16);
                self.extract(X16, X16, reg, BITS);
            } else {
                self.op(shifted_right_signed(SUBS, 63), ZERO, X16, reg);
            }
            test
        };
        self.op(MUL, reg, x, y);
        let high = if ty == Repr::NAT {
            MUL_HIGH_UNSIGNED
        } else {
            MUL_HIGH
        };
        self.op(high, X16, x, y);
        self.bring(b, X17);
        self.bring(a, X0);
        [test, 0]
    }

    fn small_sum(&mut self, op: Bin, left: Val, right: Val, ty: Repr, reg: u8) -> [usize; 2] {
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        let small = [left, right].map(|v| self.homes.small(v));
        let mut tests = [0; 2];
        if op == Bin::Sub && ty == Repr::NAT {
            // A small number less a pointer borrows and gives zero.
            tests[0] = match small {
                [true, _] => 0,
                [false, true] => self.check_natural(reg),
                [false, false] => {
                    // Two pointers can be close to each other.
                    let test = self.check_natural(X17);
                    self.op(OR, X17, reg, Self::source(b, X17));
                    self.bring(b, X17);
                    test
                }
            };
            self.select(NO_BORROW, reg, reg, ZERO);
            self.word(SUBS, a, b, reg);
            return tests;
        }
        tests[0] = self.check_result(ty, reg);
        if op == Bin::Sub && small == [false; 2] {
            tests[1] = self.check(right);
        }
        self.word(operation(op), a, b, reg);
        tests
    }
}
