//! Integers of any size. A number in `-2^61..2^61` is a machine word. Any
//! other points to its digits, with the sign in the two highest bits:
//! `2^62 + address` above zero and `2^60 - 2^63 + address` below.
//!
//! An operation first computes as if its operands were small. The tags are
//! placed so that the sum of a pointer and anything else is out of range
//! too. One test of the result then covers an addition and its operands.
//! After a failed test, code outside the function calls a routine in big.c
//! with the original operands.
use crate::arith::operation;
use crate::emit::{C, Code};
use crate::encode::{
    ADDS, HEAP, MUL, MUL_HIGH, MUL_HIGH_UNSIGNED, NO_BORROW, NOT_EQUAL, OR, OVERFLOW, SUBS, X0,
    X16, X17, XOR, ZERO, shifted_left, shifted_right, shifted_right_signed,
};
use crate::homes::Loc;
use crate::runtime::{Callee, Own};
use faun_tiny::ssa::{Bin, Repr, Val, narrow, wide};

/// The highest bit of a number in range, plus one.
const BITS: u32 = 61;
/// The bits that a small natural leaves clear.
const ABOVE: u64 = !0 << BITS;

/// The call for operands that aren't small, written after the function.
pub(super) struct Slow {
    pub(super) callee: Callee,
    pub(super) operands: [Loc; 2],
    /// Where the result goes. Without a place, the call sets the flags.
    pub(super) to: Loc,
    /// Where to continue, as a position in the output.
    pub(super) end: u32,
    /// The jumps to patch. A zero is unused.
    pub(super) tests: [u32; 2],
    pub(super) saved: u64,
}

impl Code {
    /// Jump away if an integer isn't small. This can change x17.
    pub(super) fn check(&mut self, v: Val) -> usize {
        let loc = self.homes.loc(v);
        let r = Self::source(loc, X17);
        let test = if self.homes.ty(v) == Repr::INT {
            // A pointer is the only one whose two highest bits differ.
            let test = self.back(Some(OVERFLOW));
            self.op(ADDS, ZERO, r, r);
            test
        } else {
            self.check_natural(r)
        };
        self.bring(loc, X17);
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

    pub(super) fn leave_fast(
        &mut self,
        routine: Own,
        operands: [Loc; 2],
        to: Loc,
        end: usize,
        tests: [usize; 2],
    ) {
        if tests == [0; 2] {
            return;
        }
        // The result has its register from here on.
        let result = to.register().map_or(0, |r| 1 << r);
        let saved = self.saved(C) & !result;
        self.slow.push(Slow {
            callee: routine.into(),
            operands,
            to,
            end: narrow(end),
            tests: tests.map(narrow),
            saved,
        });
    }

    pub(super) fn slow_paths(&mut self) {
        let mut slow = std::mem::take(&mut self.slow);
        for path in &slow {
            self.jump(None, wide(path.end));
            if path.to == Loc::None {
                self.apply(SUBS, ZERO, X0, Loc::Num(1));
            }
            self.copy(path.to, Loc::Reg(X0));
            self.restore(path.saved);
            self.call(path.callee);
            self.copy(Loc::Reg(X0), Loc::Reg(HEAP));
            for (to, from) in (1..).zip(path.operands) {
                if from != Loc::None {
                    self.queue(Loc::Reg(to), from);
                }
            }
            self.shuffle();
            self.save(path.saved);
            let start = self.position();
            for test in path.tests {
                if test != 0 {
                    self.patch(wide(test), start);
                }
            }
        }
        slow.clear();
        self.slow = slow;
    }

    pub(super) fn compare_exact(&mut self, a: Val, b: Val) {
        let end = self.position();
        let operands = [a, b].map(|v| self.homes.loc(v));
        self.compare_words(operands[0], operands[1]);
        // A pointer is above or below every small number, as its sign says.
        let test = self.check(a);
        self.leave_fast(Own::Compare, operands, Loc::None, end, [test, 0]);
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
        } else if to.exact() && from == Repr::WORD {
            (Own::Nat, self.high_bits(loc, BITS))
        } else {
            return;
        };
        self.leave_fast(routine, [loc, Loc::None], Loc::Reg(out), end, [test, 0]);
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
                return self.call_with(result, routine.into(), &[left, right], C, None);
            }
            _ => 0,
        };
        // The slow path needs both operands, so leave them alone until the end.
        let reg = self.apart(result, a, b);
        self.give(result, reg);
        let end = self.position();
        let tests = match op {
            Bin::Shl | Bin::Shr => [self.small_shift(op, left, amount, reg), 0],
            Bin::And | Bin::Or | Bin::Xor => {
                self.word(operation(op), a, b, reg);
                // The operation can hide a pointer tag. Test the inputs first.
                [left, right].map(|v| {
                    if self.homes.small(v) {
                        0
                    } else {
                        self.check(v)
                    }
                })
            }
            Bin::Mul => self.small_product(left, right, ty, reg),
            _ => self.small_sum(op, left, right, ty, reg),
        };
        self.leave_fast(routine, [a, b], Loc::Reg(reg), end, tests);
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
        if self.homes.bits(left) + self.homes.bits(right) <= BITS {
            self.word(MUL, a, b, reg);
            return [0; 2];
        }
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
        if self.homes.bits(left).max(self.homes.bits(right)) >= BITS {
            tests[0] = self.check_result(ty, reg);
            if op == Bin::Sub && small == [false; 2] {
                tests[1] = self.check(right);
            }
        }
        self.word(operation(op), a, b, reg);
        tests
    }
}

fn integer_routine(op: Bin, ty: Repr) -> Own {
    match op {
        Bin::Add => Own::Add,
        Bin::Sub if ty == Repr::NAT => Own::NatSub,
        Bin::Sub => Own::Sub,
        Bin::Mul => Own::Mul,
        Bin::And => Own::And,
        Bin::Or => Own::Or,
        Bin::Xor => Own::Xor,
        Bin::Shl => Own::Shl,
        Bin::Shr => Own::Shr,
        _ => unreachable!("expected integer arithmetic"),
    }
}
