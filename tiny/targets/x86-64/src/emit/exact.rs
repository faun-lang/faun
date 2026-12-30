//! Integers of any size. A number in `-2^61..2^61` is a machine word. Any
//! other points to its digits, with the sign in the two highest bits:
//! `2^62 + address` above zero and `2^60 - 2^63 + address` below.
//!
//! An operation first computes as if its operands were small. The tags are
//! placed so that the sum of a pointer and anything else is out of range
//! too. One test of the result then covers an addition and its operands.
//! After a failed test, code outside the function calls a routine in big.ops
//! with the original operands.
use super::x86::{QUAD, R14, RAX, Rm};
use super::{BITS, Bin, Code, Exact, Val, homes::Loc, select::integer_routine};
use faun_tiny::{range::Range, ssa::Repr};

const OVERFLOW: u8 = 0;
const NOT_ZERO: u8 = 5;

impl Code {
    /// Jump away if a value isn't small. Changes r14.
    pub(super) fn check(&mut self, loc: Loc) -> usize {
        let test = self.back(Some(OVERFLOW));
        self.put([4]);
        self.op(0x6b, R14, self.rm(loc)); // imul r14,loc,4
        test
    }

    pub(super) fn compare_exact(&mut self, a: Val, b: Val) {
        let (a, b) = (self.homes.loc(a), self.homes.loc(b));
        let end = self.out.position();
        self.compare_words(a, b);
        // A pointer is above or below every small number, as its sign says.
        let test = self.check(a);
        self.leave_fast(Exact::Compare, [a, b], Loc::None, end, [test, 0]);
    }

    /// An integer as another type of integer.
    pub(super) fn convert(&mut self, a: Val, v: Val) {
        let (from, to) = (self.homes.ty(a), self.homes.ty(v));
        let small = self.homes.small(a);
        let fits = self.homes.within(
            a,
            if to.exact() {
                (1 << BITS) - 1
            } else {
                Range::of(to).max
            },
        );
        let a = self.homes.loc(a);
        let out = self.output(v);
        self.give(v, out);
        if small && !to.exact() {
            return if fits {
                self.copy(Loc::Reg(out), a);
            } else {
                self.copy_low(to, out, a);
            };
        }
        self.truncate(to, out);
        let end = self.out.position();
        self.copy(Loc::Reg(out), a);
        let (routine, test) = if !small {
            (Exact::Word, self.check(a))
        } else if from.wraps() && !fits {
            (Exact::Nat, self.high_bits(a, BITS))
        } else {
            return;
        };
        self.leave_fast(routine, [a, Loc::None], Loc::Reg(out), end, [test, 0]);
    }

    // Jump away if a natural has any bits from `bit` on. Changes r14.
    fn high_bits(&mut self, loc: Loc, bit: u32) -> usize {
        let test = self.back(Some(NOT_ZERO));
        self.shift_by(5, R14, bit);
        self.copy(Loc::Reg(R14), loc);
        test
    }

    pub(super) fn exact(&mut self, op: Bin, left: Val, right: Val, result: Val) {
        let routine = integer_routine(op, self.homes.ty(result));
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        let amount = match (op, b) {
            (Bin::Shl | Bin::Shr, Loc::Num(n)) if n.cast_unsigned() < BITS => n.cast_unsigned(),
            (Bin::Shl | Bin::Shr, _) => {
                return self.call_with(result, routine.into(), &[left, right], [None; 2]);
            }
            _ => 0,
        };
        // The slow path needs both operands, so leave them alone until the end.
        let out = self.output(result);
        let reg = if [a, b].contains(&Loc::Reg(out)) {
            RAX
        } else {
            out
        };
        self.give(result, reg);
        let end = self.out.position();
        let tests = match op {
            Bin::Shl | Bin::Shr => [self.small_shift(op, left, amount, reg), 0],
            Bin::And | Bin::Or | Bin::Xor => {
                self.word(QUAD, op, a, b, reg);
                [self.check_inputs(left, right), 0]
            }
            _ => self.small_arithmetic(op, left, right, result, reg),
        };
        if tests != [0; 2] {
            self.leave_fast(routine, [a, b], Loc::Reg(reg), end, tests);
        }
    }

    // A bitwise operation can hide a pointer tag. Test the inputs first.
    fn check_inputs(&mut self, left: Val, right: Val) -> usize {
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        match (self.homes.small(left), self.homes.small(right)) {
            (true, _) => self.check(b),
            (_, true) => self.check(a),
            (false, false) => self.check_either(a, b),
        }
    }

    fn check_either(&mut self, a: Loc, b: Loc) -> usize {
        let test = self.check(Loc::Reg(R14));
        self.op(0x0b, R14, self.rm(b));
        self.copy(Loc::Reg(R14), a);
        test
    }

    fn small_shift(&mut self, op: Bin, input: Val, amount: u32, reg: u8) -> usize {
        let source = self.homes.loc(input);
        self.shift_by(if op == Bin::Shl { 4 } else { 5 }, reg, amount);
        self.copy(Loc::Reg(reg), source);
        match op {
            Bin::Shl if self.homes.bits(input) + amount > BITS => {
                self.high_bits(source, BITS - amount)
            }
            Bin::Shr if !self.homes.small(input) => self.check(source),
            _ => 0,
        }
    }

    fn small_arithmetic(
        &mut self,
        op: Bin,
        left: Val,
        right: Val,
        result: Val,
        reg: u8,
    ) -> [usize; 2] {
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        let mut tests = [0; 2];
        match op {
            Bin::Mul => {
                if self.homes.ty(result).exact() {
                    tests[0] = self.check(Loc::Reg(reg));
                }
                tests[1] = self.back(Some(OVERFLOW));
            }
            Bin::Sub if self.homes.ty(result) == Repr::NAT => {
                // A small number less a pointer borrows and gives zero.
                tests[0] = match (self.homes.small(left), self.homes.small(right)) {
                    (true, _) => 0,
                    (false, true) => self.check(Loc::Reg(reg)),
                    (false, false) => self.check_either(Loc::Reg(reg), b),
                };
                self.op(0x33, reg, Rm::Reg(reg));
                self.put([0x73, 3]); // Skip the xor when subtraction did not borrow.
            }
            _ => {
                tests[0] = self.check(Loc::Reg(reg));
                // Two pointers can be close to each other.
                if op == Bin::Sub && !self.homes.small(left) && !self.homes.small(right) {
                    tests[1] = self.check(b);
                }
            }
        }
        let (op, b) = if self.homes.ty(result) == Repr::NAT {
            (op, b)
        } else {
            Self::add_instead(op, b)
        };
        self.word(QUAD, op, a, b, reg);
        tests
    }
}
