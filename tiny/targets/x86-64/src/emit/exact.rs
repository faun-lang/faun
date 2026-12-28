//! Integers of any size. A number in `-2^61..2^61` is a machine word. Any
//! other points to its digits, with the sign in the two highest bits:
//! `2^62 + address` above zero and `2^60 - 2^63 + address` below.
//!
//! An operation first computes as if its operands were small. The tags are
//! placed so that the sum of a pointer and anything else is out of range
//! too. One test of the result then covers an addition and its operands.
//! After a failed test, code outside the function calls a routine in big.s
//! with the original operands.
use super::x86::{R14, RAX, Rm};
use super::{Bin, Code, Host, Val, homes::Loc, host};
use super::{narrow, wide};
use faun_tiny::ssa::Repr;

/// Operations on numbers of any size, in the order of the table in big.s.
/// That follows the one in host.s. They change only rax and r14.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Exact {
    Add,
    Sub,
    NatSub,
    Mul,
    /// The quotient, and the remainder in r14.
    Div,
    NatDiv,
    Rem,
    NatRem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Compare,
    /// The low 64 bits.
    Word,
    /// A machine word as a natural.
    Nat,
    Double,
}

/// The highest bit of a number in range, plus one.
const BITS: u32 = 61;
const OVERFLOW: u8 = 0;
const NOT_ZERO: u8 = 5;

/// The call for operands that aren't small, written after the function.
pub(super) struct Slow {
    routine: Exact,
    operands: [Loc; 2],
    to: Loc,
    /// Where to continue, as a position in the output.
    end: u32,
    /// The jumps to patch. A zero is unused.
    tests: [u32; 2],
}

impl Code {
    /// Jump away if a value isn't small. Changes r14.
    pub(super) fn check(&mut self, loc: Loc) -> usize {
        let test = self.back(Some(OVERFLOW));
        self.put([4]);
        self.op(0x6b, R14, self.rm(loc)); // imul r14,loc,4
        test
    }

    pub(super) fn leave_fast(
        &mut self,
        routine: Exact,
        operands: [Loc; 2],
        to: Loc,
        end: usize,
        tests: [usize; 2],
    ) {
        self.slow.push(Slow {
            routine,
            operands,
            to,
            end: narrow(end),
            tests: tests.map(narrow),
        });
    }

    pub(super) fn slow_paths(&mut self) {
        let mut slow = std::mem::take(&mut self.slow);
        for path in &slow {
            self.jump(None, wide(path.end));
            self.copy(path.to, Loc::Reg(RAX));
            self.routine(path.routine);
            let [a, b] = path.operands;
            self.copy(Loc::Reg(R14), b);
            self.copy(Loc::Reg(RAX), a);
            let start = self.out.position();
            for test in path.tests {
                if test != 0 {
                    self.out.patch(wide(test), start);
                }
            }
        }
        slow.clear();
        self.slow = slow;
    }

    pub(super) fn routine(&mut self, routine: Exact) {
        // Their table follows the one in host.s.
        #[expect(clippy::as_conversions, reason = "The table is in the enum's order.")]
        let index = routine as usize;
        self.external(0xe8, host(Host::SortNumbers) + 1 + index);
    }

    pub(super) fn compare_exact(&mut self, a: Loc, b: Loc) {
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
        let a = self.homes.loc(a);
        let out = self.output(v);
        self.give(v, out);
        self.truncate(to, out);
        let end = self.out.position();
        self.copy(Loc::Reg(out), a);
        let (routine, test) = if !small {
            (Exact::Word, self.check(a))
        } else if to.exact() && from.wraps() {
            (Exact::Nat, self.high_bits(a, BITS))
        } else {
            return;
        };
        self.leave_fast(routine, [a, a], Loc::Reg(out), end, [test, 0]);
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
                self.give(result, RAX);
                self.routine(routine);
                self.copy(Loc::Reg(R14), b);
                return self.copy(Loc::Reg(RAX), a);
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
                self.word(op, a, b, reg);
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
            (true, true) => 0,
            (false, true) => self.check(a),
            (true, false) => self.check(b),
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
        let (bits_a, bits_b) = (self.homes.bits(left), self.homes.bits(right));
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        let mut tests = [0; 2];
        match op {
            Bin::Mul if bits_a + bits_b > BITS => {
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
            Bin::Add | Bin::Sub if bits_a.max(bits_b) >= BITS => {
                tests[0] = self.check(Loc::Reg(reg));
                // Two pointers can be close to each other.
                if op == Bin::Sub && !self.homes.small(left) && !self.homes.small(right) {
                    tests[1] = self.check(b);
                }
            }
            _ => {}
        }
        self.word(op, a, b, reg);
        tests
    }
}

fn integer_routine(op: Bin, ty: Repr) -> Exact {
    match op {
        Bin::Add => Exact::Add,
        Bin::Sub if ty == Repr::NAT => Exact::NatSub,
        Bin::Sub => Exact::Sub,
        Bin::Mul => Exact::Mul,
        Bin::And => Exact::And,
        Bin::Or => Exact::Or,
        Bin::Xor => Exact::Xor,
        Bin::Shl => Exact::Shl,
        Bin::Shr => Exact::Shr,
        _ => unreachable!("expected integer arithmetic"),
    }
}
