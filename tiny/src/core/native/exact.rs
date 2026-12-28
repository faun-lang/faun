//! Integers of any size. A number in `-2^61..2^61` is a machine word. Any
//! other points to its digits, with the sign in the two highest bits:
//! `2^62 + address` above zero and `2^60 - 2^63 + address` below.
//!
//! An operation first computes as if its operands were small. The tags are
//! placed so that the sum of a pointer and anything else is out of range
//! too. One test of the result then covers an addition and its operands.
//! After a failed test, code outside the function calls a routine in big.s
//! with the original operands.
use super::x86::{LEA, LOAD, R14, RAX, Rm};
use super::{Bin, Code, Host, Val, homes::Loc, host};
use crate::{
    check::NAT,
    ssa::{Exact, narrow, wide},
};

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

    pub(super) fn numeral(&mut self, r: u8, digits: &[i64]) {
        self.put([62]);
        self.encode(0x48, 0x0fba, 5, Rm::Reg(r)); // bts r,62
        self.op(LEA, r, Rm::Image);
        self.data.extend(digits.len().to_le_bytes());
        for digit in digits {
            self.data.extend(digit.to_le_bytes());
        }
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

    pub(super) fn exact(&mut self, op: Bin, x: Val, y: Val, v: Val) {
        let natural = self.homes.ty(v).ty() == NAT;
        let (small_a, small_b) = (self.homes.small(x), self.homes.small(y));
        let (bits_a, bits_b) = (self.homes.bits(x), self.homes.bits(y));
        let (a, b) = (self.homes.loc(x), self.homes.loc(y));
        let routine = match op {
            Bin::Add => Exact::Add,
            Bin::Sub if natural => Exact::NatSub,
            Bin::Sub => Exact::Sub,
            Bin::Mul => Exact::Mul,
            Bin::And => Exact::And,
            Bin::Or => Exact::Or,
            Bin::Xor => Exact::Xor,
            Bin::Shl => Exact::Shl,
            _ => Exact::Shr,
        };
        // The slow path needs both operands, so leave them alone until the end.
        let out = self.output(v);
        let r = if [a, b].contains(&Loc::Reg(out)) {
            RAX
        } else {
            out
        };
        let amount = match (op, b) {
            (Bin::Shl | Bin::Shr, Loc::Num(n)) => u32::try_from(n).ok().filter(|&n| n < BITS),
            (Bin::Shl | Bin::Shr, _) => None,
            _ => Some(0),
        };
        let Some(amount) = amount else {
            self.give(v, RAX);
            self.routine(routine);
            self.copy(Loc::Reg(R14), b);
            return self.copy(Loc::Reg(RAX), a);
        };
        self.give(v, r);
        let end = self.out.position();
        let mut tests = [0; 2];
        match op {
            Bin::Add => {
                if bits_a.max(bits_b) >= BITS {
                    tests[0] = self.check(Loc::Reg(r));
                }
                self.word(op, a, b, r);
            }
            Bin::Mul => {
                if bits_a + bits_b > BITS {
                    if self.homes.ty(v).exact() {
                        tests[0] = self.check(Loc::Reg(r));
                    }
                    tests[1] = self.back(Some(OVERFLOW));
                }
                self.word(op, a, b, r);
            }
            Bin::Sub if natural => {
                // A small number less a pointer borrows and gives zero.
                if !small_a {
                    if small_b {
                        tests[0] = self.check(Loc::Reg(r));
                    } else {
                        tests[0] = self.check(Loc::Reg(R14));
                        self.op(0x0b, R14, self.rm(b));
                        self.op(LOAD, R14, Rm::Reg(r));
                    }
                }
                self.op(0x33, r, Rm::Reg(r));
                self.put([0x73, 3]); // Skip the xor when subtraction did not borrow.
                self.word(op, a, b, r);
            }
            Bin::Sub => {
                if bits_a.max(bits_b) >= BITS {
                    tests[0] = self.check(Loc::Reg(r));
                    // Two pointers can be close to each other.
                    if !small_a && !small_b {
                        tests[1] = self.check(b);
                    }
                }
                self.word(op, a, b, r);
            }
            Bin::Shl => {
                self.shift_by(4, r, amount);
                self.copy(Loc::Reg(r), a);
                if bits_a + amount > BITS {
                    tests[0] = self.high_bits(a, BITS - amount);
                }
            }
            Bin::Shr => {
                self.shift_by(5, r, amount);
                self.copy(Loc::Reg(r), a);
                if !small_a {
                    tests[0] = self.check(a);
                }
            }
            _ => {
                self.word(op, a, b, r);
                if !small_a && !small_b {
                    tests[0] = self.check(Loc::Reg(R14));
                    self.op(0x0b, R14, self.rm(b));
                    self.copy(Loc::Reg(R14), a);
                } else if !small_a || !small_b {
                    tests[0] = self.check(if small_a { b } else { a });
                }
            }
        }
        if tests != [0; 2] {
            self.leave_fast(routine, [a, b], Loc::Reg(r), end, tests);
        }
    }
}
