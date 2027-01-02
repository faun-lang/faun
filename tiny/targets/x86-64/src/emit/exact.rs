//! Integers of any size. A number in `-2^61..2^61` is a machine word. Any
//! other points to its digits, with the sign in the two highest bits:
//! `2^62 + address` above zero and `2^60 - 2^63 + address` below.
//!
//! An operation first computes as if its operands were small. The tags are
//! placed so that the sum of a pointer and anything else is out of range
//! too. One test of the result then covers an addition and its operands.
//! After a failed test, code outside the function calls a routine in big.ops
//! with the original operands.
use super::x86::{LEA, QUAD, R14, RAX, Rm};
use super::{
    BELOW, BELOW_EQUAL, BITS, Bin, Code, Exact, LESS, Val, homes::Loc, select::integer_routine,
};
use faun_tiny::{range::Range, ssa::Repr};

const OVERFLOW: u8 = 0;
const NOT_ZERO: u8 = 5;

impl Code {
    /// Jump away if a number isn't small. Changes r14.
    pub(super) fn check(&mut self, v: Val) -> usize {
        self.check_at(self.rm(self.homes.loc(v)))
    }

    fn check_register(&mut self, r: u8) -> usize {
        self.check_at(Rm::Reg(r))
    }

    fn check_at(&mut self, at: Rm) -> usize {
        let test = self.back(Some(OVERFLOW));
        self.put([4]);
        self.op(0x6b, R14, at); // imul r14,at,4
        test
    }

    /// Give back a large number in a list before another takes its place.
    pub(super) fn drop_slot(&mut self, list: Val, index: Val, field: u8) {
        if self.homes.ty(list).pointers() >> field & 1 != 0 {
            return self.drop_pointer(list, index, field);
        }
        let end = self.out.position();
        let (at, _) = self.item(list, index, field);
        let test = self.check_at(at);
        self.locate(list, index);
        let operands = [self.homes.loc(list), self.homes.loc(index), Loc::None];
        self.leave_with(
            Exact::DropSlot,
            operands,
            Loc::None,
            end,
            &[test],
            field.into(),
        );
    }

    /// Jump away unless nothing else refers to a list.
    pub(super) fn check_private(&mut self, list: u8) -> usize {
        let test = self.back(Some(NOT_ZERO));
        self.immediate(1);
        self.encode(0x40, 0x83, 7, Rm::Mem(list, -8)); // cmp
        test
    }

    /// Jump away unless an index is below the length of a list.
    pub(super) fn check_bound(&mut self, list: u8, index: Loc) -> usize {
        let length = Rm::Mem(list, 0);
        if let Loc::Num(n) = index {
            let test = self.back(Some(BELOW_EQUAL));
            self.group(7, length, n);
            return test;
        }
        let test = self.back(Some(BELOW ^ 1));
        self.op(0x3b, Self::source(index, R14), length);
        self.bring(index, R14);
        test
    }

    /// Jump away unless a list with `count` items has room for `size` more bytes. A
    /// list that doesn't start its allocation has a negative number as its size.
    pub(super) fn check_room(&mut self, list: u8, count: Loc, stride: i32, size: i32) -> usize {
        let test = self.back(Some(LESS));
        if let Loc::Num(n) = count {
            self.group(7, Rm::Mem(list, -16), n * stride + size);
            return test;
        }
        self.op(0x39, R14, Rm::Mem(list, -16)); // cmp
        if stride == 1
            && let Loc::Reg(r) = count
        {
            self.op(LEA, R14, Rm::Mem(r, size));
            return test;
        }
        self.group(0, Rm::Reg(R14), size);
        self.immediate(stride);
        self.op(0x6b, R14, self.rm(count)); // imul
        test
    }

    /// Count one more item.
    pub(super) fn add_one(&mut self, list: u8) {
        self.group(0, Rm::Mem(list, 0), 1);
    }

    /// Add bits to the kind of a list.
    pub(super) fn add_kind(&mut self, list: u8, kind: i32) {
        self.put(kind.to_le_bytes());
        self.encode(0x40, 0x81, 1, Rm::Mem(list, -4));
    }

    pub(super) fn set_kind(&mut self, list: u8, kind: i32) {
        self.put(kind.to_le_bytes());
        self.encode(0x40, 0xc7, 0, Rm::Mem(list, -4));
    }

    pub(super) fn compare_exact(&mut self, a: Val, b: Val) {
        let operands = [a, b].map(|v| self.homes.loc(v));
        let end = self.out.position();
        self.compare_words(operands[0], operands[1]);
        // A pointer is above or below every small number, as its sign says.
        let test = self.check(a);
        self.leave_fast(Exact::Compare, operands, Loc::None, end, [test]);
    }

    /// An integer as another type of integer.
    pub(super) fn convert(&mut self, a: Val, v: Val) {
        let (from, to) = (self.homes.ty(a), self.homes.ty(v));
        let small = self.homes.small(a);
        let from_value = a;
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
            (Exact::Word, self.check(from_value))
        } else if from.wraps() && !fits {
            (Exact::Nat, self.high_bits(a, BITS))
        } else {
            return;
        };
        self.leave_fast(routine, [a, Loc::None], Loc::Reg(out), end, [test]);
    }

    // Jump away if a natural has any bits from `bit` on. Changes r14.
    fn high_bits(&mut self, loc: Loc, bit: u32) -> usize {
        let test = self.back(Some(NOT_ZERO));
        self.shift_by(5, R14, bit);
        self.copy(Loc::Reg(R14), loc);
        test
    }

    /// CVTTSD2SI gives the least signed word for NaN, infinity and overflow.
    /// That word fails the same test as any other large number.
    pub(super) fn integer_part(&mut self, v: Val, x: Val, fallback: Val, natural: i32) {
        let input = self.homes.read(x, 0);
        let default = self.homes.read(fallback, 0);
        self.give(v, RAX);
        let end = self.position();
        let to = Loc::Reg(RAX);
        let test = if natural == 0 {
            self.check_register(RAX)
        } else {
            self.high_bits(to, BITS)
        };
        let from = Self::double_source(input);
        self.op(0x0f2c, RAX, self.rm(from));
        self.put([0xf2]);
        self.copy(from, input);
        let args = [input, default, Loc::None];
        self.leave_with(super::Host::IntegerPart, args, to, end, &[test], natural);
    }

    pub(super) fn exact(&mut self, op: Bin, left: Val, right: Val, result: Val) {
        let routine = integer_routine(op, self.homes.ty(result));
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        let amount = match (op, b) {
            (Bin::Shl | Bin::Shr, Loc::Num(n)) if n.cast_unsigned() < BITS => n.cast_unsigned(),
            (Bin::Shl | Bin::Shr, _) => {
                return self.call_exact(result, routine, left, right);
            }
            _ => 0,
        };
        // The slow path needs both operands, so leave them alone until the end.
        let extreme = matches!(op, Bin::Min | Bin::Max) && self.takes == 0;
        let reg = if extreme && self.homes.ty(result) == Repr::NAT && self.homes.small(result) {
            self.output(result)
        } else {
            self.apart(result, a, b)
        };
        self.give(result, reg);
        let end = self.out.position();
        let tests = match op {
            Bin::Shl | Bin::Shr => [self.small_shift(op, left, amount, reg), 0],
            Bin::And | Bin::Or | Bin::Xor => {
                self.word(QUAD, op, a, b, reg);
                [self.check_inputs(left, right), 0]
            }
            Bin::Min | Bin::Max => {
                let plain = self.takes == 0;
                let tests = match self.homes.ty(result) {
                    // A large natural is a greater word than any small one. If the
                    // runtime has to give one back, look for it in both.
                    Repr::NAT if plain && self.homes.small(result) => [0; 2],
                    Repr::NAT if plain => [self.check_register(reg), 0],
                    Repr::NAT => [self.check_inputs(left, right), 0],
                    _ => [left, right].map(|v| self.check_large(v)),
                };
                self.extreme(op, left, right, reg);
                tests
            }
            _ => self.small_arithmetic(op, left, right, result, reg),
        };
        let [first, second] = tests;
        let [third, last] = self.check_taken(op, left, right, result);
        let tests = [first, second, third, last];
        self.leave_fast(routine, [a, b], Loc::Reg(reg), end, tests);
    }

    /// The register for a result that can't replace an operand yet.
    pub(super) fn apart(&self, result: Val, a: Loc, b: Loc) -> u8 {
        let out = self.output(result);
        if [a, b].contains(&Loc::Reg(out)) {
            RAX
        } else {
            out
        }
    }

    /// Copy the smaller or larger operand to `r`, which can have one of them,
    /// without a jump.
    pub(super) fn extreme(&mut self, op: Bin, a: Val, b: Val, r: u8) {
        let less = if op == Bin::Min { Bin::Lt } else { Bin::Gt };
        let cc = self.better(less, a, b);
        // Start with a constant, which a conditional move can't copy.
        let [mut from, mut other] = [a, b].map(|v| self.homes.loc(v));
        let constant = matches!(from, Loc::Num(_) | Loc::Wide(_));
        if other == Loc::Reg(r) || !constant && from != Loc::Reg(r) {
            (from, other) = (other, from);
        }
        let to = match other {
            Loc::Num(_) | Loc::Wide(_) => Loc::Reg(R14),
            _ => other,
        };
        self.op(0x0f40 | u16::from(cc), r, self.rm(to));
        self.compare_words(to, Loc::Reg(r));
        self.copy(Loc::Reg(r), from);
        self.queue(to, other);
        self.shuffle();
    }

    // A bitwise operation can hide a pointer tag. Test the inputs first.
    fn check_inputs(&mut self, left: Val, right: Val) -> usize {
        let (a, b) = (self.homes.loc(left), self.homes.loc(right));
        match (self.homes.small(left), self.homes.small(right)) {
            (true, _) => self.check(right),
            (_, true) => self.check(left),
            (false, false) => self.check_either(a, b),
        }
    }

    fn check_either(&mut self, a: Loc, b: Loc) -> usize {
        let test = self.check_register(R14);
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
            Bin::Shr if !self.homes.small(input) => self.check(input),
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
            // The same factor times four tests the product and the operand at once.
            Bin::Mul
                if let (Loc::Reg(_) | Loc::Slot(_), Loc::Num(n @ 2..0x2000_0000)) = (a, b)
                    && self.homes.ty(result).exact() =>
            {
                tests[0] = self.back(Some(OVERFLOW));
                self.put((4 * n).to_le_bytes());
                self.op(0x69, R14, self.rm(a)); // imul r14,a,4*n
            }
            Bin::Mul => {
                if self.homes.ty(result).exact() {
                    tests[0] = self.check_register(reg);
                }
                tests[1] = self.back(Some(OVERFLOW));
            }
            Bin::Sub if self.homes.ty(result) == Repr::NAT => {
                // A small number less a pointer borrows and gives zero.
                tests[0] = match (self.homes.small(left), self.homes.small(right)) {
                    (true, _) => 0,
                    (false, true) => self.check_register(reg),
                    (false, false) => self.check_either(Loc::Reg(reg), b),
                };
                self.op(0x33, reg, Rm::Reg(reg));
                self.put([0x73, 3]); // Skip the xor when subtraction did not borrow.
            }
            _ => {
                tests[0] = self.check_register(reg);
                // Two pointers can be close to each other.
                if op == Bin::Sub && !self.homes.small(left) && !self.homes.small(right) {
                    tests[1] = self.check(right);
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
