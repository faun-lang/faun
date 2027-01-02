//! Arithmetic. An integer between -2^61 and 2^61 is a word. Any other is the address of
//! its digits with a tag in the highest bits, so that one test of a sum finds a result
//! that is too large and an operand that is a pointer. A helper then computes it.
use crate::emit::Code;
use crate::encode::{
    ADD, AND, CALL, CONST_DOUBLE, DOUBLE_EQUAL, DOUBLE_GREATER, DOUBLE_LESS, DOUBLE_LESS_EQUAL,
    DOUBLE_NOT_EQUAL, ELSE, EMPTY, END, F64, FROM_BITS, GREATER_EQUAL_UNSIGNED, I32, I64, IF,
    IS_ZERO, IS_ZERO_32, LEADING_ZEROS, LESS, LESS_UNSIGNED, MIN_DOUBLE, MUL, NEGATE_DOUBLE, OR,
    OR_32, SELECT, SHL, SHR, SHR_SIGNED, SQRT, SUB, TO_DOUBLE, WRAP, XOR, operation,
};
use crate::runtime::{Callee, ORDER_F64, Own};
use faun_tiny::range::Range;
use faun_tiny::ssa::{Bin, Repr, Ssa, Val};

/// The highest bit of a number in range, plus one.
const BITS: u32 = 61;

/// What to do with the result of arithmetic.
type Write = fn(&mut Code, Val, Val, Val);

impl Code {
    /// The bounds of an operand of exact arithmetic.
    fn range(&self, v: Val) -> Range {
        match self.values[v.index()].range {
            Range::ANY if self.ty(v) == Repr::WORD => Range::INDEX,
            r => r,
        }
    }

    fn within(&self, v: Val, most: i64) -> bool {
        let r = self.values[v.index()].range;
        r.min >= 0 && r.max <= most
    }

    /// Naturals are never negative as words, and an index can use the top bit.
    fn unsigned(&self, a: Val, b: Val) -> bool {
        let (x, y) = (self.ty(a), self.ty(b));
        (x.wraps() || y.wraps()) && x != Repr::INT && y != Repr::INT
    }

    /// Whether `a - b` could go below zero, where a natural stops.
    fn saturates(&self, f: &Ssa, block: usize, v: Val, [a, b]: [Val; 2]) -> bool {
        let [least, most] = [a, b].map(|v| self.values[v.index()].range);
        self.ty(v) == Repr::NAT && least.min < most.max && !f.covers(block, a, b)
    }

    pub(crate) fn arithmetic(&mut self, f: &Ssa, block: usize, op: Bin, [a, b]: [Val; 2], v: Val) {
        let ty = self.ty(v);
        let exact = |v: Val| self.ty(v).exact();
        // Numbers that can't be large are like machine words, except that subtracting
        // naturals can have to stop at zero.
        let plain = [a, b, v].iter().all(|&v| self.small(v))
            && !matches!(op, Bin::Shl | Bin::Shr)
            && (op != Bin::Sub || !self.saturates(f, block, v, [a, b]));
        match op {
            _ if op.compares() => return self.comparison(op, a, b, v),
            Bin::To if !ty.float() => return self.convert(a, v),
            _ if ty.float() && op != Bin::Xor => self.double(op, a, b),
            Bin::Div | Bin::Rem => return self.divide(op, a, b, v),
            // An unchecked index still needs a test for overflow.
            Bin::Mul
                if ty != Repr::NUMERAL
                    && [a, b, v].into_iter().any(exact)
                    && self.range(a).bits() + self.range(b).bits() > BITS =>
            {
                return self.product(a, b, v);
            }
            _ if exact(v) && !plain && op != Bin::Mul => return self.exact(op, a, b, v),
            Bin::Shl | Bin::Shr => self.shift(op, a, b, ty),
            Bin::Min | Bin::Max => self.extreme(op, a, b),
            Bin::Xor if ty.float() && self.known(b) == Some(i64::MIN) => {
                self.push(a);
                self.body.op(NEGATE_DOUBLE);
            }
            _ => {
                self.pair(op, a, b);
                self.body.op(operation(op, true));
                if matches!(op, Bin::Add | Bin::Sub | Bin::Mul) {
                    self.truncate(ty);
                }
                return self.set_word(v);
            }
        }
        self.set(v);
    }

    /// Push two words. If their order doesn't matter, start with the one that the
    /// instruction before computed.
    fn pair(&mut self, op: Bin, mut a: Val, mut b: Val) {
        let fixed = matches!(
            op,
            Bin::Sub | Bin::Lt | Bin::Gt | Bin::Le | Bin::Ge | Bin::Shl | Bin::Shr
        );
        if !fixed && self.known(b).is_none() {
            let local = self.local(b);
            if self.body.has_just_set(local) {
                (a, b) = (b, a);
            }
        }
        self.push_word(a);
        self.push_word(b);
    }

    /// Drop the bits above a word's width.
    fn truncate(&mut self, ty: Repr) {
        match ty {
            Repr::U8 => self.body.number(255),
            Repr::U16 => self.body.number(0xffff),
            Repr::U32 => {
                self.body.op(WRAP);
                return self.body.extend();
            }
            _ => return,
        }
        self.body.op(AND);
    }

    /// The machine uses the low six bits of an amount. From 64 on, the result is zero.
    fn shift(&mut self, op: Bin, a: Val, b: Val, ty: Repr) {
        match self.known(b) {
            Some(0..64) => {
                self.pair(op, a, b);
                self.body.op(operation(op, true));
            }
            Some(_) => return self.body.number(0),
            None => {
                self.keep(a);
                self.keep(b);
                self.body.op(operation(op, true));
                self.body.number(0);
                self.keep(b);
                self.body.number(64);
                self.body.ops(&[LESS_UNSIGNED, SELECT]);
            }
        }
        if op == Bin::Shl {
            self.truncate(ty);
        }
    }

    /// Push the smaller or larger word.
    fn extreme(&mut self, op: Bin, a: Val, b: Val) {
        let less = if op == Bin::Min { Bin::Lt } else { Bin::Gt };
        for v in [a, b, a, b] {
            self.keep(v);
        }
        self.body.op(operation(less, self.unsigned(a, b)));
        self.body.op(SELECT);
    }

    /// Push an answer: whether an integer isn't small.
    pub(crate) fn large(&mut self, v: Val) {
        self.keep(v);
        if self.ty(v).unborrowed() == Repr::NAT {
            return self.above(BITS);
        }
        // A pointer is the only one whose two highest bits differ.
        self.keep(v);
        self.body.number(1);
        self.body.ops(&[SHL, XOR]);
        self.body.number(0);
        self.body.op(LESS);
    }

    /// Whether the word on the stack has any bits from `bit` on.
    fn above(&mut self, bit: u32) {
        self.body.number(bit.into());
        self.body.op(SHR);
        self.body.ops(if bit < 32 {
            &[IS_ZERO, IS_ZERO_32]
        } else {
            &[WRAP]
        });
    }

    /// Whether any of the values isn't small. Return false if the bounds rule that out.
    fn any_large(&mut self, values: &[Val]) -> bool {
        let mut any = false;
        for (i, &v) in values.iter().enumerate() {
            if self.small(v) || values[..i].contains(&v) {
                continue;
            }
            self.large(v);
            if any {
                self.body.op(OR_32);
            }
            any = true;
        }
        any
    }

    /// Set the value to the word on the stack and keep it there, then push whether it's out
    /// of the range of small numbers.
    fn out_of_range(&mut self, v: Val) {
        let local = self.local(v);
        self.body.set(local);
        self.body.get(local);
        if self.ty(v) == Repr::NAT {
            return self.above(BITS);
        }
        // The three highest bits are the same in a small number.
        self.body.get(local);
        self.body.number(1);
        self.body.ops(&[SHL, XOR]);
        self.above(62);
    }

    fn call_exact(&mut self, routine: Own, a: Val, b: Val) {
        self.keep_word(a);
        self.keep_word(b);
        self.finish_helper(routine, 2, &[]);
    }

    /// If the answer on the stack is true, replace a result by that of a helper.
    fn correct(&mut self, routine: Own, a: Val, b: Val, v: Val) {
        self.body.ops(&[IF, EMPTY]);
        self.call_exact(routine, a, b);
        self.set_word(v);
        self.body.op(END);
    }

    /// Call a helper if any of the values is large. Otherwise do as `fast` says.
    fn unless_large(&mut self, routine: Own, [a, b]: [Val; 2], v: Val, fast: Write) {
        let tests = self.any_large(&[a, b]);
        if tests {
            self.body.ops(&[IF, I64]);
            self.call_exact(routine, a, b);
            self.body.op(ELSE);
        }
        fast(self, a, b, v);
        if tests {
            self.body.op(END);
        }
        self.set(v);
    }

    fn exact(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let routine = match op {
            Bin::Add => Own::Add,
            Bin::Sub if self.ty(v) == Repr::NAT => return self.difference(a, b, v),
            Bin::Sub => Own::Sub,
            Bin::Shl | Bin::Shr => return self.exact_shift(op, a, b, v),
            Bin::And => Own::And,
            Bin::Or => Own::Or,
            Bin::Xor => Own::Xor,
            Bin::Min => Own::Min,
            Bin::Max => Own::Max,
            _ => unreachable!("expected integer arithmetic"),
        };
        if matches!(op, Bin::Add | Bin::Sub) {
            self.keep(a);
            self.keep(b);
            self.body.op(operation(op, true));
            self.out_of_range(v);
            // The tags of two pointers cancel out.
            if op == Bin::Sub && !self.small(a) && !self.small(b) {
                self.large(b);
                self.body.op(OR_32);
            }
            return self.correct(routine, a, b, v);
        }
        self.unless_large(
            routine,
            [a, b],
            v,
            match op {
                Bin::And => |code, a, b, _| code.bitwise(AND, a, b),
                Bin::Or => |code, a, b, _| code.bitwise(OR, a, b),
                Bin::Xor => |code, a, b, _| code.bitwise(XOR, a, b),
                Bin::Min => |code, a, b, _| code.extreme(Bin::Min, a, b),
                _ => |code, a, b, _| code.extreme(Bin::Max, a, b),
            },
        );
    }

    fn bitwise(&mut self, op: u8, a: Val, b: Val) {
        self.keep(a);
        self.keep(b);
        self.body.op(op);
    }

    /// A difference of naturals, which stops at zero. A small number less a pointer is
    /// always zero.
    fn difference(&mut self, a: Val, b: Val, v: Val) {
        self.bitwise(SUB, a, b);
        self.body.number(0);
        self.bitwise(GREATER_EQUAL_UNSIGNED, a, b);
        self.body.op(SELECT);
        if self.small(a) {
            return self.set(v);
        }
        self.out_of_range(v);
        // Two pointers can be close to each other.
        if !self.small(b) {
            self.large(b);
            self.body.op(OR_32);
        }
        self.correct(Own::NatSub, a, b, v);
    }

    fn exact_shift(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let routine = if op == Bin::Shl { Own::Shl } else { Own::Shr };
        let amount = self.known(b).and_then(|n| u32::try_from(n).ok());
        let Some(amount) = amount.filter(|&n| n < BITS) else {
            self.call_exact(routine, a, b);
            return self.set(v);
        };
        let tests = match op {
            Bin::Shl if self.range(a).bits() + amount > BITS => {
                self.keep(a);
                self.above(BITS - amount);
                true
            }
            Bin::Shr => self.any_large(&[a]),
            _ => false,
        };
        if tests {
            self.body.ops(&[IF, I64]);
            self.call_exact(routine, a, b);
            self.body.op(ELSE);
        }
        self.bitwise(operation(op, true), a, b);
        if tests {
            self.body.op(END);
        }
        self.set(v);
    }

    /// Two factors with enough zeros above them have a small product. Pointers have at most
    /// one zero there.
    fn product(&mut self, a: Val, b: Val, v: Val) {
        let natural = [a, b].iter().all(|&v| self.ty(v) != Repr::INT);
        self.zeros(a, natural);
        self.zeros(b, natural);
        self.body.op(ADD);
        // The product of two negative powers of two can be 2^61.
        self.body.number(if natural { 67 } else { 68 });
        self.body.ops(&[LESS, IF, I64]);
        let exact = self.ty(v).exact();
        self.call_exact(if exact { Own::Mul } else { Own::MulIndex }, a, b);
        self.body.op(ELSE);
        self.bitwise(MUL, a, b);
        self.body.op(END);
        self.set(v);
    }

    /// Push how many bits above a number are like its sign.
    fn zeros(&mut self, v: Val, natural: bool) {
        if let Some(n) = self.known(v) {
            return self.body.number((n ^ n >> 63).leading_zeros().into());
        }
        self.keep(v);
        if !natural {
            self.sign(v);
            self.body.op(XOR);
        }
        self.body.op(LEADING_ZEROS);
    }

    /// Push -1 for a negative word and 0 for any other.
    fn sign(&mut self, v: Val) {
        self.keep(v);
        self.body.number(63);
        self.body.op(SHR_SIGNED);
    }

    /// A division by zero gives zero, and its remainder is the dividend.
    fn divide(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        let quotient = op == Bin::Div;
        let signed = self.ty(v) == Repr::INT;
        let routine = if quotient { Own::Div } else { Own::Rem };
        let by = self.known(b);
        // The quotient of the smallest number by -1 isn't small.
        if signed && quotient && !matches!(by, Some(1..)) {
            self.call_exact(routine, a, b);
            return self.set(v);
        }
        let power = by.is_some_and(|n| n > 0 && n.cast_unsigned().is_power_of_two());
        let fast: Write = match (quotient, signed) {
            (false, _) if power => |code, a, b, _| {
                code.keep(a);
                code.body.number(code.known(b).unwrap() - 1);
                code.body.op(AND);
            },
            (true, _) if power => |code, a, b, v| {
                code.keep(a);
                let bits = code.known(b).unwrap().trailing_zeros();
                code.body.number(bits.into());
                let signed = code.ty(v) == Repr::INT;
                code.body.op(if signed { SHR_SIGNED } else { SHR });
            },
            (true, true) => Self::signed_quotient,
            (false, true) => Self::signed_remainder,
            (true, false) => |code, a, b, _| code.divide_words(Bin::Div, true, a, b),
            (false, false) => |code, a, b, _| code.divide_words(Bin::Rem, true, a, b),
        };
        self.unless_large(routine, [a, b], v, fast);
    }

    fn divide_words(&mut self, op: Bin, unsigned: bool, a: Val, b: Val) {
        let by = self.known(b);
        if by.is_none_or(|n| n == 0) {
            self.keep(b);
            self.body.ops(&[IS_ZERO, IF, I64]);
            if op == Bin::Div {
                self.body.number(0);
            } else {
                self.keep(a);
            }
            self.body.op(ELSE);
        }
        self.bitwise(operation(op, unsigned), a, b);
        if by.is_none_or(|n| n == 0) {
            self.body.op(END);
        }
    }

    /// The machine rounds towards zero, but the remainder must not be negative. The
    /// divisor is positive here, so subtract 1 from the quotient.
    fn signed_quotient(&mut self, a: Val, b: Val, v: Val) {
        let local = self.local(v);
        self.bitwise(operation(Bin::Div, false), a, b);
        self.body.set(local);
        self.body.get(local);
        self.keep(a);
        self.body.get(local);
        self.keep(b);
        self.body.ops(&[MUL, SUB]);
        self.body.number(63);
        self.body.ops(&[SHR_SIGNED, ADD]);
    }

    /// Add the size of the divisor to a negative remainder.
    fn signed_remainder(&mut self, a: Val, b: Val, v: Val) {
        let local = self.local(v);
        self.divide_words(Bin::Rem, false, a, b);
        self.body.set(local);
        self.body.get(local);
        if let Some(n) = self.known(b) {
            self.body.number(n.wrapping_abs());
        } else {
            self.keep(b);
            self.sign(b);
            self.body.op(XOR);
            self.sign(b);
            self.body.op(SUB);
        }
        self.body.get(local);
        self.body.number(63);
        self.body.ops(&[SHR_SIGNED, AND, ADD]);
    }

    /// An integer as another type of integer, or the bits of a double.
    fn convert(&mut self, a: Val, v: Val) {
        let (from, to) = (self.ty(a), self.ty(v));
        let routine = if from.exact() && to.exact() {
            None
        } else if !self.small(a) {
            self.large(a);
            Some(Own::Word)
        } else if to.exact() && from.wraps() && !self.within(a, (1 << BITS) - 1) {
            self.keep(a);
            self.above(BITS);
            Some(Own::Nat)
        } else {
            None
        };
        if let Some(routine) = routine {
            self.body.ops(&[IF, I64]);
            self.keep_word(a);
            self.finish_helper(routine, 1, &[]);
            self.body.op(ELSE);
            self.keep_word(a);
            self.body.op(END);
        } else {
            self.push_word(a);
        }
        if !to.exact() {
            self.truncate(to);
        }
        self.set(v);
    }

    fn double(&mut self, op: Bin, a: Val, b: Val) {
        let code = match op {
            Bin::To if self.float(a) => return self.push(a),
            Bin::To => return self.double_of(a),
            Bin::Add => 0xa0,
            Bin::Sub => 0xa1,
            Bin::Mul => 0xa2,
            Bin::Div => 0xa3,
            // These order the zeros by their sign. Only the larger keeps NaN.
            Bin::Max => 0xa5,
            Bin::Min => return self.smaller_double(a, b),
            _ => {
                self.keep(a);
                return self.body.op(SQRT);
            }
        };
        self.push(a);
        self.push(b);
        self.body.op(code);
    }

    fn double_of(&mut self, a: Val) {
        let tests = self.any_large(&[a]);
        if tests {
            self.body.ops(&[IF, F64]);
            self.keep(a);
            self.finish_helper(Own::Double, 1, &[]);
            self.body.ops(&[FROM_BITS, ELSE]);
        }
        self.keep_word(a);
        self.body.op(TO_DOUBLE);
        if tests {
            self.body.op(END);
        }
    }

    /// The machine gives NaN if either is NaN, so choose the other one then.
    fn smaller_double(&mut self, a: Val, b: Val) {
        for v in [b, a, a, b] {
            self.keep(v);
        }
        self.body.op(MIN_DOUBLE);
        for v in [b, a] {
            self.keep(v);
            self.keep(v);
            self.body.ops(&[DOUBLE_NOT_EQUAL, SELECT]);
        }
    }

    fn comparison(&mut self, op: Bin, a: Val, b: Val, v: Val) {
        // A one-bit number already answers these comparisons, as in n % 2 == 1.
        if matches!((op, self.known(b)), (Bin::Eq, Some(1)) | (Bin::Ne, Some(0)))
            && !self.float(a)
            && self.within(a, 1)
        {
            self.push(a);
            return self.set(v);
        }
        if self.float(a) {
            self.compare_doubles(op, a, b);
        } else {
            self.compare_words(op, a, b);
        }
        if op != Bin::Order {
            self.body.extend();
        }
        self.set(v);
    }

    /// Push an answer, or for `Order` a word.
    fn compare_words(&mut self, op: Bin, a: Val, b: Val) {
        let unsigned = self.unsigned(a, b);
        // A pointer is above or below every small number, as its sign says.
        let tests = !self.small(a) && !self.small(b);
        if tests {
            self.large(a);
            self.otherwise_order(op, Own::Compare.into(), a, b);
        }
        if op == Bin::Order {
            self.bitwise(operation(Bin::Gt, unsigned), a, b);
            self.body.extend();
            self.bitwise(operation(Bin::Ge, unsigned), a, b);
            self.body.extend();
            self.body.op(ADD);
        } else if op == Bin::Eq && self.known(b) == Some(0) {
            self.keep_or_push(a, tests);
            self.body.op(IS_ZERO);
        } else if tests {
            self.bitwise(operation(op, unsigned), a, b);
        } else {
            self.pair(op, a, b);
            self.body.op(operation(op, unsigned));
        }
        if tests {
            self.body.op(END);
        }
    }

    fn keep_or_push(&mut self, v: Val, again: bool) {
        if again {
            self.keep(v);
        } else {
            self.push(v);
        }
    }

    /// If the answer on the stack is true, get the order of two values from a helper and
    /// compare that with the one for equal values. The code for the other case follows.
    fn otherwise_order(&mut self, op: Bin, helper: Callee, a: Val, b: Val) {
        self.body
            .ops(&[IF, if op == Bin::Order { I64 } else { I32 }]);
        self.keep_word(a);
        self.keep_word(b);
        self.body.call(CALL, helper);
        if op != Bin::Order {
            self.body.number(1);
            self.body.op(operation(op, true));
        }
        self.body.op(ELSE);
    }

    /// Zeros differ by their sign and every NaN is the same, after all numbers. So a helper
    /// compares what seems equal or doesn't have an order.
    fn compare_doubles(&mut self, op: Bin, a: Val, b: Val) {
        if op != Bin::Order {
            for (a, b, op) in [(a, b, op), (b, a, op.swap_if(true))] {
                if let Some(n) = self.known(b).map(|n| f64::from_bits(n.cast_unsigned()))
                    && !n.is_nan()
                    && n != 0.0
                {
                    return self.compare_with(op, a, n);
                }
            }
        }
        self.bitwise(DOUBLE_LESS, a, b);
        self.bitwise(DOUBLE_GREATER, a, b);
        self.body.ops(&[OR_32, IS_ZERO_32]);
        self.otherwise_order(op, ORDER_F64, a, b);
        match op {
            Bin::Eq => self.body.number_32(0),
            Bin::Ne => self.body.number_32(1),
            Bin::Lt | Bin::Le => self.bitwise(DOUBLE_LESS, a, b),
            Bin::Gt | Bin::Ge => self.bitwise(DOUBLE_GREATER, a, b),
            _ => {
                self.bitwise(DOUBLE_GREATER, a, b);
                self.body.extend();
                self.body.number(1);
                self.body.op(SHL);
            }
        }
        self.body.op(END);
    }

    /// Compare with a number that isn't zero, which equals only itself.
    fn compare_with(&mut self, op: Bin, a: Val, n: f64) {
        let (code, opposite) = match op {
            Bin::Eq => (DOUBLE_EQUAL, false),
            Bin::Ne => (DOUBLE_NOT_EQUAL, false),
            Bin::Lt => (DOUBLE_LESS, false),
            Bin::Le => (DOUBLE_LESS_EQUAL, false),
            Bin::Gt => (DOUBLE_LESS_EQUAL, true),
            _ => (DOUBLE_LESS, true),
        };
        self.push(a);
        self.body.op(CONST_DOUBLE);
        self.body.ops(&n.to_le_bytes());
        self.body.op(code);
        if opposite {
            self.body.op(IS_ZERO_32);
        }
    }
}
