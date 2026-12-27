//! Lowers arithmetic at the classes that its ranges allow. Targets select the
//! instructions later.

use super::{Binary, Builder, Class, Relation, ValueId, WordWidth};
use barb::Operation;

impl WordWidth {
    fn is_wider(self, bounds: barb::Bounds) -> bool {
        bounds.width().is_some_and(|bits| bits > self.bits())
    }

    /// Returns the class of a slot or join that receives values of both
    /// classes.
    pub(super) fn widest(self, a: Class, b: Class) -> Class {
        match (a, b) {
            (Class::Natural, _) | (_, Class::Natural) => Class::Natural,
            (Class::Word, Class::Bounded(wide)) | (Class::Bounded(wide), Class::Word)
                if self.is_wider(wide) =>
            {
                Class::Bounded(barb::Bounds::new(0, wide.high))
            }
            (Class::Word, _) | (_, Class::Word) => Class::Word,
            // The combined range can be narrower than either class's width, and
            // keeps a lower bound that both have.
            (Class::Bounded(a), Class::Bounded(b)) => Class::Bounded(a.or(b)),
            _ => a,
        }
    }

    /// Returns a class that can hold every value of both classes.
    ///
    /// Unlike [`Self::widest`], this doesn't keep a lower bound. It only says
    /// how much room the operands need. Barb has already found the range of the
    /// result.
    fn room(self, a: Class, b: Class) -> Class {
        match (a, b) {
            (Class::Natural, _) | (_, Class::Natural) => Class::Natural,
            (Class::Word, Class::Bounded(wide)) | (Class::Bounded(wide), Class::Word)
                if self.is_wider(wide) =>
            {
                Class::Bounded(barb::Bounds::new(0, wide.high))
            }
            (Class::Word, _) | (_, Class::Word) => Class::Word,
            (Class::Bounded(a), Class::Bounded(b)) => Class::Bounded(barb::Bounds::new(
                0,
                a.high.zip(b.high).map(|(a, b)| a.max(b)),
            )),
            _ => a,
        }
    }

    /// Reads `value` as `class`, and converts it only if it doesn't fit.
    pub(super) fn at(self, b: &mut Builder, value: ValueId, class: Class) -> ValueId {
        if b.class(value).fits(class, self) {
            value
        } else {
            b.convert(class, value)
        }
    }
}

impl WordWidth {
    pub(super) fn compare(
        self,
        b: &mut Builder,
        relation: Relation,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        let class = self.widest(b.class(left), b.class(right));
        let left = self.at(b, left, class);
        let right = self.at(b, right, class);
        b.compare(relation, left, right)
    }

    /// Returns the class that the operands of `op` need, if its result is
    /// `result`.
    fn brought(self, b: &Builder, op: Operation, result: Class, operands: [ValueId; 2]) -> Class {
        let [left, right] = operands.map(|operand| b.class(operand));
        // Arithmetic in a word wraps, so if the result fits a word, only the
        // low word of each operand matters. Division and remainder read all of
        // both operands.
        let wraps = !matches!(op, Operation::Div | Operation::Mod)
            && [left, right].contains(&Class::Word)
            && result.fits(Class::Word, self);
        match (op, self.room(left, right)) {
            (_, Class::Natural) => Class::Natural,
            _ if wraps => Class::Word,
            // `or` and `xor` can set bits that neither upper bound has, but
            // none above the top bit of the wider one.
            (Operation::Or | Operation::Xor, Class::Bounded(bounds)) => {
                Class::Bounded(bounds.merged(barb::Bounds::at(0), barb::BitwiseMerge::Xor))
            }
            (_, brought) => brought,
        }
    }

    pub(super) fn lower(
        self,
        b: &mut Builder,
        op: Operation,
        result: Class,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        if op == Operation::Monus {
            return self.monus(b, result, left, right);
        }
        if op == Operation::Pow {
            return shifted_one(b, result, left, right)
                .unwrap_or_else(|| self.power(b, result, left, right, None));
        }
        self.exact(b, op, result, left, right)
    }

    /// Lowers arithmetic whose result fits its inferred range. For subtraction
    /// the caller has also proved that the result cannot be negative.
    pub(super) fn exact(
        self,
        b: &mut Builder,
        op: Operation,
        result: Class,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        // If the operands fit the class of the result, compute in that class.
        // The result then keeps the range that Barb proved. Otherwise compute
        // in a class with enough room, and narrow the result.
        let brought = self.brought(b, op, result, [left, right]);
        let class = if brought.fits(result, self) {
            result
        } else {
            self.room(result, brought)
        };
        // An operand can be below the result's lower bound, as a divisor often
        // is.
        let operands = class.down_to_zero();
        let left = self.at(b, left, operands);
        let right = self.at(b, right, operands);
        // An operand can be narrower than the result, so give the class
        // explicitly.
        let computed = match op {
            Operation::Add => b.binary_at(class, Binary::Add, left, right),
            Operation::Mul => b.binary_at(class, Binary::Mul, left, right),
            Operation::Div => b.binary_at(class, Binary::Div, left, right),
            Operation::Mod => b.binary_at(class, Binary::Mod, left, right),
            Operation::And => b.binary_at(class, Binary::And, left, right),
            Operation::Or => b.binary_at(class, Binary::Or, left, right),
            Operation::Xor => b.binary_at(class, Binary::Xor, left, right),
            Operation::Monus => b.binary_at(class, Binary::Sub, left, right),
            Operation::Pow => unreachable!("lowered separately"),
            Operation::Equals { .. } | Operation::LessThan { .. } => {
                unreachable!("comparison lowered separately")
            }
        };
        // Barb proved the range of the exact result. If a word wraps while
        // computing it, the exact result still fits, so it can be read at the
        // narrower class.
        if matches!(result, Class::Bounded(_)) && class.fits(Class::Word, self) {
            return b.fit_word(result, computed);
        }
        self.at(b, computed, result)
    }

    /// Computes `base` to the power of `exponent` by squaring. Each step takes
    /// the lowest bit of the exponent, and multiplies the result by `base` if
    /// it is set.
    ///
    /// All steps fit the class of the result. The product so far is the base to
    /// the power of the exponent's low bits. The base is squared only while
    /// higher bits are left. So neither is ever greater than the result.
    fn power(
        self,
        b: &mut Builder,
        result: Class,
        base: ValueId,
        exponent: ValueId,
        modulus: Option<ValueId>,
    ) -> ValueId {
        // The loop computes in the class of the result, even if the base is
        // narrower. The product and the halved exponent can go below the lower
        // bounds of the result and of the exponent, so those are dropped.
        let work = result.down_to_zero();
        let base = b.convert(work, base);
        let one = b.constant(work, 1);
        let one = self.reduced(b, work, one, modulus);
        let bit = Class::fixed(1);
        let counted = b.class(exponent).down_to_zero();
        let exponent = b.convert(counted, exponent);
        b.loop_(&[one, base, exponent], &[result], |b, state| {
            let [built, base, exponent] = [state[0], state[1], state[2]];
            let zero = b.constant(counted, 0);
            let done = self.compare(b, Relation::Equal, exponent, zero);
            b.exit_if(done, |b| b.break_(&[built]));
            let two = b.constant(Class::fixed(2), 2);
            let low = self.lower(b, Operation::Mod, bit, exponent, two);
            let built = b.if_one(
                low,
                work,
                |b| {
                    let product = b.binary_at(work, Binary::Mul, built, base);
                    self.reduced(b, work, product, modulus)
                },
                |_| built,
            );
            let rest = self.lower(b, Operation::Div, counted, exponent, two);
            let last = self.compare(b, Relation::Equal, rest, zero);
            let base = b.if_one(
                last,
                work,
                |_| base,
                |b| {
                    let square = b.binary_at(work, Binary::Mul, base, base);
                    self.reduced(b, work, square, modulus)
                },
            );
            b.continue_(&[built, base, rest]);
        })[0]
    }

    /// Computes a power modulo `modulus` without computing the full power.
    ///
    /// A modulus of zero leaves the power as it is. So if it may be zero, the
    /// intermediate values are unbounded. Otherwise the product of two reduced
    /// values is less than the square of the modulus.
    pub(super) fn power_mod(
        self,
        b: &mut Builder,
        result: Class,
        base: ValueId,
        exponent: ValueId,
        modulus: ValueId,
    ) -> ValueId {
        if b.known_number(modulus) == Some(0) {
            return self.lower(b, Operation::Pow, result, base, exponent);
        }
        let work = b
            .class(modulus)
            .facts()
            .filter(|bounds| bounds.low > 0)
            .and_then(|bounds| bounds.high)
            .or_else(|| b.known_number(modulus).filter(|&value| value > 0))
            .and_then(|high| {
                let bits = (high - 1).bit_width();
                let room = (bits * 2).max(high.bit_width());
                (room <= 64).then(|| Class::fixed(u16::try_from(room).expect("a word's width")))
            })
            .unwrap_or(Class::Natural);
        // Reduce before narrowing, because truncating a wide base would change
        // its remainder.
        let base = self.lower(b, Operation::Mod, work, base, modulus);
        let computed = self.power(b, work, base, exponent, Some(modulus));
        self.at(b, computed, result)
    }

    fn reduced(
        self,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        modulus: Option<ValueId>,
    ) -> ValueId {
        modulus.map_or(value, |m| self.lower(b, Operation::Mod, class, value, m))
    }
}

impl WordWidth {
    /// Lowers a subtraction that stops at zero.
    ///
    /// The operands are read at a common class, as in a comparison. The result
    /// is never greater than `left`, so its class can be narrower. A natural
    /// operand can only give a natural result, and a machine operand only a
    /// machine one, so otherwise the result is converted.
    fn monus(self, b: &mut Builder, result: Class, left: ValueId, right: ValueId) -> ValueId {
        let class = self.widest(b.class(left), b.class(right));
        let left = self.at(b, left, class);
        let right = self.at(b, right, class);
        let natural = class == Class::Natural;
        if natural == (result == Class::Natural) {
            return b.binary_at(result, Binary::Monus, left, right);
        }
        let computed = b.binary_at(class, Binary::Monus, left, right);
        self.at(b, computed, result)
    }
}

/// Writes two to the power of `exponent` as one shifted up, or returns `None`
/// if the base isn't two.
///
/// This avoids multiplying step by step. A multiplication or division by the
/// power can also become a shift.
fn shifted_one(
    b: &mut Builder,
    result: Class,
    base: ValueId,
    exponent: ValueId,
) -> Option<ValueId> {
    if b.known_number(base) != Some(2)
        || !matches!(result, Class::Bounded(_) | Class::Word | Class::Natural)
    {
        return None;
    }
    let one = if result == Class::Natural {
        let one = b.constant(Class::fixed(1), 1);
        b.convert(Class::Natural, one)
    } else {
        b.constant(result.down_to_zero(), 1)
    };
    Some(b.binary_at(result, Binary::ShiftUp, one, exponent))
}
