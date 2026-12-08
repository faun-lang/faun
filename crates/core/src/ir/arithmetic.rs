//! Preserve arithmetic and its range-selected classes until target selection.

use super::{Binary, Builder, Class, Relation, ValueId};
use barb::Operation;

/// The width of a target's word, which decides where arithmetic is evaluated.
///
/// A class is chosen before anything is split into words, and a bounded
/// number may be wider than a word. Evaluated at a word, a sum of one and a
/// word would lose what the word does not hold.
#[derive(Clone, Copy)]
pub(super) struct WordWidth {
    bits: u16,
}

impl WordWidth {
    pub(super) const fn new(bits: u16) -> Self {
        Self { bits }
    }

    fn is_wider(self, bounds: barb::Bounds) -> bool {
        bounds.width().is_some_and(|bits| bits > self.bits)
    }

    /// The class of a slot or a join that receives either of two values.
    ///
    /// [`Class::fits`] knows no target and reads any bounded number as a
    /// word, so a word beside a number wider than one is said here.
    pub(super) fn widest(self, a: Class, b: Class) -> Class {
        match (a, b) {
            (Class::Natural, _) | (_, Class::Natural) => Class::Natural,
            (Class::Word, Class::Bounded(wide)) | (Class::Bounded(wide), Class::Word)
                if self.is_wider(wide) =>
            {
                Class::Bounded(barb::Bounds {
                    low: 0,
                    high: wide.high,
                })
            }
            (Class::Word, _) | (_, Class::Word) => Class::Word,
            // What either can be, which is narrower than the wider of the two
            // wherever the two say more than a width does.
            (Class::Bounded(a), Class::Bounded(b)) => Class::Bounded(a.or(b)),
            _ => a,
        }
    }

    /// A class with room for every value either of two can be.
    ///
    /// Not a class either of them is: what a sum can be is narrower than
    /// what it is evaluated in, and the tier above said which. This answers
    /// only the room.
    fn room(self, a: Class, b: Class) -> Class {
        match (a, b) {
            (Class::Natural, _) | (_, Class::Natural) => Class::Natural,
            (Class::Word, Class::Bounded(wide)) | (Class::Bounded(wide), Class::Word)
                if self.is_wider(wide) =>
            {
                Class::Bounded(barb::Bounds {
                    low: 0,
                    high: wide.high,
                })
            }
            (Class::Word, _) | (_, Class::Word) => Class::Word,
            (Class::Bounded(a), Class::Bounded(b)) => Class::Bounded(barb::Bounds {
                low: 0,
                high: a.high.zip(b.high).map(|(a, b)| a.max(b)),
            }),
            _ => a,
        }
    }

    fn has_room(self, class: Class, value: Class) -> bool {
        match (value, class) {
            (Class::Bounded(value), Class::Word) => !self.is_wider(value),
            _ => value.fits(class),
        }
    }

    /// A value read as `class`.
    ///
    /// One already narrow enough is read as it stands: a class is what a
    /// value can be, so anything that fits is already something this reads.
    /// Only a value that does not fit is converted.
    pub(super) fn at(self, b: &mut Builder, value: ValueId, class: Class) -> ValueId {
        if self.has_room(class, b.class(value)) {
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

    /// The room the operands of `op` need where its result is `result`.
    fn brought(self, b: &Builder, op: Operation, result: Class, operands: [ValueId; 2]) -> Class {
        let [left, right] = operands.map(|operand| b.class(operand));
        // A word's arithmetic wraps, so a result that fits a word needs no
        // more of an operand than a word holds. A quotient and a remainder
        // read all of both.
        let wraps = !matches!(op, Operation::Div | Operation::Mod)
            && [left, right].contains(&Class::Word)
            && self.has_room(Class::Word, result);
        match (op, self.room(left, right)) {
            (_, Class::Natural) => Class::Natural,
            _ if wraps => Class::Word,
            // A bitwise or can set bits neither side's greatest has, but
            // none above the wider's top bit.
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
        // Where the result lives, if there is room there for what either side
        // brings: then nothing is converted afterwards and the result says what
        // the tier above proved it can be, rather than what it needed room for.
        // Otherwise somewhere with the room, and narrowed after.
        let brought = self.brought(b, op, result, [left, right]);
        let class = if self.has_room(result, brought) {
            result
        } else {
            self.room(result, brought)
        };
        let left = self.at(b, left, class);
        let right = self.at(b, right, class);
        // An operand may be narrower than the width the result is evaluated
        // at, so the width is said rather than taken from whichever operand
        // happens to be on the left.
        let computed = match op {
            Operation::Add => b.binary_at(class, Binary::Add, left, right),
            Operation::Mul => b.binary_at(class, Binary::Mul, left, right),
            Operation::Div => b.binary_at(class, Binary::Div, left, right),
            Operation::Mod => b.binary_at(class, Binary::Mod, left, right),
            Operation::And => b.binary_at(class, Binary::And, left, right),
            Operation::Or => b.binary_at(class, Binary::Or, left, right),
            Operation::Xor => b.binary_at(class, Binary::Xor, left, right),
            Operation::Monus | Operation::Pow => unreachable!("lowered above"),
            Operation::Equals { .. } | Operation::LessThan { .. } => {
                unreachable!("comparison lowered separately")
            }
        };
        self.at(b, computed, result)
    }

    /// `base` to the power of `exponent`, by squaring: a bit of the exponent a
    /// step, from the bottom, multiplying in the base's power for each bit
    /// that is set.
    ///
    /// Everything is evaluated at the result's class, which the tier above
    /// proved it fits. That holds for every step as well: what has been
    /// multiplied in is the base to the power of the exponent's low bits, and
    /// the base is squared only while bits are left above, so neither is ever
    /// more than the result.
    fn power(
        self,
        b: &mut Builder,
        result: Class,
        base: ValueId,
        exponent: ValueId,
        modulus: Option<ValueId>,
    ) -> ValueId {
        // Loop state is held at one class throughout, which is the result's
        // even where the base alone is narrower.
        let base = if b.class(base) == result {
            base
        } else {
            b.convert(result, base)
        };
        let one = b.constant(result, 1);
        let one = self.reduced(b, result, one, modulus);
        let bit = Class::fixed(1);
        let counted = b.class(exponent);
        b.loop_(&[one, base, exponent], &[result], |b, state| {
            let [built, base, exponent] = [state[0], state[1], state[2]];
            let zero = b.constant(counted, 0);
            let done = self.compare(b, Relation::Equal, exponent, zero);
            b.exit_if(done, |b| b.break_(&[built]));
            let two = b.constant(Class::fixed(2), 2);
            let low = self.lower(b, Operation::Mod, bit, exponent, two);
            let built = b.if_(
                low,
                &[result],
                |b| {
                    let product = b.binary_at(result, Binary::Mul, built, base);
                    let remainder = self.reduced(b, result, product, modulus);
                    b.yield_(&[remainder]);
                },
                |b| b.yield_(&[built]),
            )[0];
            let rest = self.lower(b, Operation::Div, counted, exponent, two);
            let last = self.compare(b, Relation::Equal, rest, zero);
            let base = b.if_(
                last,
                &[result],
                |b| b.yield_(&[base]),
                |b| {
                    let square = b.binary_at(result, Binary::Mul, base, base);
                    let squared = self.reduced(b, result, square, modulus);
                    b.yield_(&[squared]);
                },
            )[0];
            b.continue_(&[built, base, rest]);
        })[0]
    }

    /// Work out a power modulo `modulus` without constructing the full power.
    /// A zero modulus leaves its input alone. When it may be zero we use
    /// unbounded intermediates as for an ordinary power. Otherwise two reduced
    /// operands multiply to less than the square of the modulus.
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
                let bits = u64::BITS - (high - 1).leading_zeros();
                let room = (bits * 2).max(u64::BITS - high.leading_zeros());
                (room <= 64).then(|| Class::fixed(u16::try_from(room).expect("a word's width")))
            })
            .unwrap_or(Class::Natural);
        // Reduce before narrowing the base: a wide input can have a small
        // remainder, but truncating it first would change that remainder.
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
    /// A monus reads its operands as a comparison does, and answers at the
    /// class the tier above proved, which may be narrower than either operand:
    /// the result is never more than `left`. Only a natural's monus answers a
    /// natural, so a machine answer to one is converted afterwards.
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

/// Two to the power of `exponent`, which is one moved up `exponent` places:
/// at a natural where nothing bounds it, so the power is never evaluated a
/// multiplication at a time, and whatever divides or multiplies by it can
/// move by the exponent instead.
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
        b.constant(result, 1)
    };
    Some(b.binary_at(result, Binary::ShiftUp, one, exponent))
}
