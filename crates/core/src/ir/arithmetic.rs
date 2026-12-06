//! Preserve arithmetic and its range-selected classes until target selection.

use super::{Binary, Builder, Class, Relation, ValueId};
use barb::Operation;

pub(super) fn widest(a: Class, b: Class) -> Class {
    match (a, b) {
        (Class::Natural, _) | (_, Class::Natural) => Class::Natural,
        (Class::Word, _) | (_, Class::Word) => Class::Word,
        // What either can be, which is narrower than the wider of the two
        // wherever the two say more than a width does.
        (Class::Bounded(a), Class::Bounded(b)) => Class::Bounded(a.or(b)),
        _ => a,
    }
}

/// A value read as `class`.
///
/// One already narrow enough is read as it stands: a class is what a value
/// can be, so anything that fits is already something this reads. Only a
/// value that does not fit is converted, which is what `met` says about the
/// same question one tier along -- and what the two of them agreeing saves
/// is a width change that changes no width.
/// A class with room for every value either of two can be.
///
/// Not a class either of them is: what a sum can be is narrower than what
/// it is worked out in, and the tier above said which. This answers only
/// the room.
fn room(a: Class, b: Class) -> Class {
    match (a, b) {
        (Class::Natural, _) | (_, Class::Natural) => Class::Natural,
        (Class::Word, _) | (_, Class::Word) => Class::Word,
        (Class::Bounded(a), Class::Bounded(b)) => Class::Bounded(barb::Bounds {
            low: 0,
            high: a.high.zip(b.high).map(|(a, b)| a.max(b)),
        }),
        _ => a,
    }
}

fn at(b: &mut Builder, value: ValueId, class: Class) -> ValueId {
    if b.class(value).fits(class) {
        value
    } else {
        b.convert(class, value)
    }
}

pub(super) fn compare(
    b: &mut Builder,
    relation: Relation,
    left: ValueId,
    right: ValueId,
) -> ValueId {
    let class = widest(b.class(left), b.class(right));
    let left = at(b, left, class);
    let right = at(b, right, class);
    b.compare(relation, left, right)
}

pub(super) fn lower(
    b: &mut Builder,
    op: Operation,
    result: Class,
    left: ValueId,
    right: ValueId,
) -> ValueId {
    if op == Operation::Monus {
        return monus(b, result, left, right);
    }
    if op == Operation::Pow {
        return shifted_one(b, result, left, right)
            .unwrap_or_else(|| power(b, result, left, right, None));
    }
    // Where the answer lives, if there is room there for what either side
    // brings: then nothing is converted afterwards and the answer says what
    // the tier above proved it can be, rather than what it needed room for.
    // Otherwise somewhere with the room, and narrowed after.
    let brought = room(b.class(left), b.class(right));
    // A bitwise or can set bits neither side's greatest has, but none
    // above the wider's top bit.
    let brought = match (op, brought) {
        (Operation::Or | Operation::Xor, Class::Bounded(bounds)) => {
            Class::Bounded(bounds.merged(barb::Bounds::at(0), barb::BitwiseMerge::Xor))
        }
        _ => brought,
    };
    let class = if brought.fits(result) {
        result
    } else {
        room(result, brought)
    };
    let left = at(b, left, class);
    let right = at(b, right, class);
    // An operand may be narrower than the width the answer is worked out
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
    at(b, computed, result)
}

/// A monus reads its operands as a comparison does, and answers at the
/// class the tier above proved, which may be narrower than either operand:
/// the answer is never more than `left`. Only a natural's monus answers a
/// natural, so a machine answer to one is converted afterwards.
fn monus(b: &mut Builder, result: Class, left: ValueId, right: ValueId) -> ValueId {
    let class = widest(b.class(left), b.class(right));
    let left = at(b, left, class);
    let right = at(b, right, class);
    let natural = class == Class::Natural;
    if natural == (result == Class::Natural) {
        return b.binary_at(result, Binary::Monus, left, right);
    }
    let computed = b.binary_at(class, Binary::Monus, left, right);
    at(b, computed, result)
}

/// Two to the power of `exponent`, which is one moved up `exponent` places:
/// at a natural where nothing bounds it, so the power is never worked out a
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

/// `base` to the power of `exponent`, by squaring: a bit of the exponent a
/// step, from the bottom, multiplying in the base's power for each bit
/// that is set.
///
/// Everything is worked out at the answer's class, which the tier above
/// proved it fits. That holds for every step as well: what has been
/// multiplied in is the base to the power of the exponent's low bits, and
/// the base is squared only while bits are left above, so neither is ever
/// more than the answer.
fn power(
    b: &mut Builder,
    result: Class,
    base: ValueId,
    exponent: ValueId,
    modulus: Option<ValueId>,
) -> ValueId {
    // Loop state is held at one class throughout, which is the answer's
    // even where the base alone is narrower.
    let base = if b.class(base) == result {
        base
    } else {
        b.convert(result, base)
    };
    let one = b.constant(result, 1);
    let one = reduced(b, result, one, modulus);
    let bit = Class::fixed(1);
    let counted = b.class(exponent);
    b.loop_(&[one, base, exponent], &[result], |b, state| {
        let [built, base, exponent] = [state[0], state[1], state[2]];
        let zero = b.constant(counted, 0);
        let done = compare(b, Relation::Equal, exponent, zero);
        b.exit_if(done, |b| b.break_(&[built]));
        let two = b.constant(Class::fixed(2), 2);
        let low = lower(b, Operation::Mod, bit, exponent, two);
        let built = b.if_(
            low,
            &[result],
            |b| {
                let product = b.binary_at(result, Binary::Mul, built, base);
                let remainder = reduced(b, result, product, modulus);
                b.yield_(&[remainder]);
            },
            |b| b.yield_(&[built]),
        )[0];
        let rest = lower(b, Operation::Div, counted, exponent, two);
        let last = compare(b, Relation::Equal, rest, zero);
        let base = b.if_(
            last,
            &[result],
            |b| b.yield_(&[base]),
            |b| {
                let square = b.binary_at(result, Binary::Mul, base, base);
                let squared = reduced(b, result, square, modulus);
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
    b: &mut Builder,
    result: Class,
    base: ValueId,
    exponent: ValueId,
    modulus: ValueId,
) -> ValueId {
    if b.known_number(modulus) == Some(0) {
        return lower(b, Operation::Pow, result, base, exponent);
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
    let base = lower(b, Operation::Mod, work, base, modulus);
    let computed = power(b, work, base, exponent, Some(modulus));
    at(b, computed, result)
}

fn reduced(b: &mut Builder, class: Class, value: ValueId, modulus: Option<ValueId>) -> ValueId {
    modulus.map_or(value, |m| lower(b, Operation::Mod, class, value, m))
}
