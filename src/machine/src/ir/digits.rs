//! Arithmetic on numbers of several words, using only arithmetic on single
//! words, which wraps. The natural runtime uses it for its digits, and so do
//! numbers that are split into words.
//!
//! A sum carried if it is less than one of its operands. The product of two
//! digits is computed from their halves, because a product of halves fits a
//! word. A target with an instruction for these, such as an add with carry,
//! recognizes the pattern when it lowers them.

use super::{Binary, Builder, Class, Direction, Relation, ValueId};

const W: Class = Class::Word;

pub(super) struct CarriedDigit {
    pub(super) digit: ValueId,
    pub(super) carry: ValueId,
}

impl CarriedDigit {
    pub(super) const fn new(digit: ValueId, carry: ValueId) -> Self {
        Self { digit, carry }
    }
}

pub(super) struct WideProduct {
    pub(super) low: ValueId,
    pub(super) high: ValueId,
}

/// Computes `x + y + carry` for words. Returns the low word and the carry,
/// which is zero, one or two.
///
/// Each of the two additions wraps. It carried if its result is less than what
/// was added to. If `carry` is at most one, at most one of them carries.
pub(super) fn add_carry(
    b: &mut Builder<'_>,
    x: ValueId,
    y: ValueId,
    carry: ValueId,
) -> CarriedDigit {
    let partial = b.binary(Binary::Add, x, y);
    let first = b.compare(Relation::Less, partial, x);
    let sum = b.binary(Binary::Add, partial, carry);
    let second = b.compare(Relation::Less, sum, partial);
    CarriedDigit {
        digit: sum,
        carry: b.binary(Binary::Add, first, second),
    }
}

/// Computes `x - y - borrow` for words. Returns the low word and the borrow. If
/// `borrow` is at most one, at most one of the two subtractions borrows.
pub(super) fn sub_borrow(
    b: &mut Builder<'_>,
    x: ValueId,
    y: ValueId,
    borrow: ValueId,
) -> CarriedDigit {
    let partial = b.binary(Binary::Sub, x, y);
    let first = b.compare(Relation::Less, x, y);
    let difference = b.binary(Binary::Sub, partial, borrow);
    let second = b.compare(Relation::Less, partial, borrow);
    CarriedDigit {
        digit: difference,
        carry: b.binary(Binary::Add, first, second),
    }
}

/// Computes both words of `x * y`. Many targets get both from one instruction.
/// A target without one uses [`mul_halves`].
pub(super) fn mul_wide(b: &mut Builder<'_>, x: ValueId, y: ValueId) -> WideProduct {
    // Compute the high word first. If it is expanded into halves, that also
    // gives the low word, which the product below can then reuse.
    let high = b.binary(Binary::MulHigh, x, y);
    let low = b.binary(Binary::Mul, x, y);
    WideProduct { low, high }
}

/// Computes both words of `x * y` from the four products of their halves, each
/// of which fits a word of `word_bits`.
pub(super) fn mul_halves(
    b: &mut Builder<'_>,
    x: ValueId,
    y: ValueId,
    word_bits: u16,
) -> WideProduct {
    let bits = word_bits / 2;
    let half = b.constant(W, 1 << bits);
    let [x0, y0] = [x, y].map(|v| b.binary(Binary::Mod, v, half));
    let [x1, y1] = [x, y].map(|v| b.shift(W, Direction::Down, v, bits));
    let low = b.binary(Binary::Mul, x0, y0);
    let across = b.binary(Binary::Mul, x0, y1);
    let back = b.binary(Binary::Mul, x1, y0);
    let high = b.binary(Binary::Mul, x1, y1);
    // The sum of the two middle products can carry. That carry is worth
    // `1 << bits` in the high word.
    let middle = b.binary(Binary::Add, across, back);
    let middle_carry = b.compare(Relation::Less, middle, across);
    let shifted = b.shift(W, Direction::Up, middle, bits);
    let lo = b.binary(Binary::Add, low, shifted);
    let low_carry = b.compare(Relation::Less, lo, low);
    let upper = b.shift(W, Direction::Down, middle, bits);
    let carried = b.shift(W, Direction::Up, middle_carry, bits);
    let hi = b.binary(Binary::Add, high, upper);
    let hi = b.binary(Binary::Add, hi, carried);
    WideProduct {
        low: lo,
        high: b.binary(Binary::Add, hi, low_carry),
    }
}

/// Computes the high half of the 128-bit product of two numbers of at most 64
/// bits, for a target with a narrower word.
///
/// No sum overflows 64 bits, because a product of two halves leaves room to add
/// two more.
pub(super) fn high_of_halves(b: &mut Builder<'_>, x: ValueId, y: ValueId) -> ValueId {
    let whole = Class::fixed(64);
    let half = Class::fixed(32);
    let upper = |b: &mut Builder<'_>, value| {
        let shifted = b.shift(whole, Direction::Down, value, 32);
        b.fit_word(half, shifted)
    };
    let [x0, y0] = [x, y].map(|value| b.convert(half, value));
    let [x1, y1] = [x, y].map(|value| upper(b, value));
    let low = b.binary_at(whole, Binary::Mul, x0, y0);
    let carried = upper(b, low);
    let across = b.binary_at(whole, Binary::Mul, x1, y0);
    let across = b.binary_at(whole, Binary::Add, across, carried);
    let partial = b.convert(half, across);
    let back = b.binary_at(whole, Binary::Mul, x0, y1);
    let back = b.binary_at(whole, Binary::Add, back, partial);
    let high = b.binary_at(whole, Binary::Mul, x1, y1);
    [across, back].into_iter().fold(high, |high, middle| {
        let carried = upper(b, middle);
        b.binary_at(whole, Binary::Add, high, carried)
    })
}
