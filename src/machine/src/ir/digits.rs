//! Arithmetic on numbers a word at a time, in nothing but a word's own
//! arithmetic, which wraps: what both the natural runtime's digits and a
//! number split into words are added, taken and multiplied with.
//!
//! A carry out of a sum is the sum coming out less than what was added, and
//! a digit's product with another is evaluated from the halves of each,
//! each product of halves fitting a word. A target free to do better -- an
//! add with carry, a multiply answering both words -- sees the pattern
//! where it lowers these.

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

/// `x + y + carry` for words: the word of the sum, and what it carries,
/// which is zero, one or two. Each add wraps, and came out less than what
/// it added exactly where it carried. Where `carry` is at most one, at most
/// one of the two adds carries.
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

/// `x - y - borrow` for words: the word of the difference, and what it
/// borrows. Where `borrow` is at most one, at most one of the two borrows.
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

/// The two words of `x * y`, low then high: the product at the word, which
/// is its low word, and the high word a target multiplying two words into
/// two answers in the same instruction. A target without one has it written
/// as the products of halves: see [`mul_halves`].
pub(super) fn mul_wide(b: &mut Builder<'_>, x: ValueId, y: ValueId) -> WideProduct {
    // The high word first: written as halves, it evaluates the low word on
    // the way, which the product after it then is.
    let high = b.binary(Binary::MulHigh, x, y);
    let low = b.binary(Binary::Mul, x, y);
    WideProduct { low, high }
}

/// The two words of `x * y`, low then high, on a target whose word is
/// `word_bits` wide: from the four products of their halves, each of which
/// fits a word.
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
    // The two middle products may carry past the word, which is a whole
    // half-word's worth of the high word.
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

/// The high half of the 128-bit product of two numbers of at most 64 bits,
/// for a target whose word is narrower. No sum passes 64 bits: a product of
/// halves leaves room for two more.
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
