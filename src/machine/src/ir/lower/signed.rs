//! Sums of signed numbers in two's complement.
//!
//! A tagged number is held as which sign it is and a magnitude, one less
//! than its distance from nought below it. So its word is the magnitude
//! with every bit flipped where it is negative, and the same flip reads the
//! magnitude back. Sums and products wrap at the word, so only the result
//! must fit one with its sign.
//!
//! A magnitude with no bound is a natural, which is a number or an object.
//! The sum of two is computed in a word where both are found small enough,
//! and by the arms of the match otherwise.

use super::{
    Binary, Carried, Class, Locals, LoweredValue, Lowering, Relation, ReturnValue, Storage,
    ValueId, yielded,
};
use crate::ir::{Builder, Direction};

/// A word with fewer bits holds few sums, and its target branches cheaply.
const LEAST_WORD_BYTES: u64 = 4;

impl Lowering<'_> {
    /// The match `expr` as one sum, where it computes one a word holds.
    pub(super) fn signed_sum(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        locals: &Locals,
    ) -> Option<LoweredValue> {
        let sum = self.facts.signed_sum(expr)?;
        let (run, [tag, magnitude]) = self.signed_leaves(sum)?;
        let bits = u16::try_from(self.word_bytes * 8).ok()?;
        let fits = magnitude.width().is_some_and(|width| width < bits)
            && magnitudes(sum, locals)?
                .into_iter()
                .all(|value| b.fits(b.class(value), Class::Word))
            && matches!(self.signed_result(b, expr, locals), ReturnValue::Value(_));
        if !fits {
            return None;
        }
        let words = |b: &mut Builder, value: &LoweredValue| self.word_of(b, value);
        let word = signed_word(b, sum, locals, &words);
        let sign = b.shift(Class::Word, Direction::Down, word, bits - 1);
        let field = flipped(b, word, sign);
        let values = [b.convert(tag, sign), b.fit_word(magnitude, field)];
        self.signed_words.borrow_mut().insert(values[1], word);
        Some(LoweredValue::Flat {
            leaves: run,
            values: values.into(),
        })
    }

    /// The match `expr` as a sum of two where both are small enough that a
    /// word holds it, and as `otherwise` where one is not.
    pub(super) fn small_signed_sum(
        &self,
        b: &mut Builder,
        expr: barb::ExprId,
        locals: &Locals,
        otherwise: impl FnOnce(&mut Builder) -> ReturnValue<LoweredValue>,
    ) -> Option<LoweredValue> {
        let sum = self.facts.signed_sum(expr)?;
        let (_, [tag, magnitude]) = self.signed_leaves(sum)?;
        let bits = u16::try_from(self.word_bytes * 8).ok()?;
        // Two of these add to less than the largest small natural.
        let limit = 1 << (bits - 2);
        if magnitude != Class::Natural || !adds_two(sum, limit) {
            return None;
        }
        let result = self.signed_result(b, expr, locals);
        let ReturnValue::Value(Carried::Flat(run)) = result else {
            return None;
        };
        let both = self.are_small(b, sum, locals, limit)?;
        let join = self.join(result);
        let results = b.if_(
            both,
            &join,
            |b| {
                let small = Class::fixed(bits - 2);
                let words = |b: &mut Builder, value: &LoweredValue| small_word(b, small, value);
                let word = signed_word(b, sum, locals, &words);
                let sign = b.shift(Class::Word, Direction::Down, word, bits - 1);
                let field = flipped(b, word, sign);
                let field = b.fit_word(Class::fixed(bits - 1), field);
                let values = [b.convert(tag, sign), b.convert(magnitude, field)];
                b.yield_(&values);
            },
            |b| {
                let result = otherwise(b);
                yielded(b, result, &join);
            },
        );
        Some(LoweredValue::of(Carried::Flat(run), &results))
    }

    /// A test of whether each magnitude `sum` reads is below `limit`, where
    /// one is not known to be.
    fn are_small(
        &self,
        b: &mut Builder,
        sum: &barb::SignedSum,
        locals: &Locals,
        limit: u64,
    ) -> Option<ValueId> {
        let small = Class::fixed(u16::try_from(limit.trailing_zeros()).ok()?);
        let mut unproven = magnitudes(sum, locals)?
            .into_iter()
            .filter(|&value| !b.fits(b.class(value), small));
        let is_small = |b: &mut Builder, value| {
            let limit = b.constant(Class::Word, limit);
            self.arithmetic().compare(b, Relation::Less, value, limit)
        };
        let (first, second) = (unproven.next()?, unproven.next());
        let first = is_small(b, first);
        Some(second.map_or(first, |second| b.both(first, |b| is_small(b, second))))
    }

    /// The tag and the magnitude a signed number is held as, for a word
    /// wide enough to add in.
    fn signed_leaves(&self, sum: &barb::SignedSum) -> Option<(barb::Range, [Class; 2])> {
        let Storage::Tagged(run) = self.carries[sum.owner.index()] else {
            return None;
        };
        let leaves = self.leaves[run.range()].try_into().ok()?;
        (self.word_bytes >= LEAST_WORD_BYTES).then_some((run, leaves))
    }

    fn signed_result(
        &self,
        b: &Builder,
        expr: barb::ExprId,
        locals: &Locals,
    ) -> ReturnValue<Carried> {
        let mut carried = locals
            .iter()
            .map(|value| value.as_ref().map(|value| value.carried(b)))
            .collect();
        self.expression_result(expr, &mut carried)
    }

    /// The two's complement word of a natural or a tagged number.
    fn word_of(&self, b: &mut Builder, value: &LoweredValue) -> ValueId {
        match value {
            LoweredValue::One(value) => b.convert(Class::Word, *value),
            LoweredValue::Flat { values, .. } => {
                let (sign, magnitude) = (values[0], values[1]);
                if let Some(&word) = self.signed_words.borrow().get(&magnitude) {
                    return word;
                }
                let magnitude = b.convert(Class::Word, magnitude);
                signed(b, sign, magnitude)
            }
        }
    }
}

/// The magnitude of each factor of `sum`, where each is held as one number
/// or as a tag and one. A type whose constructors hold numbers of different
/// classes has a slot for each.
fn magnitudes(sum: &barb::SignedSum, locals: &Locals) -> Option<Vec<ValueId>> {
    let factors = sum.terms.iter().flat_map(|term| &term.factors);
    factors
        .map(
            |factor| match *locals[factor.0.index()].as_ref()?.values() {
                [magnitude] | [_, magnitude] => Some(magnitude),
                _ => None,
            },
        )
        .collect()
}

/// Whether `sum` is of two terms, each a constant below `limit`, a number or
/// the opposite of one.
fn adds_two(sum: &barb::SignedSum, limit: u64) -> bool {
    sum.terms.len() == 2
        && sum.terms.iter().all(|term| match *term.factors {
            [] => term.coefficient.unsigned_abs() < limit,
            [_] => term.coefficient.unsigned_abs() == 1,
            _ => false,
        })
}

/// The two's complement word of a number whose magnitude is one of `small`.
fn small_word(b: &mut Builder, small: Class, value: &LoweredValue) -> ValueId {
    let (sign, magnitude) = match *value.values() {
        [sign, magnitude] => (Some(sign), magnitude),
        [magnitude] => (None, magnitude),
        _ => unreachable!("a natural or a tagged number"),
    };
    let magnitude = b.fit_word(small, magnitude);
    let magnitude = b.convert(Class::Word, magnitude);
    sign.map_or(magnitude, |sign| signed(b, sign, magnitude))
}

/// `sum` in a word, each factor read by `words`. Terms added come first, so
/// that no negation is computed for one.
fn signed_word(
    b: &mut Builder,
    sum: &barb::SignedSum,
    locals: &Locals,
    words: &impl Fn(&mut Builder, &LoweredValue) -> ValueId,
) -> ValueId {
    let mut total = None;
    let (added, subtracted): (Vec<_>, Vec<_>) =
        sum.terms.iter().partition(|term| term.coefficient > 0);
    for term in added.into_iter().chain(subtracted) {
        let scale = term.coefficient.unsigned_abs();
        let mut product = None;
        for &factor in &term.factors {
            let value = locals[factor.0.index()].as_ref().expect("a carried factor");
            let value = words(b, value);
            product = Some(product.map_or(value, |product| b.binary(Binary::Mul, product, value)));
        }
        let product = match product {
            Some(product) if scale == 1 => product,
            Some(product) => {
                let scale = b.constant(Class::Word, scale);
                b.binary(Binary::Mul, product, scale)
            }
            None => b.constant(Class::Word, scale),
        };
        let op = if term.coefficient > 0 {
            Binary::Add
        } else {
            Binary::Sub
        };
        total = Some(match total {
            None if term.coefficient > 0 => product,
            None => {
                let zero = b.constant(Class::Word, 0);
                b.binary(op, zero, product)
            }
            Some(total) => b.binary(op, total, product),
        });
    }
    total.unwrap_or_else(|| b.constant(Class::Word, 0))
}

/// The word of a number of this sign and `magnitude`, itself a word.
fn signed(b: &mut Builder, sign: ValueId, magnitude: ValueId) -> ValueId {
    if b.known_number(sign) == Some(0) {
        return magnitude;
    }
    let sign = b.convert(Class::Word, sign);
    flipped(b, magnitude, sign)
}

/// Every bit of `word` flipped where `sign` is one.
fn flipped(b: &mut Builder, word: ValueId, sign: ValueId) -> ValueId {
    let zero = b.constant(Class::Word, 0);
    let mask = b.binary(Binary::Sub, zero, sign);
    b.binary(Binary::Xor, word, mask)
}
