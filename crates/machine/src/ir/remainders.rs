//! A remainder computed from the quotient beside it.
//!
//! `at % width` and `at / width` are two divisions on every target here:
//! none hands both results of one division to the program. Where a region
//! computes both of the same two numbers, the remainder is the dividend
//! less the quotient times the divisor, a product and a difference in
//! place of the second division.
//!
//! The quotient is computed where the first of the two stood, so nothing
//! is computed that was not before. Only numbers of one word go, and only
//! for a target that multiplies faster than it divides: a product in
//! software costs what the division did, 29% more cycles on the 6502 for
//! the `walk` probes. Enter through [`remainders`].

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, ValueId};

/// `source` with each remainder that has the quotient of the same numbers
/// in its region computed from that quotient, on a target whose word is
/// `word_bits` wide.
#[must_use]
pub fn remainders(source: &Program, word_bits: u16) -> Program {
    remainders_if_needed(source, word_bits).unwrap_or_else(|| source.clone())
}

pub(crate) fn remainders_if_needed(source: &Program, word_bits: u16) -> Option<Program> {
    plan(source, word_bits).map(|mut pass| rewrite::rebuild(source, &mut pass))
}

pub(super) fn plan(source: &Program, word_bits: u16) -> Option<impl Pass + '_> {
    let pairs = pairs(source, word_bits);
    if pairs.is_empty() {
        return None;
    }
    Some(Remainders {
        pairs,
        quotients: HashMap::default(),
    })
}

/// The quotient of the same numbers in the same region, by remainder.
fn pairs(source: &Program, word_bits: u16) -> HashMap<ValueId, ValueId> {
    let mut pairs = HashMap::default();
    let mut divided = HashMap::default();
    let is_number = |value: ValueId| match source.class(value) {
        Class::Word => true,
        class @ Class::Bounded(_) => class.width().is_some_and(|bits| bits <= word_bits),
        _ => false,
    };
    for (region, _) in source.regions.iter_enumerated() {
        divided.clear();
        for (op, results) in source.walk(region) {
            let Op::Binary { op, left, right } = *op else {
                continue;
            };
            let other = match op {
                Binary::Div => Binary::Mod,
                Binary::Mod => Binary::Div,
                _ => continue,
            };
            if ![left, right, results[0]].into_iter().all(is_number) {
                continue;
            }
            if let Some(&found) = divided.get(&(other, left, right)) {
                let (quotient, remainder) = match op {
                    Binary::Div => (results[0], found),
                    _ => (found, results[0]),
                };
                pairs.entry(remainder).or_insert(quotient);
            }
            divided.entry((op, left, right)).or_insert(results[0]);
        }
    }
    pairs
}

struct Remainders {
    pairs: HashMap<ValueId, ValueId>,
    /// The quotients written where their remainders stood, ahead of where
    /// they were, by what they were.
    quotients: HashMap<ValueId, ValueId>,
}

impl Pass for Remainders {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Binary { op, left, right } = op else {
            return false;
        };
        let source = rebuild.source();
        match op {
            Binary::Div => {
                let Some(&quotient) = self.quotients.get(&results[0]) else {
                    return false;
                };
                rebuild.stands_for(results[0], quotient);
                true
            }
            Binary::Mod => {
                let Some(&was) = self.pairs.get(&results[0]) else {
                    return false;
                };
                let (dividend, divisor) = (rebuild.value(left), rebuild.value(right));
                let quotient = rebuild.standing(was).unwrap_or_else(|| {
                    let quotient = b.binary_at(source.class(was), Binary::Div, dividend, divisor);
                    self.quotients.insert(was, quotient);
                    quotient
                });
                let class = source.class(results[0]);
                let wide = source.class(left);
                let narrow = [source.class(was), source.class(right)];
                let word = source.word();
                let fits = wide.fits(class, word) && narrow.into_iter().all(|c| c.fits(wide, word));
                let remainder = if fits {
                    // At most the dividend, but maybe below its least.
                    let whole = b.binary_at(wide.down_to_zero(), Binary::Mul, quotient, divisor);
                    b.binary_at(class, Binary::Sub, dividend, whole)
                } else {
                    // A word reads each of them, whatever their classes.
                    let whole = b.binary_at(Class::Word, Binary::Mul, quotient, divisor);
                    let remainder = b.binary_at(Class::Word, Binary::Sub, dividend, whole);
                    // The quotient is exact, so the remainder is too, and
                    // its class holds it.
                    b.fit_word(class, remainder)
                };
                rebuild.stands_for(results[0], remainder);
                true
            }
            _ => false,
        }
    }
}
