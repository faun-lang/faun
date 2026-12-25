//! Computes a remainder from the quotient of the same numbers. Enter through
//! [`remainders`].
//!
//! `at % width` and `at / width` would be two divisions, because no target here
//! returns both results of one division to the program. If a region computes
//! both, the remainder becomes `at - at / width * width`, which replaces the
//! second division with a product and a subtraction.
//!
//! The quotient is computed at the first of the two, so no path computes more
//! than before. This only applies to numbers of one word, and only to targets
//! that multiply faster than they divide. A product in software costs as much
//! as the division. On the 6502, the `walk` probes took 29% more cycles.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, ValueId};

/// Rewrites each remainder whose quotient is computed in the same region.
/// `word_bits` is the width of the target's word.
#[must_use]
pub fn remainders(source: &Program, word_bits: u16) -> Program {
    remainders_if_needed(source, word_bits).unwrap_or_else(|| source.clone())
}

pub(crate) fn remainders_if_needed(source: &Program, word_bits: u16) -> Option<Program> {
    let pairs = pairs(source, word_bits);
    if pairs.is_empty() {
        return None;
    }
    let mut pass = Remainders {
        pairs,
        quotients: HashMap::default(),
    };
    Some(rewrite::rebuild(source, &mut pass))
}

/// Returns the quotient to use for each remainder.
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
    /// Quotients that were emitted early, where the remainder was, by their
    /// value in the source.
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
                    // The product is at most the dividend, but it can be below
                    // the lower bound of the dividend's class.
                    let whole = b.binary_at(wide.down_to_zero(), Binary::Mul, quotient, divisor);
                    b.binary_at(class, Binary::Sub, dividend, whole)
                } else {
                    // All three numbers fit a word, whatever their classes.
                    let whole = b.binary_at(Class::Word, Binary::Mul, quotient, divisor);
                    let remainder = b.binary_at(Class::Word, Binary::Sub, dividend, whole);
                    // The quotient is exact, so this is the remainder and fits
                    // its class.
                    b.fit_word(class, remainder)
                };
                rebuild.stands_for(results[0], remainder);
                true
            }
            _ => false,
        }
    }
}
