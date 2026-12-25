//! Sums of products, calculated modulo the target's word. They are used to
//! test whether the arms of a branch compute the same number.

use super::{Binary, Builder, Class, ValueId};

/// A sum with more products than this isn't followed any further.
const MOST_TERMS: usize = 6;

/// Products of factors `A`, each with the number of times it is added, modulo
/// the word.
///
/// The products are sorted, and so are the factors in each. No product has the
/// number zero. The product without factors is one.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct Sum<A>(pub(super) Vec<(Vec<A>, u64)>);

impl<A> Default for Sum<A> {
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<A> Sum<A> {
    pub(super) fn one(factor: A) -> Self {
        Self(vec![(vec![factor], 1)])
    }

    /// Returns the value of the sum if it is a constant.
    pub(super) const fn known(&self) -> Option<u64> {
        match self.0.as_slice() {
            [] => Some(0),
            [(product, number)] if product.is_empty() => Some(*number),
            _ => None,
        }
    }
}

/// Arithmetic that wraps at the size of a word.
#[derive(Clone, Copy)]
pub(super) struct Words {
    pub(super) mask: u64,
}

impl Words {
    pub(super) const fn of(word_bits: u16) -> Self {
        Self {
            mask: u64::MAX >> (64 - word_bits),
        }
    }

    fn collected<A: Ord>(self, mut terms: Vec<(Vec<A>, u64)>) -> Option<Sum<A>> {
        terms.sort();
        terms.dedup_by(|(product, times), (last, total)| {
            let same = product == last;
            if same {
                *total = total.wrapping_add(*times);
            }
            same
        });
        for (_, times) in &mut terms {
            *times &= self.mask;
        }
        terms.retain(|&(_, times)| times != 0);
        (terms.len() <= MOST_TERMS).then_some(Sum(terms))
    }

    pub(super) fn number<A: Ord>(self, number: u64) -> Sum<A> {
        self.collected(vec![(vec![], number)]).unwrap_or_default()
    }

    pub(super) fn product<A: Copy + Ord>(self, left: &Sum<A>, right: &Sum<A>) -> Option<Sum<A>> {
        let terms = left.0.iter().flat_map(|(left, times)| {
            right.0.iter().map(move |(right, each)| {
                let mut product = [left.as_slice(), right].concat();
                product.sort();
                (product, times.wrapping_mul(*each))
            })
        });
        self.collected(terms.collect())
    }

    /// Returns `left + right * times`.
    pub(super) fn plus<A: Copy + Ord>(
        self,
        left: &Sum<A>,
        right: &Sum<A>,
        times: u64,
    ) -> Option<Sum<A>> {
        let right = right.0.iter();
        let right = right.map(|(product, each)| (product.clone(), each.wrapping_mul(times)));
        self.collected(left.0.iter().cloned().chain(right).collect())
    }

    pub(super) fn minus<A: Copy + Ord>(self, left: &Sum<A>, right: &Sum<A>) -> Option<Sum<A>> {
        self.plus(left, right, u64::MAX)
    }

    /// Writes instructions that compute `sum`, where `word` gives the value of
    /// each factor. Products are subtracted last, after there is something to
    /// subtract them from.
    pub(super) fn written<A: Copy>(
        self,
        b: &mut Builder,
        sum: &Sum<A>,
        mut word: impl FnMut(&mut Builder, A) -> ValueId,
    ) -> ValueId {
        let (taken, added): (Vec<_>, Vec<_>) =
            sum.0.iter().partition(|&&(_, times)| times > self.mask / 2);
        let mut total = None;
        for (product, times) in added {
            let term = product_of(b, product, *times, &mut word);
            total = Some(total.map_or(term, |total| b.binary(Binary::Add, total, term)));
        }
        let mut total = total.unwrap_or_else(|| b.constant(Class::Word, 0));
        for (product, times) in taken {
            let times = times.wrapping_neg() & self.mask;
            let term = product_of(b, product, times, &mut word);
            total = b.binary(Binary::Sub, total, term);
        }
        total
    }
}

fn product_of<A: Copy>(
    b: &mut Builder,
    product: &[A],
    times: u64,
    word: &mut impl FnMut(&mut Builder, A) -> ValueId,
) -> ValueId {
    let mut factors: Vec<_> = product.iter().map(|&factor| word(b, factor)).collect();
    if times != 1 || factors.is_empty() {
        factors.push(b.constant(Class::Word, times));
    }
    let first = factors.remove(0);
    (factors.into_iter()).fold(first, |product, factor| {
        b.binary(Binary::Mul, product, factor)
    })
}
