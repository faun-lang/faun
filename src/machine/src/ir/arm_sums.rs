//! A branch whose arms work out one number two ways, written as the number.
//!
//! A signed integer held in one word is its magnitude or the complement of
//! it, so an operation on two of them asks the sign of each and has an
//! equation for every answer. In a word that wraps, all of them come to the
//! same sum or product of the two words:
//!
//! ```text
//! if x is positive then            if x is positive then x + y
//!   if y is positive then x + y    else ...
//!   else                       =>
//!     n = !y + 1                   every arm: x + y
//!     if x < n then !(n - x - 1)
//!     else x - n
//! else ...
//! ```
//!
//! Each arm's answer is read as a sum of products of what stands outside
//! the branch, modulo the word. A difference stopping at zero is one where
//! a branch around it says which number is greater. Where the arms agree on
//! all they answer, that is worked out instead of the branch.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Direction, Op, Program, RegionId, Relation, ValueId};

/// The most products a sum is followed with.
const MOST_TERMS: usize = 6;

/// The most instructions read of one branch.
const MOST_READ: usize = 200;

/// `source` with what the arms of a branch agree on worked out without it,
/// for a target whose word is `word_bits` wide.
#[must_use]
pub(super) fn arm_sums(source: &Program, word_bits: u16) -> Option<Program> {
    let definitions = source.definitions();
    let mut sums: HashMap<ValueId, Vec<Sum>> = HashMap::default();
    for (op, results) in source.ops.iter().zip(&source.results) {
        let Op::If {
            then_region,
            else_region,
            ..
        } = *op
        else {
            continue;
        };
        let results = source.values(*results);
        let mut reader = Reader {
            source,
            definitions: &definitions,
            word_bits,
            mask: u64::MAX >> (64 - word_bits),
            inside: HashSet::default(),
            facts: Vec::new(),
            left: MOST_READ,
        };
        if results.is_empty() || !results.iter().all(|&result| reader.is_word(result)) {
            continue;
        }
        let only_calculates = [then_region, else_region].into_iter().all(|arm| {
            source.walk_within(arm).all(|(op, results)| {
                reader.inside.extend(results);
                calculates(op)
            })
        });
        if only_calculates
            && let Some(answers) = (0..results.len()).map(|at| reader.answer(op, at)).collect()
        {
            sums.insert(results[0], answers);
        }
    }
    if sums.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(source, &mut Agree { sums, word_bits }))
}

/// Whether `op` does nothing but give a number, so that it may be left out.
const fn calculates(op: &Op) -> bool {
    matches!(
        op,
        Op::Constant { .. }
            | Op::Convert { .. }
            | Op::Binary { .. }
            | Op::Shift { .. }
            | Op::Compare { .. }
            | Op::If { .. }
    )
}

/// Products of values and how many of each, modulo the word: in order, each
/// product's values in order, and none taken zero times. The empty product
/// is one.
#[derive(Clone, Default, PartialEq, Eq)]
struct Sum(Vec<(Vec<ValueId>, u64)>);

impl Sum {
    /// The number it is, where it has no values.
    const fn known(&self) -> Option<u64> {
        match self.0.as_slice() {
            [] => Some(0),
            [(product, number)] if product.is_empty() => Some(*number),
            _ => None,
        }
    }
}

/// What a branch's test says in each arm: a difference that is not negative
/// where it holds and where it fails, and one that is zero where it holds.
struct Found {
    /// Where it fails, and where it holds.
    positive: [Option<Sum>; 2],
    zero: Option<Sum>,
}

struct Reader<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    word_bits: u16,
    mask: u64,
    /// What the arms of the branch being read write.
    inside: HashSet<ValueId>,
    /// Differences that are not negative, as the branches around say.
    facts: Vec<Sum>,
    /// The instructions still to be read.
    left: usize,
}

impl Reader<'_> {
    fn collected(&self, mut terms: Vec<(Vec<ValueId>, u64)>) -> Option<Sum> {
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

    fn number(&self, number: u64) -> Sum {
        self.collected(vec![(vec![], number)]).unwrap_or_default()
    }

    fn product(&self, left: &Sum, right: &Sum) -> Option<Sum> {
        let terms = left.0.iter().flat_map(|(left, times)| {
            right.0.iter().map(move |(right, each)| {
                let mut product = [left.as_slice(), right].concat();
                product.sort();
                (product, times.wrapping_mul(*each))
            })
        });
        self.collected(terms.collect())
    }

    /// `left`, and `right` taken `times`.
    fn plus(&self, left: &Sum, right: &Sum, times: u64) -> Option<Sum> {
        let right = right.0.iter();
        let right = right.map(|(product, each)| (product.clone(), each.wrapping_mul(times)));
        self.collected(left.0.iter().cloned().chain(right).collect())
    }

    fn minus(&self, left: &Sum, right: &Sum) -> Option<Sum> {
        self.plus(left, right, u64::MAX)
    }

    /// Whether `value` is a number a word holds.
    fn is_word(&self, value: ValueId) -> bool {
        matches!(self.source.class(value), Class::Word) || self.has_spare(value, 0)
    }

    /// Whether `value` is a number of at least `spare` bits fewer than a
    /// word: of two, and the difference of two such numbers has a sign.
    fn has_spare(&self, value: ValueId, spare: u16) -> bool {
        let class = self.source.class(value);
        matches!(class, Class::Bounded(_))
            && class
                .width()
                .is_some_and(|bits| bits + spare <= self.word_bits)
    }

    /// What the branch `op` answers at `at`, where both arms do and agree.
    fn answer(&mut self, op: &Op, at: usize) -> Option<Sum> {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        else {
            return None;
        };
        let found = self.tested(condition);
        let then = self.arm(then_region, at, found.as_ref()?.positive[1].clone())?;
        let otherwise = self.arm(else_region, at, found.as_ref()?.positive[0].clone())?;
        // Where the test finds two numbers equal, the other arm's answer is
        // this one's too if they differ by as much.
        let apart = self.minus(&otherwise, &then)?;
        let agree = apart.0.is_empty()
            || found?.zero.is_some_and(|zero| {
                let gaps = [1, u64::MAX].map(|times| self.plus(&apart, &zero, times));
                gaps.contains(&Some(Sum::default()))
            });
        agree.then_some(otherwise)
    }

    fn arm(&mut self, region: RegionId, at: usize, fact: Option<Sum>) -> Option<Sum> {
        let answer = *self.source.yielded(region)?.get(at)?;
        let known = self.facts.len();
        self.facts.extend(fact);
        let sum = self.sum(answer);
        self.facts.truncate(known);
        sum
    }

    /// `value` as a sum of what stands outside the branch being read.
    fn sum(&mut self, value: ValueId) -> Option<Sum> {
        if let Some(number) = self.source.constant_value(value) {
            return Some(self.number(number));
        }
        if !self.is_word(value) {
            return None;
        }
        if !self.inside.contains(&value) {
            return Some(Sum(vec![(vec![value], 1)]));
        }
        self.left = self.left.checked_sub(1)?;
        let (op, at) = self.definitions.result(value)?;
        match op {
            Op::Convert { value: from } => {
                let [held, class] = [from, value].map(|value| self.source.class(value));
                let whole =
                    self.source.fitted.contains(&value) || held.fits(class, self.source.word());
                whole.then(|| self.sum(from)).flatten()
            }
            Op::Binary { op, left, right } => self.binary(op, left, right),
            Op::Shift {
                direction: Direction::Up,
                value,
                by,
            } if by < self.word_bits => {
                let sum = self.sum(value)?;
                self.product(&sum, &self.number(1 << by))
            }
            Op::If { .. } => self.answer(&op, at),
            _ => None,
        }
    }

    fn binary(&mut self, op: Binary, left: ValueId, right: ValueId) -> Option<Sum> {
        let spare = self.has_spare(left, 2) && self.has_spare(right, 2);
        let (left, right) = (self.sum(left)?, self.sum(right)?);
        match op {
            Binary::Add => self.plus(&left, &right, 1),
            Binary::Sub => self.minus(&left, &right),
            Binary::Mul => self.product(&left, &right),
            Binary::Monus if spare => self.difference(self.minus(&left, &right)?),
            // Every bit flipped is one less than the negation.
            Binary::Xor if right.known() == Some(self.mask) => self.minus(&right, &left),
            _ => None,
        }
    }

    /// `apart`, or zero where it is below, where the branches around say
    /// which.
    fn difference(&self, apart: Sum) -> Option<Sum> {
        if self.is_positive(&apart) {
            return Some(apart);
        }
        let opposite = self.minus(&Sum::default(), &apart)?;
        self.is_positive(&opposite).then(Sum::default)
    }

    /// Whether a difference of two numbers with bits to spare is not below
    /// zero.
    fn is_positive(&self, apart: &Sum) -> bool {
        let small = |sum: Option<Sum>| {
            let number = sum.and_then(|sum| sum.known());
            number.is_some_and(|number| number <= self.mask / 4)
        };
        small(Some(apart.clone())) || (self.facts.iter()).any(|fact| small(self.minus(apart, fact)))
    }

    fn tested(&mut self, condition: ValueId) -> Option<Found> {
        let Op::Compare {
            relation,
            left,
            right,
        } = self.definitions.op(condition)?
        else {
            return None;
        };
        match (relation, self.definitions.op(left)) {
            (Relation::Less, _) => {
                let [above, not_above] = self.order(right, left);
                Some(Found {
                    positive: [not_above, above],
                    zero: None,
                })
            }
            // A difference stopping at zero that is zero says which of its
            // numbers is greater.
            (
                Relation::Equal,
                Some(Op::Binary {
                    op: Binary::Monus,
                    left: more,
                    right: less,
                }),
            ) if self.source.constant_value(right) == Some(0) => Some(Found {
                positive: self.order(more, less),
                zero: self.sum(left),
            }),
            (Relation::Equal, _) => {
                let numbers = self.sum(left).zip(self.sum(right));
                Some(Found {
                    positive: [None, None],
                    zero: numbers.and_then(|(left, right)| self.minus(&left, &right)),
                })
            }
            _ => None,
        }
    }

    /// What is not negative where `more` is above `less`, and where it is
    /// not: known where both have the bits to spare that give their
    /// difference a sign.
    fn order(&mut self, more: ValueId, less: ValueId) -> [Option<Sum>; 2] {
        if !(self.has_spare(more, 2) && self.has_spare(less, 2)) {
            return [None, None];
        }
        let numbers = self.sum(more).zip(self.sum(less));
        let Some(apart) = numbers.and_then(|(more, less)| self.minus(&more, &less)) else {
            return [None, None];
        };
        let above = self.minus(&apart, &self.number(1));
        [above, self.minus(&Sum::default(), &apart)]
    }
}

struct Agree {
    /// What each branch answers, by the first of its results.
    sums: HashMap<ValueId, Vec<Sum>>,
    word_bits: u16,
}

impl Pass for Agree {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _: Op, results: &[ValueId]) -> bool {
        let Some(sums) = results.first().and_then(|first| self.sums.remove(first)) else {
            return false;
        };
        for (&result, sum) in results.iter().zip(sums) {
            let sum = self.written(rebuild, b, &sum);
            rebuild.stands_for(result, b.fit_word(rebuild.source().class(result), sum));
        }
        true
    }
}

impl Agree {
    /// What is taken off goes last, so that there is something to take it
    /// from.
    fn written(&self, rebuild: &Rebuild<'_>, b: &mut Builder, sum: &Sum) -> ValueId {
        let mask = u64::MAX >> (64 - self.word_bits);
        let (taken, added): (Vec<_>, Vec<_>) =
            sum.0.iter().partition(|&&(_, times)| times > mask / 2);
        let mut total = None;
        for (product, times) in added {
            let term = product_of(rebuild, b, product, *times);
            total = Some(total.map_or(term, |total| b.binary(Binary::Add, total, term)));
        }
        let mut total = total.unwrap_or_else(|| b.constant(Class::Word, 0));
        for (product, times) in taken {
            let term = product_of(rebuild, b, product, times.wrapping_neg() & mask);
            total = b.binary(Binary::Sub, total, term);
        }
        total
    }
}

fn product_of(rebuild: &Rebuild<'_>, b: &mut Builder, product: &[ValueId], times: u64) -> ValueId {
    let mut factors: Vec<_> = (product.iter())
        .map(|&value| b.convert(Class::Word, rebuild.value(value)))
        .collect();
    if times != 1 || factors.is_empty() {
        factors.push(b.constant(Class::Word, times));
    }
    let first = factors.remove(0);
    (factors.into_iter()).fold(first, |product, factor| {
        b.binary(Binary::Mul, product, factor)
    })
}
