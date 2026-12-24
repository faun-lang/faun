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
//! all they answer, that is worked out instead of the branch. A magnitude
//! moved down is the word moved down below its sign, as the complement of
//! one is of the other, so arms may agree on such a quotient too.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::sums::Words;
use super::{Binary, Builder, Class, Direction, Op, Program, RegionId, Relation, ValueId};

type Sum = super::sums::Sum<ValueId>;

/// A sum moved down below its sign, by so many bits.
#[derive(Clone)]
struct Quotient {
    sum: Sum,
    by: u16,
}

/// The most instructions read of one branch.
const MOST_READ: usize = 200;

/// `source` with what the arms of a branch agree on worked out without it,
/// for a target whose word is `word_bits` wide.
#[must_use]
pub(super) fn arm_sums(source: &Program, word_bits: u16) -> Option<Program> {
    let definitions = source.definitions();
    let mut sums: HashMap<ValueId, Vec<Quotient>> = HashMap::default();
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
        let mut reader = Reader::new(source, &definitions, word_bits);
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
    let words = Words::of(word_bits);
    Some(rewrite::rebuild(source, &mut Agree { sums, words }))
}

/// Whether `op` does nothing but give a number, so that it may be left out.
pub(super) const fn calculates(op: &Op) -> bool {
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
    words: Words,
    /// What the arms of the branch being read write.
    inside: HashSet<ValueId>,
    /// Differences that are not negative, as the branches around say.
    facts: Vec<Sum>,
    /// The instructions still to be read.
    left: usize,
}

impl<'a> Reader<'a> {
    fn new(source: &'a Program, definitions: &'a Definitions, word_bits: u16) -> Self {
        Self {
            source,
            definitions,
            word_bits,
            words: Words::of(word_bits),
            inside: HashSet::default(),
            facts: Vec::new(),
            left: MOST_READ,
        }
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
    fn answer(&mut self, op: &Op, at: usize) -> Option<Quotient> {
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
        let apart = self.words.minus(&otherwise.sum, &then.sum)?;
        let agree = apart.0.is_empty()
            || found?.zero.is_some_and(|zero| {
                let gaps = [1, u64::MAX].map(|times| self.words.plus(&apart, &zero, times));
                gaps.contains(&Some(Sum::default()))
            });
        (agree && then.by == otherwise.by).then_some(otherwise)
    }

    fn arm(&mut self, region: RegionId, at: usize, fact: Option<Sum>) -> Option<Quotient> {
        let answer = *self.source.yielded(region)?.get(at)?;
        let known = self.facts.len();
        self.facts.extend(fact);
        let read = self.quotient(answer);
        self.facts.truncate(known);
        read
    }

    /// `value` as a sum that is not moved down.
    fn sum(&mut self, value: ValueId) -> Option<Sum> {
        let read = self.quotient(value)?;
        (read.by == 0).then_some(read.sum)
    }

    /// `value` as a sum of what stands outside the branch being read, or as
    /// a quotient of one.
    fn quotient(&mut self, value: ValueId) -> Option<Quotient> {
        let whole = |sum| Quotient { sum, by: 0 };
        if let Some(number) = self.source.constant_value(value) {
            return Some(whole(self.words.number(number)));
        }
        if !self.is_word(value) {
            return None;
        }
        if !self.inside.contains(&value) {
            return Some(whole(Sum::one(value)));
        }
        self.left = self.left.checked_sub(1)?;
        let (op, at) = self.definitions.result(value)?;
        match op {
            Op::Convert { value: from } if self.keeps(from, value) => self.quotient(from),
            // Every bit flipped is one less than the negation.
            Op::Binary {
                op: Binary::Xor,
                left,
                right,
            } if self.source.constant_value(right) == Some(self.words.mask) => {
                let Quotient { sum, by } = self.quotient(left)?;
                let sum = self.words.minus(&self.words.number(u64::MAX), &sum)?;
                Some(Quotient { sum, by })
            }
            Op::Binary { op, left, right } => self.binary(op, left, right).map(whole),
            Op::Shift {
                direction,
                value,
                by,
            } => self.moved(direction, value, by),
            Op::If { .. } => self.answer(&op, at),
            _ => None,
        }
    }

    /// Whether converting `from` to `value` keeps the number it is.
    fn keeps(&self, from: ValueId, value: ValueId) -> bool {
        let [held, class] = [from, value].map(|value| self.source.class(value));
        self.source.fitted.contains(&value) || held.fits(class, self.source.word())
    }

    fn moved(&mut self, direction: Direction, value: ValueId, by: u16) -> Option<Quotient> {
        let sum = self.sum(value)?;
        match direction {
            Direction::Up if by < self.word_bits => {
                let sum = self.words.product(&sum, &self.words.number(1 << by))?;
                Some(Quotient { sum, by: 0 })
            }
            Direction::Down if self.has_spare(value, 1) => Some(Quotient { sum, by }),
            _ => None,
        }
    }

    fn binary(&mut self, op: Binary, left: ValueId, right: ValueId) -> Option<Sum> {
        let spare = self.has_spare(left, 2) && self.has_spare(right, 2);
        let (left, right) = (self.sum(left)?, self.sum(right)?);
        match op {
            Binary::Add => self.words.plus(&left, &right, 1),
            Binary::Sub => self.words.minus(&left, &right),
            Binary::Mul => self.words.product(&left, &right),
            Binary::Monus if spare => self.difference(self.words.minus(&left, &right)?),
            _ => None,
        }
    }

    /// `apart`, or zero where it is below, where the branches around say
    /// which.
    fn difference(&self, apart: Sum) -> Option<Sum> {
        if self.is_positive(&apart) {
            return Some(apart);
        }
        let opposite = self.words.minus(&Sum::default(), &apart)?;
        self.is_positive(&opposite).then(Sum::default)
    }

    /// Whether a difference of two numbers with bits to spare is not below
    /// zero.
    fn is_positive(&self, apart: &Sum) -> bool {
        let small = |sum: Option<Sum>| {
            let number = sum.and_then(|sum| sum.known());
            number.is_some_and(|number| number <= self.words.mask / 4)
        };
        small(Some(apart.clone()))
            || (self.facts.iter()).any(|fact| small(self.words.minus(apart, fact)))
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
                    zero: numbers.and_then(|(left, right)| self.words.minus(&left, &right)),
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
        let Some(apart) = numbers.and_then(|(more, less)| self.words.minus(&more, &less)) else {
            return [None, None];
        };
        let above = self.words.minus(&apart, &self.words.number(1));
        [above, self.words.minus(&Sum::default(), &apart)]
    }
}

struct Agree {
    /// What each branch answers, by the first of its results.
    sums: HashMap<ValueId, Vec<Quotient>>,
    words: Words,
}

impl Pass for Agree {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, _: Op, results: &[ValueId]) -> bool {
        let Some(sums) = results.first().and_then(|first| self.sums.remove(first)) else {
            return false;
        };
        for (&result, Quotient { sum, by }) in results.iter().zip(sums) {
            let mut sum = self.words.written(b, &sum, |b, value| {
                b.convert(Class::Word, rebuild.value(value))
            });
            if by > 0 {
                // With half of all a word holds added, none is below zero.
                let half = self.words.mask / 2 + 1;
                let [more, less] = [half, half >> by].map(|half| b.constant(Class::Word, half));
                sum = b.binary(Binary::Add, sum, more);
                sum = b.shift(Class::Word, Direction::Down, sum, by);
                sum = b.binary(Binary::Sub, sum, less);
            }
            rebuild.stands_for(result, b.fit_word(rebuild.source().class(result), sum));
        }
        true
    }
}
