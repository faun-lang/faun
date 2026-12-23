//! A branch whose arms work out one number two ways, written as the number.
//!
//! A signed integer held in one word is its magnitude or the complement of
//! it, so an operation on two of them asks the sign of each and has an
//! equation for every answer. In a word that wraps, all of them come to the
//! same sum, product or quotient of the two words:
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
//! a branch around it says which number is greater, and the quotient of a
//! number and of its complement are complements, which makes both the
//! quotient rounded down. Where the arms agree, the answer is worked out
//! once, before the branch.

use std::rc::Rc;

use barb::Bounds;
use rustc_hash::FxHashMap as HashMap;

use super::definitions::Definitions;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Direction, Op, Program, RegionId, Relation, ValueId};

/// The most products a sum is followed with.
const MOST_TERMS: usize = 6;

/// The most instructions read of one branch.
const MOST_READ: usize = 200;

/// What a test of a branch and its misprediction cost, in instructions.
const BRANCH: usize = 3;

/// `source` with each answer its branch's arms agree on worked out once, for
/// a target whose word is `word_bits` wide.
#[must_use]
pub(super) fn arm_sums(source: &Program, word_bits: u16) -> Option<Program> {
    let definitions = source.definitions();
    let mut sums: HashMap<ValueId, Agreed> = HashMap::default();
    for (op, results) in source.ops.iter().zip(&source.results) {
        let Op::If {
            then_region,
            else_region,
            ..
        } = *op
        else {
            continue;
        };
        for (at, &result) in source.values(*results).iter().enumerate() {
            let mut reader = Reader::new(source, &definitions, word_bits);
            if !reader.is_word(result) {
                continue;
            }
            if let Some(sum) = reader.answer(op, at)
                && let Some(agreed) = reader.agreed(sum, [then_region, else_region])
            {
                sums.insert(result, agreed);
            }
        }
    }
    if sums.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(source, &mut Agree { sums, word_bits }))
}

/// A factor a sum does not look into.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Factor {
    Value(ValueId),
    /// The first over the second, rounded down, as signed numbers.
    Quotient(Rc<Sum>, u64),
}

/// Products and how many of each, modulo the word: in order, each of its
/// factors in order, and none taken zero times. The empty product is one.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Sum(Vec<(Vec<Factor>, u64)>);

/// What a word of a target holds.
#[derive(Clone, Copy)]
struct Modulus(u64);

impl Modulus {
    fn of(word_bits: u16) -> Self {
        Self(u64::MAX >> (64 - word_bits))
    }

    const fn is_negative(self, number: u64) -> bool {
        number > self.0 / 2
    }

    const fn negated(self, number: u64) -> u64 {
        number.wrapping_neg() & self.0
    }

    fn collected(self, mut terms: Vec<(Vec<Factor>, u64)>) -> Option<Sum> {
        terms.sort();
        let mut sum: Vec<(Vec<Factor>, u64)> = Vec::new();
        for (product, times) in terms {
            match sum.last_mut() {
                Some((last, total)) if *last == product => *total = total.wrapping_add(times),
                _ => sum.push((product, times)),
            }
        }
        for (_, times) in &mut sum {
            *times &= self.0;
        }
        sum.retain(|&(_, times)| times != 0);
        (sum.len() <= MOST_TERMS).then_some(Sum(sum))
    }

    fn number(self, number: u64) -> Sum {
        let number = number & self.0;
        Sum(if number == 0 {
            vec![]
        } else {
            vec![(vec![], number)]
        })
    }

    /// `left` and `right` taken `times`.
    fn plus(self, left: &Sum, right: &Sum, times: u64) -> Option<Sum> {
        let right = right
            .0
            .iter()
            .map(|(product, each)| (product.clone(), each.wrapping_mul(times)));
        self.collected(left.0.iter().cloned().chain(right).collect())
    }

    fn minus(self, left: &Sum, right: &Sum) -> Option<Sum> {
        self.plus(left, right, u64::MAX)
    }

    fn product(self, left: &Sum, right: &Sum) -> Option<Sum> {
        let mut terms = Vec::new();
        for (left, times) in &left.0 {
            for (right, each) in &right.0 {
                let mut product = [left.as_slice(), right].concat();
                product.sort();
                terms.push((product, times.wrapping_mul(*each)));
            }
        }
        self.collected(terms)
    }

    /// One less than the negation of `sum`: every bit of it flipped.
    fn complement(self, sum: &Sum) -> Option<Sum> {
        self.minus(&self.number(u64::MAX), sum)
    }
}

impl Sum {
    fn factor(factor: Factor) -> Self {
        Self(vec![(vec![factor], 1)])
    }

    /// The number it is, where it has no factors.
    fn known(&self) -> Option<u64> {
        match self.0.as_slice() {
            [] => Some(0),
            [(product, number)] if product.is_empty() => Some(*number),
            _ => None,
        }
    }

    fn factors(&self) -> impl Iterator<Item = &Factor> {
        self.0.iter().flat_map(|(product, _)| product)
    }

    fn divides(&self) -> bool {
        self.factors()
            .any(|factor| matches!(factor, Factor::Quotient(..)))
    }
}

/// How far below zero what is divided may be, for each quotient a sum has.
type Reach = HashMap<(Rc<Sum>, u64), u64>;

struct Agreed {
    sum: Sum,
    reach: Reach,
}

struct Reader<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    modulus: Modulus,
    word_bits: u16,
    /// Differences that are not negative, as the branches around say.
    facts: Vec<Sum>,
    reach: Reach,
    /// The instructions still to be read.
    left: usize,
    /// The regions being read, outermost first, and what each has written.
    within: Vec<HashMap<ValueId, Option<Sum>>>,
}

impl<'a> Reader<'a> {
    fn new(source: &'a Program, definitions: &'a Definitions<'a>, word_bits: u16) -> Self {
        Self {
            source,
            definitions,
            modulus: Modulus::of(word_bits),
            word_bits,
            facts: Vec::new(),
            reach: Reach::default(),
            left: MOST_READ,
            within: Vec::new(),
        }
    }

    /// Whether `value` is a number a word holds, whatever it is worked out
    /// from: one of fewer bits is never less than what worked it out.
    fn is_word(&self, value: ValueId) -> bool {
        match self.source.class(value) {
            Class::Word => true,
            class @ Class::Bounded(_) => class.width().is_some_and(|bits| bits <= self.word_bits),
            _ => false,
        }
    }

    /// Whether a sum or difference of two such numbers has a sign bit to
    /// spare.
    fn is_small(&self, value: ValueId) -> bool {
        let class = self.source.class(value);
        matches!(class, Class::Bounded(_))
            && class.width().is_some_and(|bits| bits + 2 <= self.word_bits)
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
        let arm = |reader: &mut Self, region, holds| {
            let known = reader.facts.len();
            if let Some(fact) = found.as_ref().and_then(|found| found.when(holds)) {
                reader.facts.push(fact.clone());
            }
            let sum = reader.arm(region, at);
            reader.facts.truncate(known);
            sum
        };
        let then = arm(self, then_region, true)?;
        let otherwise = arm(self, else_region, false)?;
        let apart = self.modulus.minus(&otherwise, &then)?;
        if apart.0.is_empty() {
            return Some(then);
        }
        // Where the test finds two numbers equal, the other arm's answer is
        // this one's too if they differ by as much.
        if let Some(equal) = found.and_then(|found| found.equal)
            && !otherwise.divides()
            && [1, u64::MAX].into_iter().any(|times| {
                let gap = self.modulus.plus(&apart, &equal, times);
                gap.is_some_and(|gap| gap.0.is_empty())
            })
        {
            return Some(otherwise);
        }
        None
    }

    fn arm(&mut self, region: RegionId, at: usize) -> Option<Sum> {
        let end = self.source.region(region).terminator?;
        if end.exit != Exit::Yield {
            return None;
        }
        let answer = *self.source.values(end.values).get(at)?;
        let written = self.source.walk(region).flat_map(|(_, results)| results);
        self.within
            .push(written.map(|&value| (value, None)).collect());
        let sum = self.sum(answer);
        self.within.pop();
        sum
    }

    /// `value` as a sum of what stands outside the branch being read.
    fn sum(&mut self, value: ValueId) -> Option<Sum> {
        if let Some(number) = self.source.constant_value(value) {
            return Some(self.modulus.number(number));
        }
        let Some(level) = (self.within.iter()).rposition(|region| region.contains_key(&value))
        else {
            return Some(Sum::factor(Factor::Value(value)));
        };
        if let Some(Some(sum)) = self.within[level].get(&value) {
            return Some(sum.clone());
        }
        self.left = self.left.checked_sub(1)?;
        let sum = self.written(value)?;
        // What a branch around says of it holds only within that branch.
        let innermost = self.within.len() - 1;
        if level == innermost {
            self.within[level].insert(value, Some(sum.clone()));
        }
        Some(sum)
    }

    fn written(&mut self, value: ValueId) -> Option<Sum> {
        if !self.is_word(value) {
            return None;
        }
        let modulus = self.modulus;
        let (op, at) = self.definitions.result(value)?;
        match op {
            Op::Convert { value: from } => {
                let whole = self.is_word(from)
                    && (self.source.fitted.contains(&value)
                        || (self.source.class(from)).fits(self.source.class(value), self.word()));
                whole.then(|| self.sum(from)).flatten()
            }
            Op::Binary { op, left, right } => {
                if !self.is_word(left) || !self.is_word(right) {
                    return None;
                }
                match op {
                    Binary::Add => modulus.plus(&self.sum(left)?, &self.sum(right)?, 1),
                    Binary::Sub => modulus.minus(&self.sum(left)?, &self.sum(right)?),
                    Binary::Mul => modulus.product(&self.sum(left)?, &self.sum(right)?),
                    Binary::Monus => self.difference(left, right),
                    Binary::Xor => {
                        let ones = Some(modulus.0);
                        let flipped = if self.source.constant_value(right) == ones {
                            left
                        } else if self.source.constant_value(left) == ones {
                            right
                        } else {
                            return None;
                        };
                        modulus.complement(&self.sum(flipped)?)
                    }
                    Binary::Div => self.quotient(left, self.source.constant_value(right)?),
                    Binary::Mod => {
                        let divisor = self.source.constant_value(right)?;
                        let quotient = self.quotient(left, divisor)?;
                        let whole = modulus.product(&quotient, &modulus.number(divisor))?;
                        modulus.minus(&self.sum(left)?, &whole)
                    }
                    _ => None,
                }
            }
            Op::Shift {
                direction,
                value: from,
                by,
            } if by < self.word_bits && self.is_word(from) => {
                let times = 1 << by;
                match direction {
                    Direction::Up => modulus.product(&self.sum(from)?, &modulus.number(times)),
                    Direction::Down => self.quotient(from, times),
                }
            }
            Op::If { .. } => self.answer(&op, at),
            _ => None,
        }
    }

    fn word(&self) -> super::WordWidth {
        super::WordWidth::new(self.word_bits)
    }

    /// `left` less `right`, stopping at zero, where which of them is greater
    /// is known.
    fn difference(&mut self, left: ValueId, right: ValueId) -> Option<Sum> {
        if !self.is_small(left) || !self.is_small(right) {
            return None;
        }
        let apart = self.modulus.minus(&self.sum(left)?, &self.sum(right)?)?;
        if self.is_positive(&apart) {
            return Some(apart);
        }
        let opposite = self.modulus.minus(&Sum::default(), &apart)?;
        self.is_positive(&opposite).then(Sum::default)
    }

    /// Whether a difference of two small numbers is not below zero.
    fn is_positive(&self, apart: &Sum) -> bool {
        let small = |sum: Option<Sum>| {
            let number = sum.and_then(|sum| sum.known());
            number.is_some_and(|number| number <= self.modulus.0 / 4)
        };
        small(Some(apart.clone()))
            || (self.facts.iter()).any(|fact| small(self.modulus.minus(apart, fact)))
    }

    /// `value` over the constant `divisor`: the quotient of its complement,
    /// complemented, where that is the one less often negated.
    fn quotient(&mut self, value: ValueId, divisor: u64) -> Option<Sum> {
        let Class::Bounded(Bounds {
            high: Some(high), ..
        }) = self.source.class(value)
        else {
            return None;
        };
        if self.modulus.is_negative(high) || !(1..=self.modulus.0 / 4).contains(&divisor) {
            return None;
        }
        let sum = self.sum(value)?;
        if let Some(number) = sum.known() {
            return Some(self.modulus.number(number / divisor));
        }
        let flips = (sum.0.iter())
            .find(|(product, _)| !product.is_empty())
            .is_some_and(|&(_, times)| self.modulus.is_negative(times));
        let (sum, below) = if flips {
            (self.modulus.complement(&sum)?, high.checked_add(1)?)
        } else {
            (sum, 0)
        };
        // What is added to raise it above zero is one more term.
        if sum.0.len() == MOST_TERMS {
            return None;
        }
        let divided = Rc::new(sum);
        let reach = self.reach.entry((divided.clone(), divisor)).or_default();
        *reach = below.max(*reach);
        let quotient = Sum::factor(Factor::Quotient(divided, divisor));
        if flips {
            self.modulus.complement(&quotient)
        } else {
            Some(quotient)
        }
    }

    fn tested(&mut self, condition: ValueId) -> Option<Found> {
        let mut condition = condition;
        let mut inverted = false;
        loop {
            let Op::Compare {
                relation,
                left,
                right,
            } = self.definitions.op(condition)?
            else {
                return None;
            };
            let zero = self.source.constant_value(right) == Some(0);
            let compares = matches!(self.definitions.op(left), Some(Op::Compare { .. }));
            match relation {
                Relation::Equal if zero && compares => {
                    condition = left;
                    inverted = !inverted;
                }
                Relation::Equal => {
                    let mut found = self.equal(left, right, zero)?;
                    if inverted {
                        std::mem::swap(&mut found.held, &mut found.failed);
                        found.equal = None;
                    }
                    return Some(found);
                }
                Relation::Less if self.is_small(left) && self.is_small(right) => {
                    let apart = self.modulus.minus(&self.sum(right)?, &self.sum(left)?)?;
                    let held = self.modulus.minus(&apart, &self.modulus.number(1));
                    let failed = self.modulus.minus(&Sum::default(), &apart);
                    let [held, failed] = if inverted {
                        [failed, held]
                    } else {
                        [held, failed]
                    };
                    return Some(Found {
                        held,
                        failed,
                        equal: None,
                    });
                }
                _ => return None,
            }
        }
    }

    /// What a test of whether two numbers are equal finds. A difference
    /// stopping at zero that is zero says which of its numbers is greater.
    fn equal(&mut self, left: ValueId, right: ValueId, zero: bool) -> Option<Found> {
        if zero
            && let Some(Op::Binary {
                op: Binary::Monus,
                left: greater,
                right: less,
            }) = self.definitions.op(left)
            && self.is_small(greater)
            && self.is_small(less)
        {
            let apart = self.modulus.minus(&self.sum(greater)?, &self.sum(less)?)?;
            return Some(Found {
                held: self.modulus.minus(&Sum::default(), &apart),
                failed: self.modulus.minus(&apart, &self.modulus.number(1)),
                // Known where a branch around says that it does not stop.
                equal: self.sum(left),
            });
        }
        if !self.is_word(left) || !self.is_word(right) {
            return None;
        }
        Some(Found {
            held: None,
            failed: None,
            equal: self.modulus.minus(&self.sum(left)?, &self.sum(right)?),
        })
    }

    /// `sum` as the answer of a branch with `arms`, where it is worked out
    /// from no more instructions than they are.
    fn agreed(&self, sum: Sum, arms: [RegionId; 2]) -> Option<Agreed> {
        let work = |arm| {
            let counted = |op: &&Op| {
                !matches!(
                    op,
                    Op::Constant { .. } | Op::Convert { .. } | Op::If { .. } | Op::Compare { .. }
                )
            };
            self.source.every(arm).filter(counted).count()
        };
        let least = arms.map(work).into_iter().min()?;
        (cost(&sum) <= least + BRANCH).then(|| Agreed {
            sum,
            reach: self.reach.clone(),
        })
    }
}

/// How many instructions work `sum` out.
fn cost(sum: &Sum) -> usize {
    let terms = sum.0.iter().map(|(product, times)| {
        let factors = product.iter().map(|factor| match factor {
            Factor::Value(_) => 1,
            Factor::Quotient(divided, _) => cost(divided) + 3,
        });
        factors.sum::<usize>() + usize::from(!product.is_empty() && *times != 1)
    });
    terms
        .map(|cost| cost.max(1))
        .sum::<usize>()
        .saturating_sub(1)
}

/// What a branch's test says in each arm: a difference that is not negative
/// where it holds and where it fails, and one that is zero where it holds.
struct Found {
    held: Option<Sum>,
    failed: Option<Sum>,
    equal: Option<Sum>,
}

impl Found {
    const fn when(&self, holds: bool) -> Option<&Sum> {
        if holds {
            self.held.as_ref()
        } else {
            self.failed.as_ref()
        }
    }
}

struct Agree {
    sums: HashMap<ValueId, Agreed>,
    word_bits: u16,
}

impl Pass for Agree {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if !matches!(op, Op::If { .. }) || !results.iter().any(|at| self.sums.contains_key(at)) {
            return false;
        }
        let written: Vec<_> = results
            .iter()
            .filter_map(|&result| {
                let agreed = self.sums.remove(&result)?;
                let writer = Writer {
                    rebuild,
                    reach: &agreed.reach,
                    modulus: Modulus::of(self.word_bits),
                };
                let sum = writer.sum(b, &agreed.sum);
                Some((result, b.fit_word(rebuild.source().class(result), sum)))
            })
            .collect();
        // What nothing reads any more goes when this is pruned.
        rebuild.copy(b, op, results, self);
        for (result, sum) in written {
            rebuild.restand(result, Some(sum));
        }
        true
    }
}

struct Writer<'a> {
    rebuild: &'a Rebuild<'a>,
    reach: &'a Reach,
    modulus: Modulus,
}

impl Writer<'_> {
    fn sum(&self, b: &mut Builder, sum: &Sum) -> ValueId {
        // What is taken off goes last, so that there is something to take
        // it from.
        let (taken, added): (Vec<_>, Vec<_>) =
            (sum.0.iter()).partition(|&&(_, times)| self.modulus.is_negative(times));
        let mut total = None;
        for (product, times) in added {
            let term = self.product(b, product, *times);
            total = Some(match total {
                Some(total) => b.binary(Binary::Add, total, term),
                None => term,
            });
        }
        let mut total = total.unwrap_or_else(|| b.constant(Class::Word, 0));
        for (product, times) in taken {
            let term = self.product(b, product, self.modulus.negated(*times));
            total = b.binary(Binary::Sub, total, term);
        }
        total
    }

    fn product(&self, b: &mut Builder, product: &[Factor], times: u64) -> ValueId {
        let mut written = None;
        for factor in product {
            let factor = self.factor(b, factor);
            written = Some(match written {
                Some(written) => b.binary(Binary::Mul, written, factor),
                None => factor,
            });
        }
        match written {
            Some(written) if times == 1 => written,
            Some(written) => {
                let times = b.constant(Class::Word, times);
                b.binary(Binary::Mul, written, times)
            }
            None => b.constant(Class::Word, times),
        }
    }

    fn factor(&self, b: &mut Builder, factor: &Factor) -> ValueId {
        match factor {
            Factor::Value(value) => b.convert(Class::Word, self.rebuild.value(*value)),
            Factor::Quotient(sum, divisor) => {
                // Enough divisors are added to leave nothing negative.
                let below = self.reach[&(sum.clone(), *divisor)];
                let added = below.div_ceil(*divisor);
                let raised = self.modulus.number(added * divisor);
                let raised = (self.modulus.plus(sum, &raised, 1)).expect("one more term");
                let raised = self.sum(b, &raised);
                let divisor = b.constant(Class::Word, *divisor);
                let quotient = b.binary(Binary::Div, raised, divisor);
                let added = b.constant(Class::Word, added);
                b.binary(Binary::Sub, quotient, added)
            }
        }
    }
}
