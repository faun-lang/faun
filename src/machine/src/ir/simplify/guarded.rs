//! A comparison an enclosing branch has already answered.
//!
//! Lowering a guard asks `at < len` to choose an arm, and an operation in
//! that arm, written once for every caller, asks again whether `at` is
//! within `len` before it reads or writes there. In the arm the guard
//! chose, the result is known: a value is what it is wherever it is read,
//! so what a branch found of two values holds everywhere under it, a loop
//! iterating under it included.
//!
//! So each comparison is answered where a branch it sits under compared
//! the same two values: `a < b` holding says `a < b`, and that `b < a` and
//! `a == b` do not; `a < b` failing says it fails; `a == b` holding says
//! both orders fail; and `a == b` failing says it fails. A branch whose
//! condition is answered so is the arm it takes, and what that arm only
//! forwards, evaluated before the branch, is what the branch returns.
//!
//! The same for a difference that stops at zero: where a branch above
//! it found what is taken off no more than what it is taken from -- `a <
//! b` failing, or `b < a` holding, or `a < c` failing for a number `c` at
//! least what is taken off -- it never stops, and is a plain difference.
//!
//! A bound found of a sum of a value and a number bounds every smaller sum
//! of the same value: where `len < at + 4` failed, `at + 1 < len` holds
//! and a suffix from `at + 3` is not empty, so reading four bytes from a
//! window checked once tests none of them again. A test of two conditions,
//! `at < end & at + 4 <= len`, is lowered to a branch answering a branch;
//! where only one path through them answers what the arm was chosen by,
//! the conditions along it are found too.
//!
//! A bound found of a sum of two values bounds a sum of one of them and a
//! value found no more than the other: where `at + n < len` and `from < at`
//! hold, `from + n < len` does.
//!
//! Two calculations of one number are one value here, where the first has
//! always run by the second: a guard of `at + n < len` and a read at `at +
//! n` each work the sum out.

use rustc_hash::FxHashMap as HashMap;

use super::super::{Binary, Class, Op, Program, RegionId, Relation, ValueId, model::Comparison};
use super::Wrote;
use barb::Bounds;

/// The most numbers past the first a class can be for [`Walk::only`] to
/// rule each out.
const FEW: u64 = 16;

/// How deep [`Walk::chosen`] follows branches answering branches.
const DEPTH: usize = 4;

/// Whether some path through branches answers a value as asked.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Path {
    /// None does.
    Never,
    /// Some does, and the conditions recorded are those it must take.
    Taken,
    /// Some may, by conditions not followed.
    Unknown,
}

/// What one branch found: that `relation` of `left` and `right` holds, or
/// fails.
#[derive(Clone, Copy)]
struct Found {
    relation: Relation,
    left: ValueId,
    right: ValueId,
    holds: bool,
}

/// A calculation of one width, by the operands it reads.
type Calculation = (Class, Binary, ValueId, ValueId);

/// What the branches above each comparison answered of it, by the value it
/// writes.
pub(super) fn implied(program: &Program, wrote: &Wrote<'_>) -> Vec<Option<u64>> {
    let mut walk = Walk {
        program,
        wrote,
        branch_returns: vec![None; program.values_count()],
        constants: vec![None; program.values_count()],
        same: (0..program.values_count()).map(ValueId::at).collect(),
        narrowed: vec![None; program.values_count()],
        comparisons: vec![None; program.values_count()],
        found: Vec::new(),
        calculated: HashMap::default(),
        entered: Vec::new(),
    };
    for function in program.functions() {
        if let Some(body) = function.body() {
            walk.region(body);
        }
    }
    walk.branch_returns
}

struct Walk<'a> {
    program: &'a Program,
    wrote: &'a Wrote<'a>,
    branch_returns: Vec<Option<u64>>,
    /// The number each value is, where it is written as one.
    constants: Vec<Option<u64>>,
    /// What each value is known to be the same as: a branch's answer where
    /// the arm it takes only forwards what was there before it, and a
    /// calculation made before.
    same: Vec<ValueId>,
    /// The value each one is the low bits of, where those are fewer than
    /// its source's: never more than that source.
    narrowed: Vec<Option<ValueId>>,
    comparisons: Vec<Option<Comparison>>,
    /// What the branches enclosing the walk found.
    found: Vec<Found>,
    /// What each calculation in the region walked and those around it
    /// wrote. One in an arm left says nothing after: the class it was
    /// written at can hold only in that arm.
    calculated: HashMap<Calculation, ValueId>,
    /// The keys of `calculated`, in the order they were added.
    entered: Vec<Calculation>,
}

impl Walk<'_> {
    fn region(&mut self, region: RegionId) {
        let program = self.program;
        let depth = self.entered.len();
        for (op, results) in program.walk(region) {
            match *op {
                Op::Compare {
                    relation: relation @ (Relation::Less | Relation::Equal),
                    left,
                    right,
                } => self.compare(relation, left, right, results[0]),
                Op::Constant { value } => self.constants[results[0].index()] = Some(value),
                Op::Convert { value } if self.keeps(value, results[0]) => {
                    self.same[results[0].index()] = self.same[value.index()];
                    self.constants[results[0].index()] = self.constants[value.index()];
                }
                Op::Convert { value } => self.narrow(value, results[0]),
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => self.branch(condition, [then_region, else_region], results),
                Op::Loop { body, .. } => self.region(body),
                Op::Binary { op, left, right } => self.calculate(op, left, right, results[0]),
                _ => {}
            }
        }
        for key in self.entered.drain(depth..) {
            self.calculated.remove(&key);
        }
    }

    /// Note `result` as what an equal calculation before it wrote, if there
    /// is one.
    fn calculate(&mut self, op: Binary, left: ValueId, right: ValueId, result: ValueId) {
        let class = self.program.class(result);
        if !matches!(class, Class::Word | Class::Bounded(_)) {
            return;
        }
        let [left, right] = [left, right].map(|value| self.same[value.index()]);
        let key = (class.whole_width(), op, left, right);
        if let Some(&before) = self.calculated.get(&key) {
            self.same[result.index()] = before;
        } else {
            self.calculated.insert(key, result);
            self.entered.push(key);
        }
    }

    /// Note a comparison, and answer it where a branch above has.
    fn compare(&mut self, relation: Relation, left: ValueId, right: ValueId, result: ValueId) {
        let (left, right) = (self.same[left.index()], self.same[right.index()]);
        self.comparisons[result.index()] = Some(Comparison {
            relation,
            left,
            right,
        });
        self.branch_returns[result.index()] = self
            .answer(relation, left, right)
            .or_else(|| (relation == Relation::Equal).then(|| self.only(left, right))?);
    }

    fn record(
        &mut self,
        Comparison {
            relation,
            left,
            right,
        }: Comparison,
        holds: bool,
    ) {
        self.found.push(Found {
            relation,
            left,
            right,
            holds,
        });
        if relation == Relation::Equal
            && let Some(number) = self.constants[right.index()]
        {
            self.record_chosen(left, number, holds);
        }
        // A nonempty suffix proves its starting index is in bounds.
        if !holds
            && relation == Relation::Equal
            && self.constants[right.index()] == Some(0)
            && let Some(Op::Binary {
                op: Binary::Monus,
                left: len,
                right: at,
            }) = self.wrote.op(left)
        {
            self.found.push(Found {
                relation: Relation::Less,
                left: self.same[at.index()],
                right: self.same[len.index()],
                holds: true,
            });
        }
    }

    fn branch(&mut self, condition: ValueId, arms: [RegionId; 2], results: &[ValueId]) {
        let compared = self.comparisons[condition.index()];
        for (arm, holds) in arms.into_iter().zip([true, false]) {
            let depth = self.found.len();
            if let Some(comparison) = compared {
                self.record(comparison, holds);
            }
            self.region(arm);
            self.found.truncate(depth);
        }
        // A branch answered already is the arm it takes, and where that arm
        // writes nothing and forwards what was there, so is what it branch_returns.
        let Some(answer) = self.branch_returns[condition.index()] else {
            return;
        };
        let arm = arms[usize::from(answer == 0)];
        let Some(yielded) = self.program.yielded(arm) else {
            return;
        };
        if !self.program.ops(arm).is_empty() || yielded.len() != results.len() {
            return;
        }
        for (&result, &value) in results.iter().zip(yielded) {
            if self.fits(value, result) {
                self.same[result.index()] = self.same[value.index()];
            }
        }
    }

    /// Whether a branch enclosing the walk found `left` no less than
    /// `right`.
    fn fits(&self, value: ValueId, result: ValueId) -> bool {
        let class = self.program.class(result);
        self.program.class(value).fits(class, self.program.word())
    }

    /// Whether `result`, converted from `value`, is the same number: a
    /// conversion keeps the low bits its class holds, so it is where those
    /// are every bit the converted class holds. An address read as a word
    /// is the same bits.
    fn keeps(&self, value: ValueId, result: ValueId) -> bool {
        let word = self.program.word().bits();
        let bits = |class: Class| match class {
            Class::Word | Class::Address => Some(word),
            Class::Bounded(_) => class.width(),
            Class::Natural | Class::Cell(_) | Class::Buffer(_) | Class::Frame(_) => None,
        };
        let (from, to) = (self.program.class(value), self.program.class(result));
        to == Class::Natural
            || bits(from).zip(bits(to)).is_some_and(|(from, to)| {
                from <= to
                    || self
                        .most(value)
                        .is_some_and(|most| most.checked_shr(to.into()).unwrap_or(0) == 0)
            })
    }

    /// The most `value` can be where the branches above found it, or it and
    /// a number more, no more than a value whose class has a bound.
    fn most(&self, value: ValueId) -> Option<u64> {
        let value = self.same[value.index()];
        self.found
            .iter()
            .filter_map(|found| {
                let (less, big, by) = match (found.relation, found.holds) {
                    (Relation::Less, true) => (found.left, found.right, 1),
                    (Relation::Less, false) => (found.right, found.left, 0),
                    _ => return None,
                };
                let (base, more) = self.offset(less);
                let Class::Bounded(Bounds { high, .. }) = self.program.class(big) else {
                    return None;
                };
                (base == value).then(|| high?.checked_sub(more)?.checked_sub(by))?
            })
            .min()
    }

    /// Note `result` as the low bits of `value`, where both are numbers.
    fn narrow(&mut self, value: ValueId, result: ValueId) {
        let number = |class| matches!(class, Class::Word | Class::Bounded(_));
        if number(self.program.class(value)) && number(self.program.class(result)) {
            self.narrowed[result.index()] = Some(self.same[value.index()]);
        }
    }

    /// Whether `value` is no more than `big`: it is `big`, or `big`'s low
    /// bits.
    fn below(&self, value: ValueId, big: ValueId) -> bool {
        value == big || self.narrowed[value.index()] == Some(big)
    }

    /// What the branches above say of `relation` of `left` and `right`
    /// through sums of one value and a number: where `len < at + 4` failed,
    /// `at + 1 < len` holds, and a suffix from `at + 3` is not empty.
    fn ordered(&self, relation: Relation, left: ValueId, right: ValueId) -> Option<bool> {
        match relation {
            Relation::Less if self.at_least(right, left, 1) => Some(true),
            Relation::Less if self.at_least(left, right, 0) => Some(false),
            Relation::Equal if self.constants[right.index()] == Some(0) => {
                let Some(Op::Binary {
                    op: Binary::Monus,
                    left: len,
                    right: at,
                }) = self.wrote.op(left)
                else {
                    return None;
                };
                let (len, at) = (self.same[len.index()], self.same[at.index()]);
                self.at_least(len, at, 1).then_some(false)
            }
            _ => None,
        }
    }

    /// Whether `big` is at least `small` and `by` more: `small` is `big`
    /// less a number, or a branch above found it so, where each found bound
    /// and `small` are sums of one value and a number, or of one value and
    /// two others so ordered, exact at their classes.
    fn at_least(&self, big: ValueId, small: ValueId, by: u64) -> bool {
        self.at_least_offset(big, small, by)
            || self.bounds(big).any(|(bound, more)| {
                self.sums(bound).into_iter().flatten().any(|(rest, added)| {
                    self.sums(small).into_iter().flatten().any(|(less, other)| {
                        added == other && self.at_least_offset(rest, less, by.saturating_sub(more))
                    })
                })
            })
    }

    fn at_least_offset(&self, big: ValueId, small: ValueId, by: u64) -> bool {
        if self.takes_off(small, big, by) {
            return true;
        }
        let (base, offset) = self.offset(small);
        let Some(wanted) = offset.checked_add(by) else {
            return false;
        };
        self.bounds(big).any(|(bound, more)| {
            let (from, added) = self.offset(bound);
            from == base && added.checked_add(more).is_some_and(|least| least >= wanted)
        })
    }

    /// What the branches above found `big` to be at least: a value, and a
    /// number more. What holds of `big`'s low bits holds of `big`, which is
    /// no less.
    fn bounds(&self, big: ValueId) -> impl Iterator<Item = (ValueId, u64)> {
        self.found
            .iter()
            .filter_map(move |found| match (found.relation, found.holds) {
                (Relation::Less, false) if self.below(found.left, big) => Some((found.right, 0)),
                (Relation::Less, true) if self.below(found.right, big) => Some((found.left, 1)),
                _ => None,
            })
    }

    /// An exact sum as each of its values and the other.
    fn sums(&self, value: ValueId) -> [Option<(ValueId, ValueId)>; 2] {
        let class = self.program.class(value);
        match self.wrote.op(value) {
            Some(Op::Binary {
                op: Binary::Add,
                left,
                right,
            }) if matches!(class, Class::Bounded(_)) && !class.wraps() => {
                let (left, right) = (self.same[left.index()], self.same[right.index()]);
                [Some((left, right)), Some((right, left))]
            }
            _ => [None, None],
        }
    }

    /// Whether `small` is a number no more than `big` less at least `by`,
    /// exact at its class: a list is longer than its length less 16.
    fn takes_off(&self, small: ValueId, big: ValueId, by: u64) -> bool {
        let class = self.program.class(small);
        matches!(self.wrote.op(small), Some(Op::Binary {
            op: Binary::Sub,
            left,
            right,
        }) if matches!(class, Class::Bounded(_))
            && !class.wraps()
            && self.below(self.same[left.index()], big)
            && self.constants[right.index()].is_some_and(|taken| taken >= by))
    }

    /// `value` as a value and the number added to it: `x + 4` is `x` and
    /// four where the sum is exact at its class, and anything else is itself
    /// and nothing.
    fn offset(&self, value: ValueId) -> (ValueId, u64) {
        let value = self.same[value.index()];
        let class = self.program.class(value);
        if let Some(Op::Binary {
            op: Binary::Add,
            left,
            right,
        }) = self.wrote.op(value)
            && matches!(class, Class::Bounded(_))
            && !class.wraps()
        {
            match (self.constants[left.index()], self.constants[right.index()]) {
                (None, Some(added)) => return (self.same[left.index()], added),
                (Some(added), None) => return (self.same[right.index()], added),
                _ => {}
            }
        }
        (value, 0)
    }

    /// Note what a branch answering `value` says, where `value` is or is
    /// not `number`: a nested branch whose arms answer numbers took the
    /// only path that answers so, and its conditions are found too. A test
    /// `at < end & at + 4 <= len` is written so.
    fn record_chosen(&mut self, value: ValueId, number: u64, holds: bool) {
        let mut taken = Vec::new();
        if self.chosen(value, number, holds, &mut taken, DEPTH) == Path::Taken {
            for (condition, holds) in taken {
                if let Some(comparison) = self.comparisons[condition.index()] {
                    self.found.push(Found {
                        relation: comparison.relation,
                        left: comparison.left,
                        right: comparison.right,
                        holds,
                    });
                }
            }
        }
    }

    /// Whether a path answers `value` as `number`, where `holds`, or as
    /// anything else, and where only one does, the conditions that take it.
    fn chosen(
        &self,
        value: ValueId,
        number: u64,
        holds: bool,
        taken: &mut Vec<(ValueId, bool)>,
        depth: usize,
    ) -> Path {
        if let Some(constant) = self.constants[value.index()] {
            return if (constant == number) == holds {
                Path::Taken
            } else {
                Path::Never
            };
        }
        let Some((condition, arms, position)) = self.answering(value).filter(|_| depth > 0) else {
            return Path::Unknown;
        };
        let mut open = Vec::new();
        for (arm, chose) in arms.into_iter().zip([true, false]) {
            let Some(&answered) = self
                .program
                .yielded(arm)
                .and_then(|values| values.get(position))
            else {
                return Path::Unknown;
            };
            let mut within = Vec::new();
            if self.chosen(answered, number, holds, &mut within, depth - 1) != Path::Never {
                open.push((chose, within));
            }
        }
        match open.as_slice() {
            [] => Path::Never,
            [(chose, within)] => {
                taken.push((condition, *chose));
                taken.extend(within.iter().copied());
                Path::Taken
            }
            _ => Path::Unknown,
        }
    }

    /// The condition and arms of the branch answering `value`, and where
    /// among its results `value` is.
    fn answering(&self, value: ValueId) -> Option<(ValueId, [RegionId; 2], usize)> {
        match self.wrote.definitions.result(value)? {
            (
                Op::If {
                    condition,
                    then_region,
                    else_region,
                },
                position,
            ) => Some((condition, [then_region, else_region], position)),
            _ => None,
        }
    }

    /// That `left == right` holds, where one is a constant the other's
    /// class can be and a branch enclosing the walk found the other is
    /// none of the few other numbers its class can be: a pattern of two
    /// elements asks of a length at most two whether it is zero, then one,
    /// then two.
    fn only(&self, left: ValueId, right: ValueId) -> Option<u64> {
        let (value, asked) = match (self.constants[left.index()], self.constants[right.index()]) {
            (None, Some(asked)) => (left, asked),
            (Some(asked), None) => (right, asked),
            _ => return None,
        };
        let Class::Bounded(Bounds {
            low,
            high: Some(high),
        }) = self.program.class(value)
        else {
            return None;
        };
        if !(low..=high).contains(&asked) || high - low > FEW {
            return None;
        }
        let ruled_out = |number: u64| {
            self.found.iter().any(|found| {
                let other = if found.left == value {
                    found.right
                } else if found.right == value {
                    found.left
                } else {
                    return false;
                };
                found.relation == Relation::Equal
                    && !found.holds
                    && self.constants[other.index()] == Some(number)
            })
        };
        (low..=high)
            .filter(|&number| number != asked)
            .all(ruled_out)
            .then_some(1)
    }

    /// What a branch enclosing the walk says `relation` of `left` and
    /// `right` is.
    fn answer(&self, relation: Relation, left: ValueId, right: ValueId) -> Option<u64> {
        if relation == Relation::Less
            && let Some(Op::Binary {
                op: Binary::Monus,
                left: minuend,
                ..
            }) = self.wrote.op(right)
            && self.same[minuend.index()] == left
        {
            return Some(0);
        }
        if let Some(answer) = self.ordered(relation, left, right) {
            return Some(u64::from(answer));
        }
        self.found.iter().rev().find_map(|found| {
            let same = found.left == left && found.right == right;
            let swapped = found.left == right && found.right == left;
            let either = same || swapped;
            let answer = match (found.relation, relation) {
                (Relation::Less, Relation::Less) if same => Some(found.holds),
                (Relation::Equal, Relation::Equal) if either => Some(found.holds),
                (Relation::Less | Relation::Equal, Relation::Less | Relation::Equal)
                    if found.holds && either =>
                {
                    Some(false)
                }
                _ => None,
            };
            answer.map(u64::from)
        })
    }
}
