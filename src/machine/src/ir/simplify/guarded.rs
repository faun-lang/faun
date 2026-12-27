//! Answers comparisons that an enclosing branch has already decided.
//!
//! Lowering a guard tests `at < len` to choose an arm. The list operation in
//! that arm tests again that `at` is less than `len`, because its code is the
//! same for every caller. A value never changes, so what a branch found about
//! two values holds everywhere under it, including inside loops.
//!
//! A comparison is answered from a branch above it that compared the same two
//! values:
//!
//! - If `a < b` is true, then `b < a` and `a == b` are false.
//! - If `a < b` is false, the same comparison is false. That doesn't decide
//!   `b < a` or `a == b`.
//! - If `a == b` is true, then `b == a` is true, and `a < b` and `b < a` are
//!   false.
//! - If `a == b` is false, the same comparison and `b == a` are false.
//!
//! If the condition of a branch is answered this way, the branch always takes
//! the same arm. When that arm computes nothing and only yields values from
//! before the branch, the branch's results are those values.
//!
//! A bound on a value plus a number also gives bounds on smaller sums of that
//! value. If `len < at + 4` is false, then `at + 1 < len` is true, and a suffix
//! from `at + 3` is not empty. Code that checks a window once and then reads
//! four bytes from it therefore needs no more tests.
//!
//! A test of two conditions, such as `at < end & at + 4 <= len`, is lowered to
//! a branch whose result another branch tests. If only one path through the
//! first branch gives the result that was tested, the conditions on that path
//! are known too.
//!
//! Two calculations with the same operands are treated as one value if the
//! first has always run before the second. For example, a guard `at + n < len`
//! and a read at `at + n` each compute the sum.

use rustc_hash::FxHashMap as HashMap;

use super::super::{Binary, Class, Op, Program, RegionId, Relation, ValueId, model::Comparison};
use super::Wrote;
use barb::Bounds;

/// The most other numbers a class can hold for [`Walk::only`] to check that
/// each is ruled out.
const FEW: u64 = 16;

/// The most nested branches that [`Walk::chosen`] follows.
const DEPTH: usize = 4;

/// Whether some path through nested branches gives a value the result that was
/// asked about.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Path {
    Never,
    /// Only one path can, so the recorded conditions must hold if it does. The
    /// path may have more conditions than those.
    Taken,
    /// Some paths may, but their conditions are not known.
    Unknown,
}

/// A fact from one branch: `relation` of `left` and `right` is true if `holds`
/// is set, and false otherwise.
#[derive(Clone, Copy)]
struct Found {
    relation: Relation,
    left: ValueId,
    right: ValueId,
    holds: bool,
}

impl Found {
    // A lower bound on the low bits is also a lower bound on the full value.
    fn wider_bound(self, narrowed: &[Option<ValueId>]) -> Option<ValueId> {
        if self.relation != Relation::Less {
            return None;
        }
        let bound = if self.holds { self.right } else { self.left };
        narrowed[bound.index()]
    }
}

/// The key for a calculation: its operation and operands, and its class if the
/// result can wrap. A result that can't wrap is the same number in every class.
type Calculation = (Option<Class>, Binary, ValueId, ValueId);

/// Answers comparisons decided by an enclosing branch. During the same
/// walk, count which values are used for anything besides tests against
/// constants, including tests after subtracting a constant.
pub(super) fn implied(
    program: &Program,
    wrote: &Wrote<'_>,
    uses: &[usize],
) -> (Vec<Option<bool>>, Vec<usize>) {
    let mut walk = Walk {
        program,
        wrote,
        branch_returns: vec![None; program.values_count()],
        constants: vec![None; program.values_count()],
        same: (0..program.values_count()).map(ValueId::at).collect(),
        narrowed: vec![None; program.values_count()],
        comparisons: vec![None; program.values_count()],
        found: Vec::new(),
        mentions: vec![0; program.values_count()],
        other_uses: uses.to_vec(),
        differences: Vec::new(),
        calculated: HashMap::default(),
        entered: Vec::new(),
    };
    for function in program.functions() {
        if let Some(body) = function.body() {
            walk.region(body);
            // For y = x - 2 followed only by y == 3, replacing the test by
            // x == 5 removes the use of x. Process consumers before producers
            // to propagate this through a chain, regardless of value numbering.
            for (from, to) in walk.differences.drain(..).rev() {
                if walk.other_uses[to.index()] == 0 {
                    walk.other_uses[from.index()] -= 1;
                }
            }
        }
    }
    (walk.branch_returns, walk.other_uses)
}

struct Walk<'a> {
    program: &'a Program,
    wrote: &'a Wrote<'a>,
    branch_returns: Vec<Option<bool>>,
    other_uses: Vec<usize>,
    differences: Vec<(ValueId, ValueId)>,
    /// The number that each value is, if it is a constant.
    constants: Vec<Option<u64>>,
    /// The value that each one is known to equal. This is an earlier equal
    /// calculation, or what the taken arm yields when a branch is already
    /// decided.
    same: Vec<ValueId>,
    /// For a value that is the low bits of another, that other value. It is
    /// never less than the low bits.
    narrowed: Vec<Option<ValueId>>,
    comparisons: Vec<Option<Comparison>>,
    /// The facts from the branches around the current position.
    found: Vec<Found>,
    /// Number of active facts mentioning each operand. Deep matches often
    /// compare values unrelated to any earlier test.
    mentions: Vec<usize>,
    /// The result of each calculation in the current region and those around
    /// it. Leaving an arm removes the arm's calculations, because the class a
    /// result has there may only be right in that arm.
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
                Op::Convert { value } if program.keeps_number(value, results[0]) => {
                    if program.fitted.contains(&results[0]) {
                        self.differences.push((value, results[0]));
                    }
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

    /// Records `result` as equal to the result of the same calculation, if
    /// there is an earlier one.
    fn calculate(&mut self, op: Binary, left: ValueId, right: ValueId, result: ValueId) {
        if op == Binary::Sub && self.literal(right) {
            self.differences.push((left, result));
        } else if op == Binary::Sub && self.literal(left) {
            self.differences.push((right, result));
        }
        let class = self.program.class(result);
        if !matches!(class, Class::Word | Class::Bounded(_)) {
            return;
        }
        let [left, right] = [left, right].map(|value| self.same[value.index()]);
        let is_exact = matches!(class, Class::Bounded(_)) && !class.wraps();
        let key = ((!is_exact).then(|| class.whole_width()), op, left, right);
        if let Some(&before) = self.calculated.get(&key) {
            self.same[result.index()] = before;
        } else {
            self.calculated.insert(key, result);
            self.entered.push(key);
        }
    }

    // Count the original operands, before folding or propagating equalities.
    fn literal(&self, value: ValueId) -> bool {
        matches!(self.wrote.op(value), Some(Op::Constant { .. }))
    }

    /// Records a comparison, and answers it if a branch above decides it.
    fn compare(&mut self, relation: Relation, left: ValueId, right: ValueId, result: ValueId) {
        if relation == Relation::Equal {
            if self.literal(right) {
                self.other_uses[left.index()] -= 1;
            } else if self.literal(left) {
                self.other_uses[right.index()] -= 1;
            }
        }
        let (left, right) = (self.same[left.index()], self.same[right.index()]);
        self.comparisons[result.index()] = Some(Comparison {
            relation,
            left,
            right,
        });
        self.branch_returns[result.index()] = self
            .answer(relation, left, right)
            .or_else(|| (relation == Relation::Equal).then(|| self.only(left, right))?)
            .map(|result| result != 0);
    }

    fn remember(&mut self, fact: Found) {
        self.mentions[fact.left.index()] += 1;
        self.mentions[fact.right.index()] += 1;
        if let Some(big) = fact.wider_bound(&self.narrowed) {
            self.mentions[big.index()] += 1;
        }
        self.found.push(fact);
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
        self.remember(Found {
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
        // `len - at` stops at zero, so if it isn't zero then `at < len`.
        if !holds
            && relation == Relation::Equal
            && self.constants[right.index()] == Some(0)
            && let Some((Binary::Monus, [len, at])) = self.wrote.op(left).and_then(Op::binary)
        {
            self.remember(Found {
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
            for fact in self.found.drain(depth..) {
                self.mentions[fact.left.index()] -= 1;
                self.mentions[fact.right.index()] -= 1;
                if let Some(big) = fact.wider_bound(&self.narrowed) {
                    self.mentions[big.index()] -= 1;
                }
            }
        }
        // If the branch is already decided, its results are those of the arm it
        // takes. This is only recorded for an arm that computes nothing.
        let Some(answer) = self.branch_returns[condition.index()] else {
            return;
        };
        let arm = arms[usize::from(!answer)];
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

    /// Returns whether every number that `value`'s class allows also fits the
    /// class of `result`.
    fn fits(&self, value: ValueId, result: ValueId) -> bool {
        let class = self.program.class(result);
        self.program.class(value).fits(class, self.program.word())
    }

    /// Records that `result` is the low bits of `value`, if both are numbers.
    fn narrow(&mut self, value: ValueId, result: ValueId) {
        let number = |class| matches!(class, Class::Word | Class::Bounded(_));
        if number(self.program.class(value)) && number(self.program.class(result)) {
            self.narrowed[result.index()] = Some(self.same[value.index()]);
        }
    }

    /// Returns whether `value` is known to be at most `big`, because it is
    /// `big` or its low bits.
    fn below(&self, value: ValueId, big: ValueId) -> bool {
        value == big || self.narrowed[value.index()] == Some(big)
    }

    /// Answers `relation` of `left` and `right` from bounds on a value plus a
    /// number. For example, if `len < at + 4` is false, then `at + 1 < len` is
    /// true, and a suffix from `at + 3` is not empty.
    fn ordered(&self, relation: Relation, left: ValueId, right: ValueId) -> Option<bool> {
        match relation {
            Relation::Less if self.at_least(right, left, 1) => Some(true),
            Relation::Less if self.at_least(left, right, 0) => Some(false),
            Relation::Equal if self.constants[right.index()] == Some(0) => {
                let [len, at] = self.wrote.op(left)?.binary_inputs(Binary::Monus)?;
                let (len, at) = (self.same[len.index()], self.same[at.index()]);
                self.at_least(len, at, 1).then_some(false)
            }
            _ => None,
        }
    }

    /// Returns whether `big` is known to be at least `small + by`.
    ///
    /// Either `small` is `big` minus a number, or a branch above found a bound
    /// of the form `x + n`, where `small` is also `x` plus a number. Sums that
    /// can wrap are not used.
    fn at_least(&self, big: ValueId, small: ValueId, by: u64) -> bool {
        if self.takes_off(small, big, by) {
            return true;
        }
        if self.mentions[big.index()] == 0 {
            return false;
        }
        let (base, offset) = self.offset(small);
        let Some(wanted) = offset.checked_add(by) else {
            return false;
        };
        self.found.iter().any(|found| {
            // If `big < x` is false, `big` is at least `x`. If `x < big` is
            // true, `big` is at least `x + 1`. A bound on the low bits of `big`
            // is also a bound on `big`, which is never less than them.
            let (bound, more) = match (found.relation, found.holds) {
                (Relation::Less, false) if self.below(found.left, big) => (found.right, 0),
                (Relation::Less, true) if self.below(found.right, big) => (found.left, 1),
                _ => return false,
            };
            let (from, added) = self.offset(bound);
            from == base && added.checked_add(more).is_some_and(|least| least >= wanted)
        })
    }

    /// Returns whether `small` is `big` minus a constant of at least `by`, and
    /// the subtraction can't wrap. An example is a list's length minus 16.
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

    /// Splits `value` into another value and the number added to it. For
    /// example, `x + 4` gives `x` and 4 if the sum can't wrap. Any other value
    /// gives itself and 0.
    fn offset(&self, value: ValueId) -> (ValueId, u64) {
        let value = self.same[value.index()];
        let class = self.program.class(value);
        if let Some((Binary::Add, [left, right])) = self.wrote.op(value).and_then(Op::binary)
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

    /// Records what follows from `value` being `number`, or not being it if
    /// `holds` is false.
    ///
    /// If `value` is the result of nested branches and only one path gives that
    /// result, the conditions on the path are recorded too. A test such as
    /// `at < end & at + 4 <= len` has this form.
    fn record_chosen(&mut self, value: ValueId, number: u64, holds: bool) {
        let mut taken = Vec::new();
        if self.chosen(value, number, holds, &mut taken, DEPTH) == Path::Taken {
            for (condition, holds) in taken {
                if let Some(comparison) = self.comparisons[condition.index()] {
                    self.remember(Found {
                        relation: comparison.relation,
                        left: comparison.left,
                        right: comparison.right,
                        holds,
                    });
                }
            }
        }
    }

    /// Returns whether some path makes `value` equal to `number`, or different
    /// from it if `holds` is false. If only one can, the conditions known to
    /// hold on it are added to `taken`.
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

    /// Returns the condition and arms of the branch that `value` is a result
    /// of, and the position of `value` among the results.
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

    /// Answers `left == right` with 1 if one is a constant and the other can't
    /// be anything else.
    ///
    /// The other's class must allow the constant and only a few more numbers,
    /// and the branches above must have ruled out each of those.
    ///
    /// For example, matching a list of at most two elements tests whether its
    /// length is zero, then one, then two. The last test is always true.
    fn only(&self, left: ValueId, right: ValueId) -> Option<u64> {
        let (value, asked) = match (self.constants[left.index()], self.constants[right.index()]) {
            (None, Some(asked)) => (left, asked),
            (Some(asked), None) => (right, asked),
            _ => return None,
        };
        let Class::Bounded(Bounds {
            low,
            high: Some(high),
            ..
        }) = self.program.class(value)
        else {
            return None;
        };
        if !(low..=high).contains(&asked) || high - low > FEW {
            return None;
        }
        if self.mentions[value.index()] == 0 {
            return (low == high).then_some(1);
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

    /// Two tests of the same value can each have their own copy of the
    /// constant they compare it with, even in neighbouring branches.
    fn same_operands(&self, found: &Found, left: ValueId, right: ValueId) -> bool {
        let same_number = |a: ValueId, b: ValueId| {
            self.constants[a.index()].is_some()
                && self.constants[a.index()] == self.constants[b.index()]
        };
        if found.left == left {
            found.right == right || same_number(found.right, right)
        } else {
            found.right == right && same_number(found.left, left)
        }
    }

    /// Returns the result of `relation` of `left` and `right`, if the branches
    /// above decide it.
    fn answer(&self, relation: Relation, left: ValueId, right: ValueId) -> Option<u64> {
        if relation == Relation::Less
            && let Some((Binary::Monus, [minuend, _])) = self.wrote.op(right).and_then(Op::binary)
            && self.same[minuend.index()] == left
        {
            return Some(0);
        }
        if let Some(answer) = self.ordered(relation, left, right) {
            return Some(u64::from(answer));
        }
        // Even when two constants are equal but have different IDs, the
        // other operand must have been tested by identity.
        if self.mentions[left.index()] == 0 && self.mentions[right.index()] == 0 {
            return None;
        }
        self.found.iter().rev().find_map(|found| {
            let same = self.same_operands(found, left, right);
            let either = same || self.same_operands(found, right, left);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn propagates_a_non_test_use_through_a_chain_of_differences() {
        for returned in [false, true] {
            let (mut program, _) = Program::new("main");
            let id = program.declare("probe", &[Class::Word], &[Class::Word]);
            program.define(id, |b, params| {
                let one = b.constant(Class::Word, 1);
                let mut value = params[0];
                for _ in 0..512 {
                    value = b.binary_at(Class::Word, Binary::Sub, value, one);
                }
                let same = b.compare(Relation::Equal, one, value);
                b.ret(&[if returned { value } else { same }]);
            });
            let input = program.params(program.function(id).body().unwrap())[0];
            let (_, other) = implied(&program, &Wrote::of(&program), &program.use_counts());
            assert_eq!(other[input.index()], usize::from(returned));
        }
    }
}
