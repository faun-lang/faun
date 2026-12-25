//! A branch on what an earlier branch answered, taken where it answered it.
//!
//! A match on a value one branch built is a branch on its tag right after
//! the branch that built it: each arm of the first answers a tag, often a
//! constant, and the second asks which one it was. Where every arm that
//! goes on to the second answers its tags as constants, the second branch
//! is decided in each of those arms, and each answers what the second
//! would have: the tags are never answered, nor tested.
//!
//! ```text
//! tag, x = if c then (0, a) else (1, b)       y = if c then a else d
//! y = if tag == 0 then x else d
//! ```
//!
//! An arm of the second that writes anything but constants, addresses and
//! tests of the tags, or that ends a round or the function, is taken this
//! way only where one arm of the first reaches it, so no instruction is
//! written twice and nothing is computed where it was not. An arm of the
//! first that answers what a branch at its end answered is decided in that
//! branch's arms.
//!
//! An arm of the second may leave: a loop that goes on while several tests
//! hold then tests each and leaves, which is what later passes look for.
//! Whether a value is within a range is not taken apart so: it is one test.

use std::collections::hash_map::Entry;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::model::{Exit, Terminator};
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Op, Program, Range, RegionId, Relation, ValueId};

/// `source` with each branch on what an earlier branch answered as
/// constants taken in that branch's arms, if there is one.
#[must_use]
pub(super) fn thread(source: &Program) -> Option<Program> {
    let plans = Plans::of(source);
    if plans.threaded.is_empty() {
        return None;
    }
    let mut pass = Thread {
        plans,
        yielded: false,
        inner: None,
    };
    Some(rewrite::rebuild(source, &mut pass))
}

/// A test of a tag between two branches: its result, and what it compares.
type Test = (ValueId, Relation, ValueId, ValueId);

/// What a branch enclosing an arm says of a value there: that it is, or
/// is not, a number.
type Fact = (ValueId, u64, bool);

/// An arm of an earlier branch that answers.
struct Found {
    /// What names it.
    key: (u32, usize),
    arm: Arm,
    /// The branch at its end that it threads.
    branch: Option<RegionId>,
    yielded: Vec<ValueId>,
    /// What the branches enclosing it say of what it yields.
    facts: Vec<Fact>,
}

/// What an arm decides: the numbers it knows, and the numbers each value
/// it knows is not.
#[derive(Default)]
struct Known {
    numbers: HashMap<ValueId, u64>,
    unequal: HashSet<(ValueId, u64)>,
}

/// What the arms of a branch are asked: the tags it answers, those tested,
/// and what the branches enclosing it say.
struct Asked<'a> {
    answered: &'a [ValueId],
    tested: HashSet<ValueId>,
    facts: Vec<Fact>,
}

/// A branch taken where an earlier one answered.
#[derive(Clone)]
struct Plan {
    /// What the earlier branch answered, which nothing reads any more.
    answered: Vec<ValueId>,
    /// The later branch.
    then_region: RegionId,
    else_region: RegionId,
    condition: ValueId,
    results: Vec<ValueId>,
    /// The tests between the branches, each of a tag and a constant.
    tests: Vec<Test>,
    /// What the earlier branch answered and every test of it, which decide
    /// the later branch and any branch in its arms on them.
    decided: HashSet<ValueId>,
    /// Those branches in its arms, by their first arm.
    branches: HashSet<RegionId>,
}

#[derive(Clone, Copy)]
enum Arm {
    /// It answers constants for every tag the later branch tests, and
    /// answers what the later branch would.
    Decided(usize),
    /// It answers what the branch at its end answers, which is threaded.
    Inner,
}

#[derive(Default)]
struct Plans {
    list: Vec<Plan>,
    /// Each threaded branch, by its first arm: the plan it answers for.
    threaded: HashMap<RegionId, usize>,
    /// Each arm of a threaded branch that answers, by what it yields.
    arms: HashMap<(u32, usize), Arm>,
    /// The tests and branches that go, by their first result or first arm.
    gone: HashSet<ValueId>,
    gone_branches: HashSet<RegionId>,
    /// The branches decided in the arms of a plan's later branch, by their
    /// first arm: none is written, so none can stand for another.
    decided_branches: HashSet<RegionId>,
    /// The first branch of each plan, by its first arm.
    tops: HashSet<RegionId>,
    /// What the branches enclosing each arm that answers say of what it
    /// yields.
    facts: HashMap<(u32, usize), Vec<Fact>>,
    /// The constants between the branches of each plan, by the first
    /// branch's first arm: written before it, as its arms may read them.
    hoisted: HashMap<RegionId, Vec<(Op, ValueId)>>,
    /// Each value an instruction writes as a constant.
    constants: Vec<Option<u64>>,
}

/// The program a plan is found in, and what writes each of its values.
struct Reader<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
}

/// What the arms of a later branch decide, read, and write besides.
#[derive(Default)]
struct Tally<'a> {
    decided: HashSet<ValueId>,
    /// What the tests, the branches decided and the exits read.
    reads: HashMap<ValueId, usize>,
    /// The arms that write anything but constants and tests.
    heavy: HashSet<RegionId>,
    /// What they write besides, whose reads `reads` leaves out.
    written: Vec<&'a Op>,
    /// The branches decided in those arms, by their first arm.
    branches: HashSet<RegionId>,
}

/// What the arms of an earlier branch reach in a later one.
#[derive(Default)]
struct Reached {
    /// How many of them reach each arm.
    times: HashMap<RegionId, usize>,
    /// Whether any goes on to what follows the later branch.
    comes_back: bool,
}

impl Tally<'_> {
    fn read(&mut self, value: ValueId) {
        *self.reads.entry(value).or_default() += 1;
    }

    /// Whether nothing else reads what is decided, by how often each value
    /// is read in all. What the arms write is looked through only for reads
    /// not found yet, as it can be the rest of the function.
    fn reads_all(&self, source: &Program, uses: &[usize]) -> bool {
        let mut missing: HashMap<ValueId, usize> = self
            .decided
            .iter()
            .filter_map(|&value| {
                let found = self.reads.get(&value).copied().unwrap_or(0);
                (uses[value.index()] != found).then(|| (value, uses[value.index()] - found))
            })
            .collect();
        missing.is_empty()
            || self
                .written
                .iter()
                .any(|op| finds_reads(source, op, &mut missing))
    }
}

impl Plans {
    fn of(source: &Program) -> Self {
        let definitions = source.definitions();
        let reader = Reader {
            source,
            definitions: &definitions,
        };
        let uses = source.use_counts();
        let mut plans = Self {
            constants: (0..source.values_count())
                .map(|at| source.constant_value(ValueId::at(at)))
                .collect(),
            ..Self::default()
        };
        for region in source.regions.ids() {
            let ops: Vec<_> = source.walk(region).collect();
            for at in 0..ops.len() {
                plans.consider(&reader, &uses, &ops, at);
            }
        }
        plans
    }

    fn consider(
        &mut self,
        reader: &Reader<'_>,
        uses: &[usize],
        ops: &[(&Op, &[ValueId])],
        at: usize,
    ) {
        let (&Op::If { then_region, .. }, answered) = ops[at] else {
            return;
        };
        if answered.is_empty() || self.claimed(then_region) {
            return;
        }
        let answered_set: HashSet<ValueId> = answered.iter().copied().collect();
        let (tests, hoisted, next) = between(reader.definitions, ops, at + 1, &answered_set);
        let Some(&(
            &Op::If {
                condition,
                then_region: later_then,
                else_region: later_else,
            },
            later_results,
        )) = ops.get(next)
        else {
            return;
        };
        if self.claimed(later_then) || reader.leaves_a_range(ops[at].0, [later_then, later_else]) {
            return;
        }
        let later = Plan {
            answered: answered.to_vec(),
            then_region: later_then,
            else_region: later_else,
            condition,
            results: later_results.to_vec(),
            tests: Vec::new(),
            decided: HashSet::default(),
            branches: HashSet::default(),
        };
        // Tests in the later branch's arms are decided too where every arm
        // before answers those tags as constants; failing that, tests of
        // the tags every arm answers as constants are; failing that, they
        // are written as they were.
        for deep in &reader.depths(ops[at].0, answered) {
            if let Some((taken, arms)) = self.attempt(reader, uses, ops[at].0, &later, &tests, deep)
            {
                self.clear_between(then_region, tests, hoisted);
                self.take(taken, arms, then_region);
                return;
            }
        }
    }

    /// `later`, taken where `first` answered, if it can be: with the arms
    /// of `first` that answer it.
    fn attempt(
        &self,
        reader: &Reader<'_>,
        uses: &[usize],
        first: &Op,
        later: &Plan,
        tests: &[ValueId],
        deep: &HashSet<ValueId>,
    ) -> Option<(Plan, Vec<Found>)> {
        let answered: HashSet<ValueId> = later.answered.iter().copied().collect();
        let tally = reader.tally(later, tests, deep)?;
        if tally.branches.iter().any(|&region| self.claimed(region)) {
            return None;
        }
        let asked = Asked {
            answered: &later.answered,
            tested: reader.tested(&tally.decided, &answered, later.condition),
            facts: Vec::new(),
        };
        let mut arms = Vec::new();
        if !reader.arms_answer(first, &asked, self.list.len(), &mut arms) || self.claims(&arms) {
            return None;
        }
        // Nothing else reads what the earlier branch answered or the tests.
        if !tally.reads_all(reader.source, uses) {
            return None;
        }
        let taken = Plan {
            tests: reader.tests(tests),
            decided: tally.decided,
            branches: tally.branches,
            ..later.clone()
        };
        // Every arm decides the later branch, and an arm of it that writes
        // anything but constants is reached from one arm of the earlier at
        // most: nothing is copied.
        let reached = self.reached(reader.source, &taken, &arms)?;
        if tally
            .heavy
            .iter()
            .any(|region| reached.times.get(region).copied().unwrap_or(0) > 1)
        {
            return None;
        }
        // Where the later branch comes back, so must the earlier one.
        let comes_back = [taken.then_region, taken.else_region]
            .iter()
            .any(|&arm| yields(reader.source, arm));
        (comes_back == reached.comes_back).then_some((taken, arms))
    }

    /// Whether another plan takes, threads or decides `region`.
    fn claimed(&self, region: RegionId) -> bool {
        self.threaded.contains_key(&region)
            || self.gone_branches.contains(&region)
            || self.decided_branches.contains(&region)
    }

    /// Whether another plan claims a branch `arms` would thread,
    /// or answers in one of them: a branch is not threaded again.
    fn claims(&self, arms: &[Found]) -> bool {
        arms.iter()
            .filter_map(|found| found.branch)
            .any(|region| self.claimed(region))
            || arms.iter().any(|found| self.arms.contains_key(&found.key))
    }

    /// What the arms of the earlier branch reach in the later one, if every
    /// one decides it.
    fn reached(&self, source: &Program, taken: &Plan, arms: &[Found]) -> Option<Reached> {
        let mut reached = Reached::default();
        for found in arms
            .iter()
            .filter(|found| matches!(found.arm, Arm::Decided(_)))
        {
            let known = self.known(taken, &found.yielded, &found.facts);
            if taken
                .tests
                .iter()
                .any(|(test, ..)| !known.numbers.contains_key(test))
            {
                return None;
            }
            let path = self.path(source, taken, known)?;
            reached.comes_back |= path.iter().all(|&region| yields(source, region));
            for region in path {
                *reached.times.entry(region).or_default() += 1;
            }
        }
        Some(reached)
    }

    /// Leave nothing between the branch whose first arm is `then_region` and
    /// the later one: the tests go, and the constants are written before both.
    fn clear_between(
        &mut self,
        then_region: RegionId,
        tests: Vec<ValueId>,
        constants: Vec<(Op, ValueId)>,
    ) {
        self.gone.extend(tests);
        self.gone.extend(constants.iter().map(|&(_, value)| value));
        self.hoisted.insert(then_region, constants);
    }

    fn take(&mut self, taken: Plan, arms: Vec<Found>, then_region: RegionId) {
        let plan = self.list.len();
        self.gone_branches.insert(taken.then_region);
        self.decided_branches.extend(&taken.branches);
        self.list.push(taken);
        for found in arms {
            self.arms.insert(found.key, found.arm);
            self.facts.insert(found.key, found.facts);
            if let Some(branch) = found.branch {
                self.threaded.insert(branch, plan);
            }
        }
        self.threaded.insert(then_region, plan);
        self.tops.insert(then_region);
    }
}

/// Whether `region` goes on to what follows its branch.
fn yields(source: &Program, region: RegionId) -> bool {
    let end = source.region(region).terminator;
    end.is_some_and(|end| end.exit == Exit::Yield)
}

/// The tests of `answered` and constants from `next` on, and where they end.
fn between(
    definitions: &Definitions<'_>,
    ops: &[(&Op, &[ValueId])],
    mut next: usize,
    answered: &HashSet<ValueId>,
) -> (Vec<ValueId>, Vec<(Op, ValueId)>, usize) {
    let mut tests = Vec::new();
    let mut hoisted = Vec::new();
    // A constant between them is written where it was.
    while let Some(&(op, results)) = ops.get(next) {
        if is_test(definitions, op, answered) {
            tests.push(results[0]);
        } else if matches!(op, Op::Constant { .. }) {
            hoisted.push((*op, results[0]));
        } else {
            break;
        }
        next += 1;
    }
    (tests, hoisted, next)
}

impl<'a> Reader<'a> {
    /// Whether `first` asks if a value is within a range, and one of `later`
    /// leaves. Both sides of a range are one test, and as two that leave
    /// they are never joined.
    fn leaves_a_range(&self, first: &Op, later: [RegionId; 2]) -> bool {
        let &Op::If {
            condition,
            then_region,
            else_region,
        } = first
        else {
            return false;
        };
        later.iter().any(|&arm| !yields(self.source, arm))
            && (self.definitions)
                .interval(condition, [then_region, else_region])
                .is_some()
    }

    /// What the tests and the arms of `later` decide and read, if every
    /// arm decides on the tags `answered` and tests of them.
    fn tally(
        &self,
        later: &Plan,
        tests: &[ValueId],
        answered: &HashSet<ValueId>,
    ) -> Option<Tally<'a>> {
        let mut tally = Tally::default();
        for &test in tests {
            let op = self.definitions.op(test)?;
            for value in self.source.operands(&op) {
                tally.read(value);
            }
        }
        tally.read(later.condition);
        tally.decided.extend(tests.iter().copied());
        tally.decided.extend(later.answered.iter().copied());
        (tally.decided.contains(&later.condition)
            && self.decides(later.then_region, answered, &mut tally)
            && self.decides(later.else_region, answered, &mut tally))
        .then_some(tally)
    }

    /// The tags among `answered` that a test in `decided`, or `condition`,
    /// reads.
    fn tested(
        &self,
        decided: &HashSet<ValueId>,
        answered: &HashSet<ValueId>,
        condition: ValueId,
    ) -> HashSet<ValueId> {
        decided
            .iter()
            .filter_map(|&value| match self.definitions.op(value) {
                Some(Op::Compare { left, right, .. }) => {
                    Some([left, right].into_iter().filter(|v| answered.contains(v)))
                }
                _ => None,
            })
            .flatten()
            .chain(answered.contains(&condition).then_some(condition))
            .collect()
    }

    /// Each of `tests` with what it compares.
    fn tests(&self, tests: &[ValueId]) -> Vec<Test> {
        tests
            .iter()
            .map(|&test| match self.definitions.op(test) {
                Some(Op::Compare {
                    relation,
                    left,
                    right,
                }) => (test, relation, left, right),
                _ => unreachable!("a test compares"),
            })
            .collect()
    }

    /// Whether `region`, an arm of the later branch, can be written where an
    /// earlier arm answers, counting what it decides, reads and writes.
    fn decides(
        &self,
        region: RegionId,
        answered: &HashSet<ValueId>,
        tally: &mut Tally<'a>,
    ) -> bool {
        for (op, results) in self.source.walk(region) {
            match *op {
                Op::Constant { .. } | Op::AddressOf(_) | Op::BufferEmpty { .. } => {}
                Op::Compare { .. } if is_test(self.definitions, op, answered) => {
                    tally.decided.insert(results[0]);
                    for value in self.source.operands(op) {
                        tally.read(value);
                    }
                }
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } if tally.decided.contains(&condition) => {
                    tally.read(condition);
                    tally.branches.insert(then_region);
                    if !self.decides(then_region, answered, tally)
                        || !self.decides(else_region, answered, tally)
                    {
                        return false;
                    }
                }
                _ => {
                    // Written where the arm before it is, which only one
                    // may reach: see `copies`.
                    tally.heavy.insert(region);
                    tally.written.push(op);
                }
            }
        }
        let Some(terminator) = self.source.region(region).terminator else {
            tally.heavy.insert(region);
            return true;
        };
        if !matches!(terminator.exit, Exit::Yield | Exit::Break) {
            tally.heavy.insert(region);
        }
        for &value in self.source.values(terminator.values) {
            tally.read(value);
        }
        true
    }

    /// Whether each arm of `branch` that answers answers constants for
    /// every tag `asked` tests, or says through the branches enclosing it
    /// what each is, or is not, or answers what a branch at its end answers
    /// and that branch's arms do: noting each.
    fn arms_answer(
        &self,
        branch: &Op,
        asked: &Asked<'_>,
        plan: usize,
        arms: &mut Vec<Found>,
    ) -> bool {
        let &Op::If {
            condition,
            then_region,
            else_region,
        } = branch
        else {
            return false;
        };
        for (region, holds) in [(then_region, true), (else_region, false)] {
            let Some(terminator) = self.source.region(region).terminator else {
                return false;
            };
            if terminator.exit != Exit::Yield {
                // An arm that leaves never reaches the later branch.
                continue;
            }
            let yielded = self.source.values(terminator.values);
            let mut facts = asked.facts.clone();
            facts.extend(self.fact(condition, holds));
            let found = |arm, branch, yielded: Vec<ValueId>, facts| Found {
                key: key(terminator.values),
                arm,
                branch,
                yielded,
                facts,
            };
            if asked.answered.iter().zip(yielded).all(|(value, &was)| {
                !asked.tested.contains(value)
                    || matches!(self.definitions.op(was), Some(Op::Constant { .. }))
                    || facts.iter().any(|&(about, ..)| about == was)
            }) {
                arms.push(found(Arm::Decided(plan), None, yielded.to_vec(), facts));
                continue;
            }
            let Some(inner) = self.inner_answers(region, yielded, asked, facts, plan, arms) else {
                return false;
            };
            arms.push(found(Arm::Inner, Some(inner), Vec::new(), Vec::new()));
        }
        true
    }

    /// The tags of `answered` whose tests a branch on what `branch`
    /// answered decides, most first: every tag, those every arm answers as
    /// constants, and none.
    fn depths(&self, branch: &Op, answered: &[ValueId]) -> Vec<HashSet<ValueId>> {
        let constant = self.constant_tags(branch, answered);
        let mut depths = vec![answered.iter().copied().collect()];
        if !constant.is_empty() && constant.len() < answered.len() {
            depths.push(constant);
        }
        depths.push(HashSet::default());
        depths
    }

    /// Those of `answered`, what `branch` answers, that each of its arms
    /// that answers answers as a constant, or as what a branch at its end
    /// answers and that branch's arms answer as constants.
    fn constant_tags(&self, branch: &Op, answered: &[ValueId]) -> HashSet<ValueId> {
        let mut kept: HashSet<ValueId> = answered.iter().copied().collect();
        let &Op::If {
            then_region,
            else_region,
            ..
        } = branch
        else {
            return HashSet::default();
        };
        for region in [then_region, else_region] {
            let Some(terminator) = self.source.region(region).terminator else {
                return HashSet::default();
            };
            if terminator.exit != Exit::Yield {
                continue;
            }
            let yielded = self.source.values(terminator.values);
            let inner = match self.source.walk(region).next_back() {
                Some((inner @ Op::If { .. }, results)) if results == yielded => {
                    let constant = self.constant_tags(inner, results);
                    Some((results, constant))
                }
                _ => None,
            };
            kept.retain(|tag| {
                let at = answered.iter().position(|value| value == tag);
                at.is_some_and(|at| {
                    matches!(self.definitions.op(yielded[at]), Some(Op::Constant { .. }))
                        || inner
                            .as_ref()
                            .is_some_and(|(results, constant)| constant.contains(&results[at]))
                })
            });
        }
        kept
    }

    /// What `condition` says, where it `holds` or not, of a value it
    /// compares with a number.
    fn fact(&self, condition: ValueId, holds: bool) -> Option<Fact> {
        let Some(Op::Compare {
            relation: Relation::Equal,
            left,
            right,
        }) = self.definitions.op(condition)
        else {
            return None;
        };
        let number = |value| self.source.constant_value(value);
        match (number(left), number(right)) {
            (None, Some(number)) => Some((left, number, holds)),
            (Some(number), None) => Some((right, number, holds)),
            _ => None,
        }
    }

    /// The first arm of the branch that ends `region` and answers what it
    /// yields, if that branch's arms answer: noting each.
    fn inner_answers(
        &self,
        region: RegionId,
        yielded: &[ValueId],
        asked: &Asked<'_>,
        facts: Vec<Fact>,
        plan: usize,
        arms: &mut Vec<Found>,
    ) -> Option<RegionId> {
        let Some((inner @ Op::If { then_region, .. }, results)) =
            self.source.walk(region).next_back()
        else {
            return None;
        };
        let inner_asked = Asked {
            answered: results,
            tested: tested_at(asked.answered, results, &asked.tested),
            facts,
        };
        (results == yielded && self.arms_answer(inner, &inner_asked, plan, arms))
            .then_some(*then_region)
    }
}

impl Plans {
    /// The arms of `plan`'s later branch, and of the branches in them, that
    /// an earlier arm deciding `known` goes through, if it decides them.
    fn path(&self, source: &Program, plan: &Plan, mut known: Known) -> Option<Vec<RegionId>> {
        let mut path = Vec::new();
        let mut region = Some(known.choose(
            &self.constants,
            plan.condition,
            plan.then_region,
            plan.else_region,
        )?);
        while let Some(at) = region.take() {
            path.push(at);
            for (op, results) in source.walk(at) {
                match *op {
                    Op::Compare {
                        relation,
                        left,
                        right,
                    } if plan.decided.contains(&results[0]) => {
                        let holds = known.compared(&self.constants, relation, left, right)?;
                        known.numbers.insert(results[0], holds);
                    }
                    Op::If {
                        condition,
                        then_region,
                        else_region,
                    } if plan.decided.contains(&condition) => {
                        // A decided branch is the last of its arm that
                        // decides anything: its arms are walked next.
                        region = Some(known.choose(
                            &self.constants,
                            condition,
                            then_region,
                            else_region,
                        )?);
                    }
                    _ => {}
                }
            }
        }
        Some(path)
    }

    /// The tags `plan` tests, and the tests between its branches it
    /// decides, as an earlier arm answering `yielded` has them, where the
    /// branches enclosing it say `facts`.
    fn known(&self, plan: &Plan, yielded: &[ValueId], facts: &[Fact]) -> Known {
        let mut known = Known::default();
        for (&value, &was) in plan.answered.iter().zip(yielded) {
            if let Some(number) = self.constants[was.index()] {
                known.numbers.insert(value, number);
            }
            for &(_, number, holds) in facts.iter().filter(|(about, ..)| *about == was) {
                if holds {
                    known.numbers.insert(value, number);
                } else {
                    known.unequal.insert((value, number));
                }
            }
        }
        for &(test, relation, left, right) in &plan.tests {
            if let Some(holds) = known.compared(&self.constants, relation, left, right) {
                known.numbers.insert(test, holds);
            }
        }
        known
    }
}

impl Known {
    /// Whether `left` stands in `relation` to `right`, each a constant or a
    /// known tag, if that is known.
    fn compared(
        &self,
        constants: &[Option<u64>],
        relation: Relation,
        left: ValueId,
        right: ValueId,
    ) -> Option<u64> {
        let number = |value: ValueId| {
            self.numbers
                .get(&value)
                .copied()
                .or_else(|| constants[value.index()])
        };
        match (number(left), number(right), relation) {
            (Some(left), Some(right), Relation::Equal) => Some(u64::from(left == right)),
            (Some(left), Some(right), Relation::Less) => Some(u64::from(left < right)),
            (None, Some(number), Relation::Equal) if self.unequal.contains(&(left, number)) => {
                Some(0)
            }
            (Some(number), None, Relation::Equal) if self.unequal.contains(&(right, number)) => {
                Some(0)
            }
            _ => None,
        }
    }

    fn choose(
        &self,
        constants: &[Option<u64>],
        condition: ValueId,
        then_region: RegionId,
        else_region: RegionId,
    ) -> Option<RegionId> {
        let holds = self
            .numbers
            .get(&condition)
            .copied()
            .or_else(|| constants[condition.index()])?;
        Some(if holds == 0 { else_region } else { then_region })
    }
}

/// Take what `op` reads, and what each region it holds reads, off the reads
/// `missing`, by value. Whether that finds the last of them.
fn finds_reads(source: &Program, op: &Op, missing: &mut HashMap<ValueId, usize>) -> bool {
    let mut find = |value: ValueId| {
        if let Entry::Occupied(mut left) = missing.entry(value) {
            *left.get_mut() -= 1;
            if *left.get() == 0 {
                left.remove();
            }
        }
    };
    source.operands(op).for_each(&mut find);
    let regions: &[RegionId] = match op {
        Op::If {
            then_region,
            else_region,
            ..
        } => &[*then_region, *else_region],
        Op::Loop { body, .. } => &[*body],
        _ => &[],
    };
    for &region in regions {
        source.outgoing(region).iter().copied().for_each(&mut find);
    }
    missing.is_empty()
        || regions.iter().any(|&region| {
            let mut ops = source.walk(region);
            ops.any(|(inner, _)| finds_reads(source, inner, missing))
        })
}

/// The tags `tested` among `answered`, as the values at the same positions
/// in `results`.
fn tested_at(
    answered: &[ValueId],
    results: &[ValueId],
    tested: &HashSet<ValueId>,
) -> HashSet<ValueId> {
    answered
        .iter()
        .zip(results)
        .filter_map(|(value, &result)| tested.contains(value).then_some(result))
        .collect()
}

/// A run of yielded values, which names the arm that yields it.
fn key(values: Range) -> (u32, usize) {
    (values.start(), values.len())
}

/// Whether `op` compares a value of `answered` with a constant.
fn is_test(definitions: &Definitions<'_>, op: &Op, answered: &HashSet<ValueId>) -> bool {
    let &Op::Compare {
        relation: Relation::Equal | Relation::Less,
        left,
        right,
    } = op
    else {
        return false;
    };
    let constant = |value| matches!(definitions.op(value), Some(Op::Constant { .. }));
    (answered.contains(&left) && constant(right)) || (answered.contains(&right) && constant(left))
}

/// How an arm ends and what it hands on, or nothing where a branch in it
/// that never comes back ends it.
type End = Option<(Exit, Vec<ValueId>)>;

struct Thread {
    plans: Plans,
    /// Whether an arm of the threaded branch being written has yielded.
    yielded: bool,
    /// What the threaded branch just written at the end of an arm answered,
    /// where it comes back.
    inner: Option<Vec<ValueId>>,
}

impl Thread {
    /// How the later branch of `plan` ends where the earlier answered
    /// `yielded`, written here.
    fn answer(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        plan: usize,
        yielded: &[ValueId],
        facts: &[Fact],
    ) -> End {
        let (mut known, region) = {
            let plans = &self.plans;
            let plan = &plans.list[plan];
            for (&value, &was) in plan.answered.iter().zip(yielded) {
                rebuild.stands_for(value, rebuild.value(was));
            }
            let known = plans.known(plan, yielded, facts);
            // A test an arm reads as a number reads what it was decided as.
            for &(test, ..) in &plan.tests {
                rebuild.stands_for(test, b.constant(Class::Word, known.numbers[&test]));
            }
            let region = known
                .choose(
                    &plans.constants,
                    plan.condition,
                    plan.then_region,
                    plan.else_region,
                )
                .expect("a decided branch");
            (known, region)
        };
        self.decided(rebuild, b, plan, &mut known, region)
    }

    /// How `region`, an arm of a later branch, ends, its tests decided by
    /// `known`.
    fn decided(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        plan: usize,
        known: &mut Known,
        region: RegionId,
    ) -> End {
        let source = rebuild.source();
        for (op, results) in source.walk(region) {
            let decided = &self.plans.list[plan].decided;
            match *op {
                Op::Compare {
                    relation,
                    left,
                    right,
                } if decided.contains(&results[0]) => {
                    let holds = known
                        .compared(&self.plans.constants, relation, left, right)
                        .expect("a decided test");
                    known.numbers.insert(results[0], holds);
                    rebuild.stands_for(results[0], b.constant(Class::Word, holds));
                }
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } if decided.contains(&condition) => {
                    let chosen = known
                        .choose(&self.plans.constants, condition, then_region, else_region)
                        .expect("a decided branch");
                    match self.decided(rebuild, b, plan, known, chosen) {
                        Some((Exit::Yield, values)) => rebuild.stand(results, &values),
                        left => return left,
                    }
                }
                _ => {
                    if !self.op(rebuild, b, *op, results) {
                        rebuild.copy(b, *op, results, self);
                    }
                }
            }
        }
        let end = source.region(region).terminator?;
        Some((end.exit, rebuild.args(end.values)))
    }

    /// `then_region` and `else_region` written as a branch on `condition`,
    /// if it is threaded.
    fn branch(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        then_region: RegionId,
        else_region: RegionId,
    ) -> bool {
        let Some(&plan) = self.plans.threaded.get(&then_region) else {
            return false;
        };
        for (op, value) in self
            .plans
            .hoisted
            .get(&then_region)
            .cloned()
            .unwrap_or_default()
        {
            rebuild.copy(b, op, &[value], self);
        }
        let later = self.plans.list[plan].results.clone();
        let classes = rebuild.classes(&later);
        let condition = rebuild.value(condition);
        let outer = std::mem::take(&mut self.yielded);
        let fresh = {
            let pass = std::cell::RefCell::new(&mut *self);
            b.if_(
                condition,
                &classes,
                |b| rebuild.region(b, then_region, &[], &mut **pass.borrow_mut()),
                |b| rebuild.region(b, else_region, &[], &mut **pass.borrow_mut()),
            )
        };
        let comes_back = std::mem::replace(&mut self.yielded, outer);
        // The first branch stands for the later one; one at the end
        // of an arm is what that arm yields.
        if self.plans.tops.contains(&then_region) {
            rebuild.stand(&later, &fresh);
        } else {
            self.inner = comes_back.then_some(fresh);
        }
        true
    }
}

impl Pass for Thread {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Compare { .. } | Op::Constant { .. }
                if results.first().is_some_and(|r| self.plans.gone.contains(r)) =>
            {
                true
            }
            Op::If { then_region, .. } if self.plans.gone_branches.contains(&then_region) => {
                // Each arm before it answered what it answers.
                true
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => self.branch(rebuild, b, condition, then_region, else_region),
            _ => false,
        }
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        if terminator.exit != Exit::Yield || terminator.values.is_empty() {
            return false;
        }
        let key = key(terminator.values);
        let end = match self.plans.arms.get(&key) {
            Some(&Arm::Decided(plan)) => {
                let yielded = rebuild.source().values(terminator.values).to_vec();
                let facts = self.plans.facts.get(&key).cloned().unwrap_or_default();
                self.answer(rebuild, b, plan, &yielded, &facts)
            }
            Some(Arm::Inner) => self.inner.take().map(|values| (Exit::Yield, values)),
            None => return false,
        };
        if let Some((exit, values)) = end {
            self.yielded |= exit == Exit::Yield;
            b.leave(exit, &values);
        }
        true
    }
}
