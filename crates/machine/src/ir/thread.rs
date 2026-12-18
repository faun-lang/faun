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
//! Only a second branch that writes nothing but constants, addresses and
//! its own tests is taken this way, so no instruction is written twice and
//! nothing is computed where it was not. An arm of the first that answers
//! what a branch at its end answered is decided in that branch's arms.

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
    Some(rewrite::rebuild(source, &mut Thread { plans, inner: None }))
}

/// A test of a tag between two branches: its result, and what it compares.
type Test = (ValueId, Relation, ValueId, ValueId);

/// An arm of an earlier branch that answers: what names it, how it
/// answers, the branch at its end that it threads, and what it yields.
type Found = ((u32, usize), Arm, Option<RegionId>, Vec<ValueId>);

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
    /// The first branch of each plan, by its first arm.
    tops: HashSet<RegionId>,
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
struct Tally {
    decided: HashSet<ValueId>,
    reads: HashMap<ValueId, usize>,
    /// The arms that write anything but constants and tests.
    heavy: HashSet<RegionId>,
}

impl Tally {
    fn read(&mut self, value: ValueId) {
        *self.reads.entry(value).or_default() += 1;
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
                .map(|at| match definitions.op(ValueId::at(at)) {
                    Some(Op::Constant { value }) => Some(value),
                    _ => None,
                })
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
        if self.claimed(later_then) {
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
        };
        // Tests in the later branch's arms are decided too where every arm
        // before answers those tags as constants; failing that, they are
        // written as they were.
        for deep in [true, false] {
            if let Some((taken, arms)) = self.attempt(reader, uses, ops[at].0, &later, &tests, deep)
            {
                self.gone.extend(hoisted.iter().map(|&(_, value)| value));
                self.hoisted.insert(then_region, hoisted);
                self.take(taken, arms, then_region, tests);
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
        deep: bool,
    ) -> Option<(Plan, Vec<Found>)> {
        let answered: HashSet<ValueId> = later.answered.iter().copied().collect();
        let empty = HashSet::default();
        let tally = reader.tally(later, tests, if deep { &answered } else { &empty })?;
        // Nothing else reads what the earlier branch answered or the tests.
        if tally
            .decided
            .iter()
            .any(|&value| uses[value.index()] != tally.reads.get(&value).copied().unwrap_or(0))
        {
            return None;
        }
        let tested = reader.tested(&tally.decided, &answered, later.condition);
        let plan = self.list.len();
        let mut arms = Vec::new();
        if !reader.arms_answer(first, &later.answered, &tested, plan, &mut arms)
            || self.claims(&arms)
        {
            return None;
        }
        let taken = Plan {
            tests: reader.tests(tests),
            decided: tally.decided,
            ..later.clone()
        };
        // An arm of the later branch that writes anything but constants is
        // reached from one arm of the earlier at most: nothing is copied.
        if !tally.heavy.is_empty() && self.copies(reader.source, &taken, &arms, &tally.heavy) {
            return None;
        }
        Some((taken, arms))
    }

    /// Whether another plan takes or threads `region`.
    fn claimed(&self, region: RegionId) -> bool {
        self.threaded.contains_key(&region) || self.gone_branches.contains(&region)
    }

    /// Whether another plan takes or threads a branch `arms` would thread,
    /// or answers in one of them: a branch is not threaded again.
    fn claims(&self, arms: &[Found]) -> bool {
        arms.iter()
            .filter_map(|(_, _, branch, _)| *branch)
            .any(|region| self.claimed(region))
            || arms.iter().any(|(key, ..)| self.arms.contains_key(key))
    }

    /// Whether an arm in `heavy` is reached from more than one arm of the
    /// earlier branch that decides `taken`.
    fn copies(
        &self,
        source: &Program,
        taken: &Plan,
        arms: &[Found],
        heavy: &HashSet<RegionId>,
    ) -> bool {
        let mut reached: HashMap<RegionId, usize> = HashMap::default();
        for (.., values) in arms
            .iter()
            .filter(|(_, arm, ..)| matches!(arm, Arm::Decided(_)))
        {
            for region in self.path(source, taken, values) {
                *reached.entry(region).or_default() += 1;
            }
        }
        heavy
            .iter()
            .any(|region| reached.get(region).copied().unwrap_or(0) > 1)
    }

    fn take(&mut self, taken: Plan, arms: Vec<Found>, then_region: RegionId, tests: Vec<ValueId>) {
        let plan = self.list.len();
        self.gone_branches.insert(taken.then_region);
        self.list.push(taken);
        for (key, arm, branch, _) in arms {
            self.arms.insert(key, arm);
            if let Some(branch) = branch {
                self.threaded.insert(branch, plan);
            }
        }
        self.threaded.insert(then_region, plan);
        self.tops.insert(then_region);
        self.gone.extend(tests);
    }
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

impl Reader<'_> {
    /// What the tests and the arms of `later` decide and read, if every
    /// arm decides on the tags `answered` and tests of them.
    fn tally(&self, later: &Plan, tests: &[ValueId], answered: &HashSet<ValueId>) -> Option<Tally> {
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

    /// Whether `region`, an arm of the later branch, writes only constants,
    /// addresses, tests of tags and branches on them, counting what it reads.
    fn decides(&self, region: RegionId, answered: &HashSet<ValueId>, tally: &mut Tally) -> bool {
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
                    count_reads(self.source, op, &mut tally.reads);
                }
            }
        }
        let Some(terminator) = self.source.region(region).terminator else {
            return false;
        };
        if terminator.exit != Exit::Yield {
            return false;
        }
        for &value in self.source.values(terminator.values) {
            tally.read(value);
        }
        true
    }

    /// Whether each arm of `branch` that answers answers constants for
    /// every tag in `tested`, or answers what a branch at its end answers
    /// and that branch's arms do: noting each.
    fn arms_answer(
        &self,
        branch: &Op,
        answered: &[ValueId],
        tested: &HashSet<ValueId>,
        plan: usize,
        arms: &mut Vec<Found>,
    ) -> bool {
        let &Op::If {
            then_region,
            else_region,
            ..
        } = branch
        else {
            return false;
        };
        for region in [then_region, else_region] {
            let Some(terminator) = self.source.region(region).terminator else {
                return false;
            };
            if terminator.exit != Exit::Yield {
                // An arm that leaves never reaches the later branch.
                continue;
            }
            let yielded = self.source.values(terminator.values);
            let key = key(terminator.values);
            if answered.iter().zip(yielded).all(|(value, &was)| {
                !tested.contains(value)
                    || matches!(self.definitions.op(was), Some(Op::Constant { .. }))
            }) {
                arms.push((key, Arm::Decided(plan), None, yielded.to_vec()));
                continue;
            }
            let Some(inner) = self.inner_answers(region, yielded, answered, tested, plan, arms)
            else {
                return false;
            };
            arms.push((key, Arm::Inner, Some(inner), Vec::new()));
        }
        true
    }

    /// The first arm of the branch that ends `region` and answers what it
    /// yields, if that branch's arms answer: noting each.
    fn inner_answers(
        &self,
        region: RegionId,
        yielded: &[ValueId],
        answered: &[ValueId],
        tested: &HashSet<ValueId>,
        plan: usize,
        arms: &mut Vec<Found>,
    ) -> Option<RegionId> {
        let Some((inner @ Op::If { then_region, .. }, results)) =
            self.source.walk(region).next_back()
        else {
            return None;
        };
        (results == yielded
            && self.arms_answer(
                inner,
                results,
                &tested_at(answered, results, tested),
                plan,
                arms,
            ))
        .then_some(*then_region)
    }
}

impl Plans {
    /// The arms of `plan`'s later branch, and of the branches in them, that
    /// an earlier arm answering `yielded` goes through.
    fn path(&self, source: &Program, plan: &Plan, yielded: &[ValueId]) -> Vec<RegionId> {
        let mut known = self.known(plan, yielded);
        let mut path = Vec::new();
        let mut region = Some(choose(
            &known,
            &self.constants,
            plan.condition,
            plan.then_region,
            plan.else_region,
        ));
        while let Some(at) = region.take() {
            path.push(at);
            for (op, results) in source.walk(at) {
                match *op {
                    Op::Compare {
                        relation,
                        left,
                        right,
                    } if plan.decided.contains(&results[0]) => {
                        let holds = compared(&known, &self.constants, relation, left, right);
                        known.insert(results[0], holds);
                    }
                    Op::If {
                        condition,
                        then_region,
                        else_region,
                    } if plan.decided.contains(&condition) => {
                        // A decided branch is the last of its arm that
                        // decides anything: its arms are walked next.
                        region = Some(choose(
                            &known,
                            &self.constants,
                            condition,
                            then_region,
                            else_region,
                        ));
                    }
                    _ => {}
                }
            }
        }
        path
    }

    /// The tags `plan` tests, as an earlier arm answering `yielded` has them.
    fn known(&self, plan: &Plan, yielded: &[ValueId]) -> HashMap<ValueId, u64> {
        let mut known: HashMap<ValueId, u64> = plan
            .answered
            .iter()
            .zip(yielded)
            .filter_map(|(&value, &was)| Some((value, self.constants[was.index()]?)))
            .collect();
        for &(test, relation, left, right) in &plan.tests {
            let holds = compared(&known, &self.constants, relation, left, right);
            known.insert(test, holds);
        }
        known
    }
}

/// Whether `left` stands in `relation` to `right`, each a constant or a
/// known tag.
fn compared(
    known: &HashMap<ValueId, u64>,
    constants: &[Option<u64>],
    relation: Relation,
    left: ValueId,
    right: ValueId,
) -> u64 {
    let number = |value: ValueId| {
        known
            .get(&value)
            .copied()
            .or_else(|| constants[value.index()])
    };
    let (left, right) = number(left)
        .zip(number(right))
        .expect("a test of a constant tag");
    u64::from(match relation {
        Relation::Equal => left == right,
        Relation::Less => left < right,
        Relation::FloatNotAbove(_) => unreachable!("a test of a tag compares words"),
    })
}

fn choose(
    known: &HashMap<ValueId, u64>,
    constants: &[Option<u64>],
    condition: ValueId,
    then_region: RegionId,
    else_region: RegionId,
) -> RegionId {
    let holds = known
        .get(&condition)
        .copied()
        .or_else(|| constants[condition.index()])
        .expect("a decided condition");
    if holds == 0 { else_region } else { then_region }
}

/// Count what `op` reads, and what each region it holds reads, into `reads`.
fn count_reads(source: &Program, op: &Op, reads: &mut HashMap<ValueId, usize>) {
    for value in source.operands(op) {
        *reads.entry(value).or_default() += 1;
    }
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
        for (inner, _) in source.walk(region) {
            count_reads(source, inner, reads);
        }
        if let Some(terminator) = source.region(region).terminator {
            for &value in source.values(terminator.values) {
                *reads.entry(value).or_default() += 1;
            }
        }
    }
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

struct Thread {
    plans: Plans,
    /// What the threaded branch just written at the end of an arm answered.
    inner: Option<Vec<ValueId>>,
}

impl Thread {
    /// What the later branch of `plan` answers where the earlier answered
    /// `yielded`, written here.
    fn answer(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        plan: usize,
        yielded: &[ValueId],
    ) -> Vec<ValueId> {
        let (mut known, region) = {
            let plans = &self.plans;
            let plan = &plans.list[plan];
            for (&value, &was) in plan.answered.iter().zip(yielded) {
                rebuild.stands_for(value, rebuild.value(was));
            }
            let known = plans.known(plan, yielded);
            // A test an arm reads as a number reads what it was decided as.
            for &(test, ..) in &plan.tests {
                rebuild.stands_for(test, b.constant(Class::Word, known[&test]));
            }
            let region = choose(
                &known,
                &plans.constants,
                plan.condition,
                plan.then_region,
                plan.else_region,
            );
            (known, region)
        };
        self.decided(rebuild, b, plan, &mut known, region)
    }

    /// What `region`, an arm of a later branch, yields, its tests decided by
    /// `known`.
    fn decided(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        plan: usize,
        known: &mut HashMap<ValueId, u64>,
        region: RegionId,
    ) -> Vec<ValueId> {
        let source = rebuild.source();
        for (op, results) in source.walk(region) {
            let decided = &self.plans.list[plan].decided;
            match *op {
                Op::Compare {
                    relation,
                    left,
                    right,
                } if decided.contains(&results[0]) => {
                    let holds = compared(known, &self.plans.constants, relation, left, right);
                    known.insert(results[0], holds);
                    rebuild.stands_for(results[0], b.constant(Class::Word, holds));
                }
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } if decided.contains(&condition) => {
                    let chosen = choose(
                        known,
                        &self.plans.constants,
                        condition,
                        then_region,
                        else_region,
                    );
                    let values = self.decided(rebuild, b, plan, known, chosen);
                    rebuild.stand(results, &values);
                }
                _ => {
                    if !self.op(rebuild, b, *op, results) {
                        rebuild.copy(b, *op, results, self);
                    }
                }
            }
        }
        let terminator = source
            .region(region)
            .terminator
            .expect("an arm that yields");
        rebuild.args(terminator.values)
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
        let fresh = {
            let pass = std::cell::RefCell::new(&mut *self);
            b.if_(
                condition,
                &classes,
                |b| rebuild.region(b, then_region, &[], &mut **pass.borrow_mut()),
                |b| rebuild.region(b, else_region, &[], &mut **pass.borrow_mut()),
            )
        };
        // The first branch stands for the later one; one at the end
        // of an arm is what that arm yields.
        if self.plans.tops.contains(&then_region) {
            rebuild.stand(&later, &fresh);
        } else {
            self.inner = Some(fresh);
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
        match self.plans.arms.get(&key(terminator.values)) {
            Some(&Arm::Decided(plan)) => {
                let yielded = rebuild.source().values(terminator.values).to_vec();
                let values = self.answer(rebuild, b, plan, &yielded);
                b.leave(Exit::Yield, &values);
                true
            }
            Some(Arm::Inner) => {
                let values = self.inner.take().expect("the branch at the arm's end");
                b.leave(Exit::Yield, &values);
                true
            }
            None => false,
        }
    }
}
