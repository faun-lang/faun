//! A run of branches on one condition, taken as one branch.
//!
//! Lowering writes a branch for each value an arm answers, so a lookup that
//! can miss -- a read past an end answering a default -- asks its condition
//! twice, or more, in a row: once for the element, once for the result
//! built from it. Each branch is a test and a jump, and a condition read by
//! more than one is evaluated into a register a target then tests, rather
//! than branched on where it is asked.
//!
//! Branches on one condition, one after another with at most a few
//! calculations between them that the later ones do not read, each arm of
//! which answers rather than leaving, are one branch: its first arm does
//! what each first arm did, in order, and its second what each second arm
//! did, each reading what those before it answered there. What the
//! program does is the same, with one test and one jump. What an earlier
//! branch answered that only later arms of its run read is not answered by
//! the merged branch, so nothing holds it longer than it was held.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, ValueId};

/// `source` with each run of branches on one condition merged into one.
///
/// A merged branch answers no more than `transfers` values: a run
/// answering more is merged a stretch at a time, each within it. A natural
/// of `word_bits` or more needs memory.
#[must_use]
pub fn merge_ifs(source: &Program, transfers: usize, word_bits: u16) -> Program {
    let limits = Limits {
        transfers,
        small: super::natural::half(word_bits),
    };
    let runs = runs(source, limits);
    if runs.is_empty() {
        return source.clone();
    }
    rewrite::rebuild(
        source,
        &mut Merge {
            runs,
            merged: HashSet::default(),
            reads: reads(source),
        },
    )
}

#[derive(Clone, Copy)]
struct Limits {
    /// How many values a merged branch may answer.
    transfers: usize,
    /// The least natural that is allocated.
    small: u64,
}

struct Branch {
    test: Test,
    then_region: RegionId,
    else_region: RegionId,
    results: Vec<ValueId>,
}

/// What a branch of a run tests.
#[derive(Clone, Copy)]
enum Test {
    /// The run's condition.
    Same,
    /// A part of the run's condition, false wherever the condition is. The
    /// branch stays a branch in the merged first arm, testing the part
    /// again from what it is made of so the part is not held past the
    /// first test; its second arm, which does nothing, is all it adds to
    /// the merged second.
    Part(Name),
}

struct Run {
    condition: ValueId,
    branches: Vec<Branch>,
}

#[derive(Clone, Copy)]
enum Arm {
    Then,
    Else,
}

/// How many calculations may stand between two branches of a run.
const GAP: usize = 8;

/// Every run of two or more branches on one condition, each arm of which
/// answers and which together answer at most `transfers` values, by the
/// first branch's first arm.
fn runs(source: &Program, limits: Limits) -> HashMap<RegionId, Run> {
    let conditions = Conditions::of(source);
    let mut found = HashMap::default();
    for (region, _) in source.regions.iter_enumerated() {
        let ops: Vec<_> = source.walk(region).collect();
        let mut at = 0;
        while at < ops.len() {
            let Some(condition) = branch_on(source, ops[at].0) else {
                at += 1;
                continue;
            };
            let members = members(source, &conditions, &ops, at, condition, limits);
            let last = members.last().map_or(at, |&(member, _)| member);
            if members.len() > 1 {
                let branches: Vec<Branch> = members
                    .iter()
                    .map(|&(member, test)| arms(ops[member].0, ops[member].1, test))
                    .collect();
                let first = branches[0].then_region;
                let run = Run {
                    condition,
                    branches,
                };
                found.insert(first, run);
            }
            at = last + 1;
        }
    }
    found
}

/// The branches of the run on `condition` whose first is at `first`, with
/// how each tests the condition.
fn members(
    source: &Program,
    conditions: &Conditions,
    ops: &[(&Op, &[ValueId])],
    first: usize,
    condition: ValueId,
    limits: Limits,
) -> Vec<(usize, Test)> {
    let mut members = vec![(first, Test::Same)];
    let mut branch_values = ops[first].1.len();
    let mut last = first;
    while let Some((next, test)) = next_branch(
        source,
        conditions,
        ops,
        [first, last],
        condition,
        limits.small,
    ) && branch_values + ops[next].1.len() <= limits.transfers
    {
        branch_values += ops[next].1.len();
        members.push((next, test));
        last = next;
    }
    members
}

/// The branch on `condition`, or on a part of it, after the one at `last`,
/// with nothing between them but calculations. The merged branch stands
/// where the run's `first` did, before every calculation of the run, so
/// the branch must read none of them: they give the same after it.
fn next_branch(
    source: &Program,
    conditions: &Conditions,
    ops: &[(&Op, &[ValueId])],
    [first, last]: [usize; 2],
    condition: ValueId,
    small: u64,
) -> Option<(usize, Test)> {
    let gap = ops[last + 1..]
        .iter()
        .take(GAP + 1)
        .position(|&(op, results)| !is_calculation(source, op, results, small))?;
    let next = last + 1 + gap;
    let &Op::If {
        then_region,
        else_region,
        ..
    } = ops[next].0
    else {
        return None;
    };
    let tested = branch_on(source, ops[next].0)?;
    let test = conditions.test(source, condition, tested, else_region)?;
    let between: Vec<_> = ops[first + 1..next]
        .iter()
        .filter(|&&(op, _)| !matches!(op, Op::If { .. }))
        .collect();
    if between.is_empty() {
        return Some((next, test));
    }
    let mut read = HashMap::default();
    reads_within(source, then_region, &mut read);
    reads_within(source, else_region, &mut read);
    let results = between
        .iter()
        .flat_map(|&&(_, results)| results.iter().copied());
    // An arm may give up a natural, which what is between must not then
    // read.
    let naturals = between
        .iter()
        .flat_map(|&&(op, _)| source.operands(op))
        .filter(|&value| source.class(value) == Class::Natural);
    let reads_between = results
        .chain(naturals)
        .any(|value| read.contains_key(&value));
    (!reads_between).then_some((next, test))
}

/// Whether `op` only computes: it stores nothing and cannot stop the
/// program, so it gives the same after a branch as before it. A natural
/// past `small` is allocated, which stops the program where the heap is
/// full.
fn is_calculation(source: &Program, op: &Op, results: &[ValueId], small: u64) -> bool {
    match *op {
        Op::Constant { .. }
        | Op::Binary { .. }
        | Op::Compare { .. }
        | Op::Shift { .. }
        | Op::Count { .. } => true,
        Op::Convert { value } => {
            let is_natural = |&result: &ValueId| source.class(result) == Class::Natural;
            let high = source.class(value).facts().and_then(|facts| facts.high);
            !results.iter().any(is_natural) || high.is_some_and(|high| high < small)
        }
        _ => false,
    }
}

/// A branch's arms and results.
fn arms(op: &Op, results: &[ValueId], test: Test) -> Branch {
    let Op::If {
        then_region,
        else_region,
        ..
    } = *op
    else {
        unreachable!("a run is of branches");
    };
    Branch {
        test,
        then_region,
        else_region,
        results: results.to_vec(),
    }
}

/// How many times each value is read, anywhere.
fn reads(source: &Program) -> Vec<u32> {
    let mut reads = vec![0; source.values_count()];
    for (region, known) in source.regions.iter_enumerated() {
        for (op, _) in source.walk(region) {
            for value in source.operands(op) {
                reads[value.index()] += 1;
            }
        }
        if let Some(terminator) = known.terminator {
            for value in source.values(terminator.values) {
                reads[value.index()] += 1;
            }
        }
    }
    reads
}

/// How many times each value is read in `region` and what it holds.
fn reads_within(source: &Program, region: RegionId, reads: &mut HashMap<ValueId, u32>) {
    for (op, _) in source.walk(region) {
        for value in source.operands(op) {
            *reads.entry(value).or_default() += 1;
        }
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                reads_within(source, then_region, reads);
                reads_within(source, else_region, reads);
            }
            Op::Loop { body, .. } => reads_within(source, body, reads),
            _ => {}
        }
    }
    if let Some(terminator) = source.region(region).terminator {
        for &value in source.values(terminator.values) {
            *reads.entry(value).or_default() += 1;
        }
    }
}

/// The condition a branch both of whose arms answer is on.
fn branch_on(source: &Program, op: &Op) -> Option<ValueId> {
    let Op::If {
        condition,
        then_region,
        else_region,
    } = *op
    else {
        return None;
    };
    let results = |region: RegionId| {
        let region = source.region(region);
        region.params.is_empty() && region.terminator.is_some_and(|t| t.exit == Exit::Yield)
    };
    (results(then_region) && results(else_region)).then_some(condition)
}

/// What the conditions of branches are made of: the same value converted
/// to one class twice is one condition, so a tag tested again after a
/// branch on it is the same test, and a sum of tags is false only where
/// each tag is.
struct Conditions {
    /// Each conversion's result, and the value converted.
    converted: HashMap<ValueId, ValueId>,
    /// Each sum or union that is zero only where both its parts are.
    parts: HashMap<ValueId, [ValueId; 2]>,
}

impl Conditions {
    fn of(source: &Program) -> Self {
        let mut converted = HashMap::default();
        let mut joined = Vec::new();
        for (region, _) in source.regions.iter_enumerated() {
            for (op, results) in source.walk(region) {
                match (*op, results) {
                    (Op::Convert { value }, &[result]) => {
                        converted.insert(result, value);
                    }
                    (
                        Op::Binary {
                            op: op @ (Binary::Add | Binary::Or),
                            left,
                            right,
                        },
                        &[result],
                    ) => joined.push((op, result, [left, right])),
                    _ => {}
                }
            }
        }
        let mut conditions = Self {
            converted,
            parts: HashMap::default(),
        };
        for (op, result, [left, right]) in joined {
            let high = |value| conditions.high(source, value);
            let wraps = op == Binary::Add
                && high(left)
                    .zip(high(right))
                    .and_then(|(left, right)| left.checked_add(right))
                    .is_none();
            if !wraps {
                conditions.parts.insert(result, [left, right]);
            }
        }
        conditions
    }

    /// The same name is the same bits.
    fn name(&self, source: &Program, value: ValueId) -> Name {
        let class = source.class(value);
        match self.converted.get(&value) {
            Some(&converted) => Name {
                value: self.cast_from(source, converted),
                class,
            },
            None => Name { value, class },
        }
    }

    /// The value `value` is a cast of, between words and addresses.
    fn cast_from(&self, source: &Program, mut value: ValueId) -> ValueId {
        let is_word = |value| matches!(source.class(value), Class::Word | Class::Address);
        while is_word(value)
            && let Some(&converted) = self.converted.get(&value)
            && is_word(converted)
        {
            value = converted;
        }
        value
    }

    /// The most `value` can be, where its class or a widening says.
    fn high(&self, source: &Program, value: ValueId) -> Option<u64> {
        if let Some(bounds) = source.class(value).facts() {
            return bounds.high;
        }
        let &converted = self.converted.get(&value)?;
        source.class(converted).facts()?.high
    }

    /// How a branch testing `tested`, whose second arm is `else_region`, can
    /// join a run on `condition`.
    fn test(
        &self,
        source: &Program,
        condition: ValueId,
        tested: ValueId,
        else_region: RegionId,
    ) -> Option<Test> {
        if self.name(source, tested) == self.name(source, condition) {
            return Some(Test::Same);
        }
        let part = self.part(source, condition, tested)?;
        // The second arm would be written twice.
        source
            .walk(else_region)
            .next()
            .is_none()
            .then_some(Test::Part(part))
    }

    /// The part of `condition` that tests what `tested` does.
    fn part(&self, source: &Program, condition: ValueId, tested: ValueId) -> Option<Name> {
        let tested = self.name(source, tested);
        self.parts
            .get(&condition)?
            .iter()
            .any(|&part| self.name(source, part) == tested)
            .then_some(tested)
    }
}

/// A value converted to a class, named by what it converts.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Name {
    value: ValueId,
    class: Class,
}

struct Merge {
    /// Each run, by its first branch's first arm.
    runs: HashMap<RegionId, Run>,
    /// The first arms of branches already written as part of a run.
    merged: HashSet<RegionId>,
    /// How many times each value is read, anywhere.
    reads: Vec<u32>,
}

impl Merge {
    /// Which of `all`, what `run` answers, is read after it: what only the
    /// run's later arms read stays inside the merged arms.
    fn kept(&self, source: &Program, run: &Run, all: &[ValueId]) -> Vec<bool> {
        let mut inside = HashMap::default();
        for &Branch {
            then_region,
            else_region,
            ..
        } in &run.branches[1..]
        {
            reads_within(source, then_region, &mut inside);
            reads_within(source, else_region, &mut inside);
        }
        all.iter()
            .map(|value| self.reads[value.index()] > inside.get(value).copied().unwrap_or(0))
            .collect()
    }

    /// The first arm of the merged branch, or its second: each branch's arm
    /// on that side in order, then what they answered that `kept` says is
    /// read after the run.
    fn arm(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, run: &Run, kept: &[bool], arm: Arm) {
        let mut branch_values = Vec::new();
        for branch in &run.branches {
            let values = match (arm, branch.test) {
                (Arm::Then, Test::Part(part)) => {
                    let mut tested = rebuild.value(part.value);
                    if b.class(tested) == Class::Address {
                        tested = b.convert(Class::Word, tested);
                    }
                    if b.class(tested) != part.class {
                        tested = b.convert(part.class, tested);
                    }
                    self.branch(rebuild, b, branch, tested)
                }
                (Arm::Then, Test::Same) => self.copied(rebuild, b, branch.then_region),
                (Arm::Else, _) => self.copied(rebuild, b, branch.else_region),
            };
            // What a later arm reads of this branch is what this arm answered.
            for (&result, &value) in branch.results.iter().zip(&values) {
                rebuild.stands_for(result, value);
            }
            branch_values.extend(values);
        }
        let branch_values: Vec<ValueId> = branch_values
            .into_iter()
            .zip(kept)
            .filter_map(|(value, &kept)| kept.then_some(value))
            .collect();
        b.yield_(&branch_values);
    }

    /// `branch` as it was, testing `tested`, a value of the new program.
    fn branch(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        branch: &Branch,
        tested: ValueId,
    ) -> Vec<ValueId> {
        let classes = rebuild.classes(&branch.results);
        let pass = std::cell::RefCell::new(&mut *self);
        b.if_(
            tested,
            &classes,
            |b| {
                let values = pass.borrow_mut().copied(rebuild, b, branch.then_region);
                b.yield_(&values);
            },
            |b| {
                let values = pass.borrow_mut().copied(rebuild, b, branch.else_region);
                b.yield_(&values);
            },
        )
    }

    /// What `region` does, written into `b`, and the values it answers.
    fn copied(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, region: RegionId) -> Vec<ValueId> {
        let source = rebuild.source();
        for (op, known) in source.walk(region) {
            if !self.op(rebuild, b, *op, known) {
                rebuild.copy(b, *op, known, self);
            }
        }
        let terminator = source
            .region(region)
            .terminator
            .expect("each merged arm must have a terminator");
        rebuild.args(terminator.values)
    }
}

impl Pass for Merge {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, _: &[ValueId]) -> bool {
        let Op::If { then_region, .. } = op else {
            return false;
        };
        if self.merged.contains(&then_region) {
            return true;
        }
        let Some(run) = self.runs.remove(&then_region) else {
            return false;
        };
        let all: Vec<ValueId> = run
            .branches
            .iter()
            .flat_map(|branch| branch.results.iter().copied())
            .collect();
        let kept = self.kept(rebuild.source(), &run, &all);
        let branch_values: Vec<ValueId> = all
            .iter()
            .zip(&kept)
            .filter_map(|(&value, &kept)| kept.then_some(value))
            .collect();
        let classes = rebuild.classes(&branch_values);
        let condition = rebuild.value(run.condition);
        let fresh = {
            let pass = std::cell::RefCell::new(&mut *self);
            b.if_(
                condition,
                &classes,
                |b| pass.borrow_mut().arm(rebuild, b, &run, &kept, Arm::Then),
                |b| pass.borrow_mut().arm(rebuild, b, &run, &kept, Arm::Else),
            )
        };
        for (&was, now) in branch_values.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
        self.merged
            .extend(run.branches[1..].iter().map(|branch| branch.then_region));
        true
    }
}
