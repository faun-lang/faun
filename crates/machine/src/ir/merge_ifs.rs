//! A run of branches on one condition, taken as one branch.
//!
//! Lowering writes a branch for each value an arm answers, so a lookup that
//! can miss -- a read past an end answering a default -- asks its condition
//! twice, or more, in a row: once for the element, once for the result
//! built from it. Each branch is a test and a jump, and a condition read by
//! more than one is evaluated into a register a target then tests, rather
//! than branched on where it is asked.
//!
//! Branches on one condition, one after another, each arm of which answers
//! rather than leaving, are one branch: its first arm does what each first
//! arm did, in order, and its second what each second arm did, each reading
//! what those before it answered there. A branch on whether the condition is
//! zero joins the run with its arms the other way round: a division of a
//! natural asks whether its tag is clear, and the release after it whether
//! the tag is set. So does one on whether nothing is left of a length less
//! an index, which a read past an end asks, after one on whether the index
//! is less than the length, which a write asks. What the program does is
//! the same, with one test and one jump. What an earlier branch answered
//! that only later arms of its run read is not answered by the merged
//! branch, so nothing holds it longer than it was held.
//!
//! A few calculations between two branches that the later one does not read
//! stay after the merged branch. Anything else between them is written in
//! both arms, where it stays in order: an element read, changed and written
//! back asks once whether it is there. Only a machine with room for code
//! writes anything twice, and only as much as [`CARRIED`].

use std::rc::Rc;

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, FunctionId, Op, Program, RegionId, Relation, ValueId};

/// `source` with each run of branches on one condition merged into one.
///
/// A merged branch answers no more than `transfers` values: a run
/// answering more is merged a stretch at a time, each within it. A natural
/// of `word_bits` or more needs memory.
#[must_use]
pub fn merge_ifs(source: &Program, transfers: usize, word_bits: u16) -> Program {
    let limits = Limits {
        word_bits,
        transfers,
        small: super::natural::half(word_bits),
        // A small machine cannot spare the size.
        carried: if word_bits >= 32 { CARRIED } else { 0 },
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
            carried: HashSet::default(),
            reads: reads(source),
        },
    )
}

#[derive(Clone, Copy)]
struct Limits {
    word_bits: u16,
    /// How many values a merged branch may answer.
    transfers: usize,
    /// The least natural that is allocated.
    small: u64,
    /// How many operations a run may write twice.
    carried: usize,
}

struct Branch {
    /// What stood before it that it reads, which each arm does first.
    carried: Vec<(Op, Vec<ValueId>)>,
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
    /// The opposite of the run's condition: its arms are the run's the other
    /// way round.
    Opposite,
    /// A part of the run's condition, false wherever the condition is. The
    /// branch stays a branch in the merged first arm, testing the part
    /// again from what it is made of so the part is not held past the
    /// first test; its second arm, which does nothing, is all it adds to
    /// the merged second.
    Part(Name),
}

impl Branch {
    /// What it adds to what its run answers.
    fn answered(&self) -> impl Iterator<Item = ValueId> {
        let carried = self.carried.iter().flat_map(|(_, results)| results);
        carried.chain(&self.results).copied()
    }
}

struct Run {
    condition: ValueId,
    branches: Vec<Branch>,
}

/// A branch of a run being found.
struct Member {
    at: usize,
    test: Test,
    /// The operations since the run's first branch that it takes into the
    /// arms with it.
    carried: Vec<usize>,
}

#[derive(Clone, Copy)]
enum Arm {
    Then,
    Else,
}

/// How many calculations may stand between two branches of a run.
const GAP: usize = 8;

/// How many operations a run may write in both of its arms so that a later
/// branch joins it.
const CARRIED: usize = 24;

/// Every run of two or more branches on one condition, each arm of which
/// answers and which together answer at most `transfers` values, by the
/// first branch's first arm.
fn runs(source: &Program, limits: Limits) -> HashMap<RegionId, Rc<Run>> {
    let conditions = Conditions {
        source,
        word_bits: limits.word_bits,
        definitions: std::cell::OnceCell::new(),
    };
    let mut ops = Vec::new();
    let mut found = HashMap::default();
    for (region, _) in source.regions.iter_enumerated() {
        let branch = |op: &&Op| matches!(op, Op::If { .. });
        if source.ops(region).iter().filter(branch).nth(1).is_none() {
            continue;
        }
        ops.clear();
        ops.extend(source.walk(region));
        let mut at = 0;
        while at < ops.len() {
            let Some(condition) = branch_on(source, ops[at].0) else {
                at += 1;
                continue;
            };
            let members = members(source, &conditions, &ops, at, condition, limits);
            let last = members.last().map_or(at, |member| member.at);
            if members.len() > 1 {
                let branches: Vec<Branch> =
                    members.iter().map(|member| arms(&ops, member)).collect();
                let first = branches[0].then_region;
                let run = Run {
                    condition,
                    branches,
                };
                found.insert(first, Rc::new(run));
            }
            at = last + 1;
        }
    }
    found
}

/// The branches of the run on `condition` whose first is at `first`.
fn members(
    source: &Program,
    conditions: &Conditions<'_>,
    ops: &[(&Op, &[ValueId])],
    first: usize,
    condition: ValueId,
    limits: Limits,
) -> Vec<Member> {
    let mut run = Growing {
        source,
        ops,
        limits,
        members: vec![Member {
            at: first,
            test: Test::Same,
            carried: Vec::new(),
        }],
        left: Vec::new(),
        answered: ops[first].1.len(),
        budget: limits.carried,
    };
    while run.next(conditions, condition).is_some() {}
    run.members
}

/// A run whose branches are being found.
struct Growing<'a> {
    source: &'a Program,
    ops: &'a [(&'a Op, &'a [ValueId])],
    limits: Limits,
    members: Vec<Member>,
    /// The calculations between its branches that none of them reads. The
    /// merged branch stands before every one of them.
    left: Vec<usize>,
    /// How many values the merged branch answers.
    answered: usize,
    /// How many operations more it may write twice.
    budget: usize,
}

impl Growing<'_> {
    /// Add the next branch on `condition`, or on a part of it, if what
    /// stands before it can stay after the merged branch or go into its arms.
    fn next(&mut self, conditions: &Conditions<'_>, condition: ValueId) -> Option<()> {
        let last = self.members.last()?.at;
        let mut reach = GAP + self.budget;
        let mut at = last + 1;
        let test = loop {
            let op = *self.ops.get(at)?.0;
            if let Op::If { else_region, .. } = op
                && let Some(tested) = branch_on(self.source, &op)
                && let Some(test) = conditions.test(condition, tested, else_region)
            {
                break test;
            }
            reach = reach.checked_sub(self.weight(&op)?)?;
            at += 1;
        };
        let mut between = std::mem::take(&mut self.left);
        between.extend(last + 1..at);
        let carried = self.carried(&between, at);
        for &at in &carried {
            // Nothing names an operation without a result to leave it out
            // where it was.
            let (op, results) = self.ops[at];
            if results.is_empty() && !matches!(op, Op::If { .. }) {
                return None;
            }
            self.budget = self.budget.checked_sub(self.weight(op)?)?;
            self.answered += results.len();
        }
        self.answered += self.ops[at].1.len();
        if self.answered > self.limits.transfers {
            return None;
        }
        between.retain(|at| !carried.contains(at));
        self.left = between;
        self.members.push(Member { at, test, carried });
        Some(())
    }

    /// Which of `between` the branch at `at` takes into the arms with it:
    /// what does more than calculate, and what it or another of them reads.
    /// An arm may give up a natural, so a calculation reading one the arms
    /// do goes with them.
    fn carried(&self, between: &[usize], at: usize) -> Vec<usize> {
        // Its condition goes, so what works that out alone can stay.
        let mut read = HashMap::default();
        if let Op::If {
            then_region,
            else_region,
            ..
        } = *self.ops[at].0
        {
            reads_within(self.source, then_region, &mut read);
            reads_within(self.source, else_region, &mut read);
        }
        let mut carried = Vec::new();
        for &at in between.iter().rev() {
            let (op, results) = self.ops[at];
            let operands = self.source.operands(op);
            let naturals = operands
                .into_iter()
                .filter(|&value| self.source.class(value) == Class::Natural);
            if !is_calculation(self.source, op, results, self.limits.small)
                || (results.iter().copied())
                    .chain(naturals)
                    .any(|value| read.contains_key(&value))
            {
                reads_of(self.source, op, &mut read);
                carried.push(at);
            }
        }
        carried.reverse();
        carried
    }

    /// How many operations writing `op` again writes, unless it is one to
    /// write once.
    fn weight(&self, op: &Op) -> Option<usize> {
        match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region]
                .iter()
                .flat_map(|&region| self.source.walk(region))
                .map(|(op, _)| self.weight(op))
                .sum::<Option<usize>>()
                .map(|inner| inner + 1),
            Op::Loop { .. } | Op::Frame { .. } => None,
            _ => Some(1),
        }
    }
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
        | Op::Count { .. }
        | Op::Truncate { .. } => true,
        Op::Convert { value } => {
            let is_natural = |&result: &ValueId| source.class(result) == Class::Natural;
            let high = source.class(value).facts().and_then(|facts| facts.high);
            !results.iter().any(is_natural) || high.is_some_and(|high| high < small)
        }
        _ => false,
    }
}

/// What `member` of a run over `ops` adds to it.
fn arms(ops: &[(&Op, &[ValueId])], member: &Member) -> Branch {
    let (
        &Op::If {
            then_region,
            else_region,
            ..
        },
        results,
    ) = ops[member.at]
    else {
        unreachable!("a run is of branches");
    };
    let carried = (member.carried.iter())
        .map(|&at| (*ops[at].0, ops[at].1.to_vec()))
        .collect();
    Branch {
        carried,
        test: member.test,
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
        reads_of(source, op, reads);
    }
    if let Some(terminator) = source.region(region).terminator {
        for &value in source.values(terminator.values) {
            *reads.entry(value).or_default() += 1;
        }
    }
}

/// How many times each value is read by `op` and in what it holds.
fn reads_of(source: &Program, op: &Op, reads: &mut HashMap<ValueId, u32>) {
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
struct Conditions<'a> {
    source: &'a Program,
    word_bits: u16,
    definitions: std::cell::OnceCell<Definitions<'a>>,
}

impl Conditions<'_> {
    // Equal IDs need no lookup. Only index definitions when a pair of
    // different tests could merge, then inspect just the values they read.
    fn definition(&self, value: ValueId) -> Option<Op> {
        self.definitions
            .get_or_init(|| self.source.definitions())
            .op(value)
    }

    fn converted(&self, value: ValueId) -> Option<ValueId> {
        match self.definition(value)? {
            Op::Convert { value } => Some(value),
            _ => None,
        }
    }

    /// The same name is the same bits.
    fn name(&self, value: ValueId) -> Name {
        let class = self.source.class(value);
        let value = self
            .converted(value)
            .map_or(value, |from| self.cast_from(from));
        Name { value, class }
    }

    /// The value `value` is a cast of, between words and addresses.
    fn cast_from(&self, mut value: ValueId) -> ValueId {
        let is_word = |value| matches!(self.source.class(value), Class::Word | Class::Address);
        while is_word(value)
            && let Some(converted) = self.converted(value)
            && is_word(converted)
        {
            value = converted;
        }
        value
    }

    /// The most `value` can be, where its class or a widening says.
    fn high(&self, value: ValueId) -> Option<u64> {
        if let Some(bounds) = self.source.class(value).facts() {
            return bounds.high;
        }
        let converted = self.converted(value)?;
        self.source.class(converted).facts()?.high
    }

    /// How a branch testing `tested`, whose second arm is `else_region`, can
    /// join a run on `condition`.
    fn test(&self, condition: ValueId, tested: ValueId, else_region: RegionId) -> Option<Test> {
        if tested == condition {
            return Some(Test::Same);
        }
        let (asked, held) = self.asked(condition);
        let (again, held_again) = self.asked(tested);
        if asked == again {
            return Some(if held == held_again {
                Test::Same
            } else {
                Test::Opposite
            });
        }
        let part = self.part(condition, tested)?;
        // The second arm would be written twice.
        self.source
            .walk(else_region)
            .next()
            .is_none()
            .then_some(Test::Part(part))
    }

    /// What a branch on `condition` asks, and whether it takes its first arm
    /// where that holds.
    fn asked(&self, condition: ValueId) -> (Question, bool) {
        let less = |first, second| Question::Less([first, second].map(|value| self.number(value)));
        match self.definition(condition) {
            Some(Op::Compare {
                relation: Relation::Less,
                left,
                right,
            }) => (less(left, right), true),
            // Something is left of one number less another only where the
            // other is less.
            Some(Op::Binary {
                op: Binary::Monus,
                left,
                right,
            }) => (less(right, left), true),
            Some(Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            }) if self.is_zero(right) => self.opposite(left),
            Some(Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            }) if self.is_zero(left) => self.opposite(right),
            _ => (Question::Nonzero(self.name(condition)), true),
        }
    }

    fn opposite(&self, condition: ValueId) -> (Question, bool) {
        let (question, held) = self.asked(condition);
        (question, !held)
    }

    /// The value whose number `value` is, past each conversion that takes
    /// nothing off it.
    fn number(&self, mut value: ValueId) -> ValueId {
        while let Some(converted) = self.converted(value)
            && self.keeps(self.source.class(value), self.source.class(converted))
        {
            value = converted;
        }
        value
    }

    /// Whether a value of class `class` holds every number of class `from`.
    fn keeps(&self, class: Class, from: Class) -> bool {
        let width = |class: Class| match class {
            Class::Word | Class::Address => Some(self.word_bits),
            class => class.width(),
        };
        let high = from.facts().and_then(|facts| facts.high);
        match (width(class), width(from)) {
            (Some(kept), Some(width)) => {
                kept >= width || high.is_some_and(|high| high >> kept == 0)
            }
            _ => false,
        }
    }

    fn is_zero(&self, value: ValueId) -> bool {
        matches!(self.definition(value), Some(Op::Constant { value: 0 }))
    }

    /// The part of `condition` that tests what `tested` does.
    fn part(&self, condition: ValueId, tested: ValueId) -> Option<Name> {
        let Op::Binary {
            op: op @ (Binary::Add | Binary::Or),
            left,
            right,
        } = self.definition(condition)?
        else {
            return None;
        };
        // A wrapping sum can be zero with two nonzero parts.
        if op == Binary::Add {
            self.high(left)?.checked_add(self.high(right)?)?;
        }
        let tested = self.name(tested);
        [left, right]
            .iter()
            .any(|&part| self.name(part) == tested)
            .then_some(tested)
    }
}

/// What a branch asks, however its condition is spelled.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Question {
    /// Whether the first number is less than the second.
    Less([ValueId; 2]),
    Nonzero(Name),
}

/// A value converted to a class, named by what it converts.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Name {
    value: ValueId,
    class: Class,
}

struct Merge {
    /// Each run, by its first branch's first arm.
    runs: HashMap<RegionId, Rc<Run>>,
    /// The first arms of branches already written as part of a run.
    merged: HashSet<RegionId>,
    /// The first results of what a run already wrote in its arms.
    carried: HashSet<ValueId>,
    /// How many times each value is read, anywhere.
    reads: Vec<u32>,
}

impl Merge {
    /// Which of `all`, what `run` answers, is read after it: what only the
    /// run's later arms read stays inside the merged arms.
    fn kept(&self, source: &Program, run: &Run, all: &[ValueId]) -> Vec<bool> {
        let mut inside = HashMap::default();
        for branch in &run.branches[1..] {
            for (op, _) in &branch.carried {
                reads_of(source, op, &mut inside);
            }
            reads_within(source, branch.then_region, &mut inside);
            reads_within(source, branch.else_region, &mut inside);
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
            for (op, results) in &branch.carried {
                rebuild.copy(b, *op, results, self);
                branch_values.extend(results.iter().map(|&result| rebuild.value(result)));
            }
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
                (Arm::Then, Test::Same) | (Arm::Else, Test::Opposite) => {
                    self.copied(rebuild, b, branch.then_region)
                }
                (Arm::Else, Test::Same | Test::Part(_)) | (Arm::Then, Test::Opposite) => {
                    self.copied(rebuild, b, branch.else_region)
                }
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

    /// Write no more what `run` did in its arms where it was.
    fn leave_out(&mut self, run: &Run) {
        for branch in &run.branches[1..] {
            self.merged.insert(branch.then_region);
            for (op, results) in &branch.carried {
                self.carried.extend(results.first());
                if let Op::If { then_region, .. } = *op {
                    self.merged.insert(then_region);
                }
            }
        }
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
    fn keeps(&self, source: &Program, _: FunctionId, body: RegionId) -> bool {
        !source.every(body).any(
            |op| matches!(op, Op::If { then_region, .. } if self.runs.contains_key(then_region)),
        )
    }

    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, known: &[ValueId]) -> bool {
        if known
            .first()
            .is_some_and(|result| self.carried.contains(result))
        {
            return true;
        }
        let Op::If { then_region, .. } = op else {
            return false;
        };
        if self.merged.contains(&then_region) {
            return true;
        }
        let Some(run) = self.runs.get(&then_region).cloned() else {
            return false;
        };
        let all: Vec<ValueId> = run.branches.iter().flat_map(Branch::answered).collect();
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
        self.leave_out(&run);
        true
    }
}
