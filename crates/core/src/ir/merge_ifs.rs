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

use rustc_hash::FxHashMap as HashMap;

use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Class, Op, Program, RegionId, ValueId};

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
            merged: vec![false; source.values_count()],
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
    then_region: RegionId,
    else_region: RegionId,
    results: Vec<ValueId>,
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
/// first branch's first result: a run whose first branch answers nothing is
/// left as it is.
fn runs(source: &Program, limits: Limits) -> HashMap<ValueId, Run> {
    let mut found = HashMap::default();
    for (region, _) in source.regions.iter_enumerated() {
        let ops: Vec<_> = source.walk(region).collect();
        let mut at = 0;
        while at < ops.len() {
            let Some(condition) = branch_on(source, ops[at].0) else {
                at += 1;
                continue;
            };
            let mut members = vec![at];
            let mut branch_values = ops[at].1.len();
            while let Some(next) = next_branch(
                source,
                &ops,
                members[members.len() - 1],
                condition,
                limits.small,
            ) && branch_values + ops[next].1.len() <= limits.transfers
            {
                branch_values += ops[next].1.len();
                members.push(next);
            }
            if members.len() > 1
                && let Some(&first) = ops[at].1.first()
            {
                let branches = members
                    .iter()
                    .map(|&member| arms(ops[member].0, ops[member].1))
                    .collect();
                let run = Run {
                    condition,
                    branches,
                };
                found.insert(first, run);
            }
            at = members[members.len() - 1] + 1;
        }
    }
    found
}

/// The branch on `condition` after the one at `last`, with nothing between
/// them but calculations it does not read: they give the same after it.
fn next_branch(
    source: &Program,
    ops: &[(&Op, &[ValueId])],
    last: usize,
    condition: ValueId,
    small: u64,
) -> Option<usize> {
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
    // A branch answering nothing has no result to mark it as merged.
    if branch_on(source, ops[next].0) != Some(condition) || ops[next].1.is_empty() {
        return None;
    }
    if gap > 0 {
        let mut read = HashMap::default();
        reads_within(source, then_region, &mut read);
        reads_within(source, else_region, &mut read);
        let between = &ops[last + 1..next];
        let results = between
            .iter()
            .flat_map(|&(_, results)| results.iter().copied());
        // An arm may give up a natural, which what is between must not
        // then read.
        let naturals = between
            .iter()
            .flat_map(|&(op, _)| source.operands(op))
            .filter(|&value| source.class(value) == Class::Natural);
        if results
            .chain(naturals)
            .any(|value| read.contains_key(&value))
        {
            return None;
        }
    }
    Some(next)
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
fn arms(op: &Op, results: &[ValueId]) -> Branch {
    let Op::If {
        then_region,
        else_region,
        ..
    } = *op
    else {
        unreachable!("a run is of branches");
    };
    Branch {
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

struct Merge {
    /// Each run, by its first branch's first result.
    runs: HashMap<ValueId, Run>,
    /// The results of branches already written as part of a run.
    merged: Vec<bool>,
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
        let source = rebuild.source();
        let mut branch_values = Vec::new();
        for branch in &run.branches {
            let region = match arm {
                Arm::Then => branch.then_region,
                Arm::Else => branch.else_region,
            };
            for (op, known) in source.walk(region) {
                if !self.op(rebuild, b, *op, known) {
                    rebuild.copy(b, *op, known, self);
                }
            }
            let terminator = source
                .region(region)
                .terminator
                .expect("each merged arm must have a terminator");
            let values = rebuild.args(terminator.values);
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
}

impl Pass for Merge {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if !results.is_empty() && results.iter().all(|value| self.merged[value.index()]) {
            return true;
        }
        if !matches!(op, Op::If { .. }) {
            return false;
        }
        let Some(run) = results.first().and_then(|first| self.runs.remove(first)) else {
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
        for was in all {
            self.merged[was.index()] = true;
        }
        true
    }
}
