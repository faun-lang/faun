//! Moves values that a loop never changes out of its parameters.
//!
//! Lowering a recursive walk to a loop makes every argument a loop parameter,
//! even one that every round passes on unchanged, such as a table's address or
//! a bound. Each round then makes the value again. If the loop has more
//! parameters than there are registers, each round also writes them to memory.
//! The body can read the value from before the loop instead, where it is made
//! and stored once.
//!
//! This runs after legalization, when every claim is written out and a value is
//! just a word or an address. Before that, a value with a claim has to be a
//! loop parameter, because the parameter holds the claim.
//!
//! A parameter is removed if one of these is true:
//!
//! - Every `Continue` passes the parameter itself or its initial value. A
//!   nested branch or loop may choose between the two.
//! - Nothing reads it, or only the arithmetic that computes its next value
//!   does. This happens to a count when the loop tests an index instead.
//! - An earlier parameter starts at the same value and has the same constant
//!   added each round. The body reads that one instead.
//!
//! Removing one parameter can make another removable, so the pass repeats until
//! nothing changes. The computations of removed values stay in place, and
//! pruning decides which of them are safe to delete.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Exit, Op, Program, Range, RegionId, Terminator, ValueId};

/// Returns `source` with the unchanging loop parameters removed.
#[must_use]
pub fn steady(source: &Program) -> Program {
    steady_if_needed(source).unwrap_or_else(|| source.clone())
}

pub(crate) fn steady_if_needed(source: &Program) -> Option<Program> {
    let found = Found::of(source, source.bodies());
    if found.dropped.is_empty() {
        return None;
    }
    let mut pass = Steady {
        dropped: found.dropped,
        loops: Vec::new(),
    };
    Some(rewrite::rebuild(source, &mut pass))
}

struct LoopEntry {
    initial: Vec<ValueId>,
    body: RegionId,
}

/// The value that the body reads for a loop parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Read {
    /// The parameter itself, which is kept.
    Itself,
    /// The parameter's initial value.
    Start,
    /// The earlier parameter at this position, which is always equal.
    Earlier(usize),
}

/// The loop parameters that can be removed.
struct Found {
    dropped: HashMap<RegionId, Vec<Read>>,
    same: Vec<Option<ValueId>>,
    /// The values that each result of a branch or a loop can have.
    choices: HashMap<ValueId, Vec<ValueId>>,
}

/// The most values to follow when tracing where a value came from.
const MOST_FOLLOWED: usize = 32;

impl Found {
    fn of(source: &Program, roots: impl Iterator<Item = RegionId>) -> Self {
        let mut found = Self {
            dropped: HashMap::default(),
            same: vec![None; source.values_count()],
            choices: HashMap::default(),
        };
        let loops: Vec<LoopEntry> = roots
            .flat_map(|body| source.walk_within(body))
            .filter_map(|(op, results)| found.record(source, *op, results))
            .collect();
        let rounds: Vec<Vec<Vec<ValueId>>> = loops
            .iter()
            .map(|entry| source.exits(entry.body, Exit::Continue))
            .collect();
        let reads = Reads::of(source);
        while loops
            .iter()
            .zip(&rounds)
            .fold(false, |changed, (entry, rounds)| {
                found.settle(source, entry, rounds, &reads) || changed
            })
        {}
        found
    }

    /// Records the values that the results of a branch or a loop can have.
    /// Returns an entry if `op` is a loop.
    fn record(&mut self, source: &Program, op: Op, results: &[ValueId]) -> Option<LoopEntry> {
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                // Both arms can yield the same buffer even if one writes to it,
                // because the store stays inside that arm.
                let (a, b) = (source.yielded(then_region)?, source.yielded(else_region)?);
                for ((&x, &y), &result) in a.iter().zip(b).zip(results) {
                    if x == y && source.class(x) == source.class(result) {
                        self.same[result.index()] = Some(x);
                    } else {
                        self.choices.insert(result, vec![x, y]);
                    }
                }
                None
            }
            Op::Loop { initial, body } => {
                let breaks = source.exits(body, Exit::Break);
                for (at, &result) in results.iter().enumerate() {
                    let chosen = breaks.iter().map(|values| values[at]).collect();
                    self.choices.insert(result, chosen);
                }
                Some(LoopEntry {
                    initial: source.values(initial).to_vec(),
                    body,
                })
            }
            _ => None,
        }
    }

    /// Returns the value that is read for `value` once parameters are removed.
    fn canonical(&self, mut value: ValueId) -> ValueId {
        while let Some(same) = self.same[value.index()] {
            value = same;
        }
        value
    }

    /// Returns whether `accepts` holds for every value that `value` can have,
    /// tracing it through branches and loops.
    fn always(&self, value: ValueId, accepts: impl Fn(ValueId) -> bool) -> bool {
        let mut followed = vec![self.canonical(value)];
        let mut at = 0;
        while let Some(&value) = followed.get(at) {
            at += 1;
            if accepts(value) {
                continue;
            }
            let Some(choices) = self.choices.get(&value) else {
                return false;
            };
            for &choice in choices {
                let choice = self.canonical(choice);
                if !followed.contains(&choice) {
                    followed.push(choice);
                }
            }
            if followed.len() > MOST_FOLLOWED {
                return false;
            }
        }
        true
    }

    /// Marks the parameters of one loop that can be removed, and returns
    /// whether there were any. `rounds` has the values that each `Continue`
    /// passes.
    fn settle(
        &mut self,
        source: &Program,
        entry: &LoopEntry,
        rounds: &[Vec<ValueId>],
        reads: &Reads,
    ) -> bool {
        let params = source.values(source.region(entry.body).params);
        let mut changed = false;
        for (at, (&param, &start)) in params.iter().zip(&entry.initial).enumerate() {
            if self.same[param.index()].is_some() {
                continue;
            }
            let start = self.canonical(start);
            let steady = rounds
                .iter()
                .all(|values| self.always(values[at], |passed| passed == param || passed == start));
            let read = if steady || reads.only_by_itself(param, at, rounds) {
                self.same[param.index()] = Some(start);
                Read::Start
            } else if let Some(earlier) = (0..at)
                .find(|&earlier| self.steps_with(source, entry, rounds, reads, [earlier, at]))
            {
                self.same[param.index()] = Some(params[earlier]);
                Read::Earlier(earlier)
            } else {
                continue;
            };
            self.dropped
                .entry(entry.body)
                .or_insert_with(|| vec![Read::Itself; params.len()])[at] = read;
            changed = true;
        }
        changed
    }

    /// Returns whether two parameters start equal and every round adds the same
    /// constant to both. The earlier one must be kept.
    fn steps_with(
        &self,
        source: &Program,
        entry: &LoopEntry,
        rounds: &[Vec<ValueId>],
        reads: &Reads,
        pair: [usize; 2],
    ) -> bool {
        let params = pair.map(|at| source.values(source.region(entry.body).params)[at]);
        let equal = |[x, y]: [ValueId; 2]| {
            let constant = source.constant_value(x);
            source.class(x) == source.class(y)
                && (x == y || constant.is_some() && constant == source.constant_value(y))
        };
        self.same[params[0].index()].is_none()
            && source.class(params[0]) == source.class(params[1])
            && equal(pair.map(|at| self.canonical(entry.initial[at])))
            && rounds.iter().all(|values| {
                let next = pair.map(|at| values[at]);
                let [Some(first), Some(second)] = next.map(|value| reads.added[value.index()])
                else {
                    return false;
                };
                source.class(next[0]) == source.class(next[1])
                    && [first[0], second[0]] == params
                    && equal([first[1], second[1]])
            })
    }
}

/// The number of reads of each value, and the operands of each value that an
/// arithmetic operation computes.
struct Reads {
    counts: Vec<usize>,
    steps: Vec<Option<[ValueId; 2]>>,
    added: Vec<Option<[ValueId; 2]>>,
}

impl Reads {
    fn of(source: &Program) -> Self {
        Self {
            counts: source.use_counts(),
            steps: steps(source, |_| true),
            added: steps(source, |op| op == Binary::Add),
        }
    }

    /// Returns whether the parameter `param` at `at` is only read to compute
    /// its own next value. That value must be passed on only in the same
    /// position.
    fn only_by_itself(&self, param: ValueId, at: usize, rounds: &[Vec<ValueId>]) -> bool {
        if self.counts[param.index()] == 0 {
            return true;
        }
        let Some(stepped) = self.steps_of(param, at, rounds) else {
            return false;
        };
        // The number of times a round passes `value`, in position `at` or in
        // any.
        let passed = |value: ValueId, own: bool| -> usize {
            rounds
                .iter()
                .flat_map(|values| values.iter().enumerate())
                .filter(|&(place, &passed)| passed == value && (!own || place == at))
                .count()
        };
        let reading: usize = stepped
            .iter()
            .filter_map(|&step| self.steps[step.index()])
            .map(|operands| operands.iter().filter(|&&operand| operand == param).count())
            .sum();
        stepped.iter().all(|&step| {
            self.counts[step.index()] == passed(step, true)
                && passed(step, true) == passed(step, false)
        }) && self.counts[param.index()] == reading + passed(param, true)
    }

    /// Returns the operations that compute `param`'s next value. Returns `None`
    /// if a round passes a value that isn't `param` or computed from it.
    fn steps_of(&self, param: ValueId, at: usize, rounds: &[Vec<ValueId>]) -> Option<Vec<ValueId>> {
        let mut stepped: Vec<ValueId> = Vec::new();
        for values in rounds {
            let passed = values[at];
            if passed == param || stepped.contains(&passed) {
                continue;
            }
            if !self.steps[passed.index()]?.contains(&param) {
                return None;
            }
            stepped.push(passed);
        }
        Some(stepped)
    }
}

/// The operands of each value that a `wanted` operation computes.
fn steps(source: &Program, wanted: impl Fn(Binary) -> bool) -> Vec<Option<[ValueId; 2]>> {
    let mut steps = vec![None; source.values_count()];
    for (op, results) in source.ops.iter().zip(&source.results) {
        if let Op::Binary { op, left, right } = *op
            && wanted(op)
            && let [result] = source.values(*results)
        {
            steps[result.index()] = Some([left, right]);
        }
    }
    steps
}

struct Steady {
    dropped: HashMap<RegionId, Vec<Read>>,
    /// The parameters that each enclosing loop removes, innermost last.
    loops: Vec<Option<Vec<bool>>>,
}

impl Pass for Steady {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Loop { initial, body } = op else {
            return false;
        };
        let Some(reads) = self.dropped.get(&body).cloned() else {
            self.loops.push(None);
            rebuild.copy(b, op, results, self);
            self.loops.pop();
            return true;
        };
        let before = started(rebuild, b, initial, body);
        let dropped: Vec<bool> = reads.iter().map(|&read| read != Read::Itself).collect();
        let start = kept(&before, &dropped);
        let held = kept(&rebuild.held(body), &dropped);
        self.loops.push(Some(dropped.clone()));
        let fresh = b.loop_at(&held, &start, &rebuild.classes(results), |b, now| {
            let mut own = within(&before, &dropped, now);
            for (at, &read) in reads.iter().enumerate() {
                if let Read::Earlier(earlier) = read {
                    own[at] = own[earlier];
                }
            }
            rebuild.region(b, body, &own, self);
        });
        self.loops.pop();
        for (&was, now) in results.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        if terminator.exit != Exit::Continue {
            return false;
        }
        let Some(Some(dropped)) = self.loops.last() else {
            return false;
        };
        b.continue_(&kept(&rebuild.args(terminator.values), dropped));
        true
    }
}

/// Returns the initial values of a loop, converted to the classes of its
/// parameters. The body reads these for the removed parameters.
pub(super) fn started(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    initial: Range,
    body: RegionId,
) -> Vec<ValueId> {
    let source = rebuild.source();
    let params = source.values(source.region(body).params);
    rebuild
        .args(initial)
        .into_iter()
        .zip(params)
        .map(|(value, &param)| {
            let class = source.class(param);
            if b.class(value) == class {
                value
            } else {
                b.convert(class, value)
            }
        })
        .collect()
}

/// Returns the `values` of the parameters that are kept.
pub(super) fn kept<T: Copy>(values: &[T], dropped: &[bool]) -> Vec<T> {
    values
        .iter()
        .zip(dropped)
        .filter(|&(_, &goes)| !goes)
        .map(|(&value, _)| value)
        .collect()
}

/// Returns the value that the body reads for each parameter: the one in
/// `before` if the parameter is removed, and otherwise the next one in `now`.
pub(super) fn within(before: &[ValueId], dropped: &[bool], now: &[ValueId]) -> Vec<ValueId> {
    let mut now = now.iter();
    before
        .iter()
        .zip(dropped)
        .map(|(&outside, &goes)| {
            if goes {
                outside
            } else {
                *now.next().expect("a kept parameter")
            }
        })
        .collect()
}
