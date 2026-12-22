//! What a loop hands itself unchanged, read from before the loop instead.
//!
//! A walk lowered to a loop carries every parameter round, those it hands
//! itself as they came among them: a record of settings, a table's address,
//! a bound. Carried, each is made afresh where the loop starts every time
//! round, so a register allocator that has to keep it in memory writes it
//! there every time round as well, and a loop holding more of them than
//! there are registers stores them all each round to read a few back. Read
//! from where it was made before the loop, it is the same value, made once,
//! and kept in memory, if it must be, by one store before the loop.
//!
//! This runs once legalization has written every claim out, so a value is
//! a word or an address and nothing more: reading one from before the loop
//! rather than through its state changes nothing but where it is held.
//! Before that, a value holding a claim has to iterate in the state, which
//! is what holds the claim.
//!
//! A parameter goes where every `Continue` of its loop hands it either
//! itself or what started it. A tag or an unused field of a sum may be the
//! same constant written afresh on each edge. A branch or a loop within may
//! choose between them, as an append does that grows its buffer or not and
//! starts at nought in both. Removing one parameter can
//! expose another, so repeat until nothing changes. A parameter with no readers
//! can also go, even if its value changes, and so can one read only by the
//! arithmetic making its next value, as a count left behind once a loop
//! tests an index instead. One that starts and steps as an earlier one does
//! is read from that one, as where a walk numbers items and counts them too.
//! Its incoming computations stay in place until pruning decides which ones
//! are safe to remove.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Exit, Op, Program, Range, RegionId, Terminator, ValueId};

/// `source` with each loop's unchanging state read from before the loop.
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
        constants: found.constant_results(source),
        dropped: found.dropped,
        loops: Vec::new(),
    };
    Some(rewrite::rebuild(source, &mut pass))
}

struct LoopEntry {
    initial: Vec<ValueId>,
    body: RegionId,
}

/// What the body reads for a loop parameter.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Read {
    /// The parameter, which stays.
    Itself,
    /// What started it.
    Start,
    /// The earlier parameter of the loop at this position, always equal to it.
    Earlier(usize),
}

/// Loop parameters that can be replaced by their initial values or by one
/// another.
struct Found {
    dropped: HashMap<RegionId, Vec<Read>>,
    same: Vec<Option<ValueId>>,
    /// The values each result of a branch or a loop is chosen from.
    choices: HashMap<ValueId, Vec<ValueId>>,
    /// The values each parameter of a loop is chosen from, over the rounds.
    rounds: HashMap<ValueId, Vec<ValueId>>,
}

/// The most values followed to where one came from.
const MOST_FOLLOWED: usize = 32;

impl Found {
    fn of(source: &Program, roots: impl Iterator<Item = RegionId>) -> Self {
        let mut found = Self {
            dropped: HashMap::default(),
            same: vec![None; source.values_count()],
            choices: HashMap::default(),
            rounds: HashMap::default(),
        };
        let loops: Vec<LoopEntry> = roots
            .flat_map(|body| source.walk_within(body))
            .filter_map(|(op, results)| found.record(source, *op, results))
            .collect();
        let rounds: Vec<Vec<Vec<ValueId>>> = loops
            .iter()
            .map(|entry| continues(source, entry.body))
            .collect();
        for (entry, rounds) in loops.iter().zip(&rounds) {
            let params = source.values(source.region(entry.body).params);
            for (at, &param) in params.iter().enumerate() {
                let passed = rounds.iter().map(|values| values[at]);
                let chosen = passed.chain([entry.initial[at]]).collect();
                found.rounds.insert(param, chosen);
            }
        }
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

    /// Note what the results of a branch or a loop are chosen from, and return
    /// how the loop is entered.
    fn record(&mut self, source: &Program, op: Op, results: &[ValueId]) -> Option<LoopEntry> {
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                // Both arms can forward the same buffer even when one
                // writes to it. The store stays inside its arm.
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
                let breaks = leaves(source, body, Exit::Break);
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

    /// What `value` is, following what each parameter that goes is.
    fn canonical(&self, mut value: ValueId) -> ValueId {
        while let Some(same) = self.same[value.index()] {
            value = same;
        }
        value
    }

    /// Whether every value `value` can be is one `accepts` does, following
    /// the branches and loops it was chosen by. A parameter of a loop can be
    /// what an instruction computed in an earlier round, so it is followed
    /// only where `constant` says that every value accepted is a constant.
    fn always(
        &self,
        value: ValueId,
        constant: bool,
        mut accepts: impl FnMut(ValueId) -> bool,
    ) -> bool {
        let mut followed = vec![self.canonical(value)];
        let mut at = 0;
        while let Some(&value) = followed.get(at) {
            at += 1;
            if accepts(value) {
                continue;
            }
            let over_rounds = || self.rounds.get(&value).filter(|_| constant);
            let Some(choices) = self.choices.get(&value).or_else(over_rounds) else {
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

    /// The results of branches and loops that are one constant whichever
    /// way they are left, now that parameters read what started them.
    fn constant_results(&self, source: &Program) -> HashMap<ValueId, u64> {
        let results = source.results.iter().flat_map(|&run| source.values(run));
        results
            .filter(|result| self.choices.contains_key(result))
            .filter(|&&result| !source.class(result).is_object())
            .filter_map(|&result| {
                let mut only = None;
                let constant = self.always(result, true, |value| {
                    source
                        .constant_value(value)
                        .is_some_and(|number| *only.get_or_insert(number) == number)
                });
                Some((result, only.filter(|_| constant)?))
            })
            .collect()
    }

    /// Drop every parameter of the loop of `body`, started with `initial`
    /// and passed `rounds` where it iterates, that each round hands
    /// itself or what started it. Whether any went.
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
            let constant = source.constant_value(start);
            let steady = rounds.iter().all(|values| {
                self.always(values[at], constant.is_some(), |passed| {
                    passed == param
                        || passed == start
                        || (constant.is_some() && constant == source.constant_value(passed))
                })
            });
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

    /// Whether the later of `pair` starts as the earlier does and every
    /// round adds the same constant to each. The earlier has to stay.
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

/// Who reads each value: how many times, and for a value an arithmetic
/// step makes, the operands of that step.
struct Reads {
    counts: Vec<usize>,
    steps: Vec<Option<[ValueId; 2]>>,
    /// The operands of each sum.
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

    /// Whether nothing reads `param`, the parameter at `at`, but what makes
    /// its own next value, which only its own place of each round reads: a
    /// count down nothing tests, say. Nothing else needs it to iterate.
    fn only_by_itself(&self, param: ValueId, at: usize, rounds: &[Vec<ValueId>]) -> bool {
        if self.counts[param.index()] == 0 {
            return true;
        }
        let Some(stepped) = self.steps_of(param, at, rounds) else {
            return false;
        };
        // How many times each round passes `value`, in its own place and in all.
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

    /// The steps each round makes `param`'s next value by, if each round
    /// passes it on unchanged or made by a step reading it.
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

/// The operands of each value a step of a `wanted` operation makes.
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

/// What each `Continue` of the loop of `body` hands it: those in its arms,
/// and not those of a loop within it, which iterate that loop.
pub(super) fn continues(source: &Program, body: RegionId) -> Vec<Vec<ValueId>> {
    leaves(source, body, Exit::Continue)
}

/// What each `exit` of the loop of `body` carries.
fn leaves(source: &Program, body: RegionId, exit: Exit) -> Vec<Vec<ValueId>> {
    let mut found = Vec::new();
    let mut regions = vec![body];
    while let Some(region) = regions.pop() {
        for (op, _) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                regions.extend([then_region, else_region]);
            }
        }
        if let Some(terminator) = source.region(region).terminator
            && terminator.exit == exit
        {
            found.push(source.values(terminator.values).to_vec());
        }
    }
    found
}

/// The rewrite: each loop started and forwarded without what goes, which
/// its body reads from before it.
struct Steady {
    dropped: HashMap<RegionId, Vec<Read>>,
    /// The results that are one constant.
    constants: HashMap<ValueId, u64>,
    /// What each loop being written keeps, innermost last.
    loops: Vec<Option<Vec<bool>>>,
}

impl Steady {
    fn read_constants(&self, rebuild: &Rebuild<'_>, b: &mut Builder, results: &[ValueId]) {
        for result in results {
            if let Some(&number) = self.constants.get(result) {
                let constant = b.constant(rebuild.source().class(*result), number);
                rebuild.stands_for(*result, constant);
            }
        }
    }
}

impl Pass for Steady {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Loop { initial, body } = op else {
            if !matches!(op, Op::If { .. }) {
                return false;
            }
            rebuild.copy(b, op, results, self);
            self.read_constants(rebuild, b, results);
            return true;
        };
        let Some(reads) = self.dropped.get(&body).cloned() else {
            self.loops.push(None);
            rebuild.copy(b, op, results, self);
            self.loops.pop();
            self.read_constants(rebuild, b, results);
            return true;
        };
        let before = started(rebuild, b, initial, body);
        let dropped: Vec<bool> = reads.iter().map(|&read| read != Read::Itself).collect();
        let start: Vec<ValueId> = kept(&before, &dropped);
        self.loops.push(Some(dropped.clone()));
        let fresh = b.loop_(&start, &rebuild.classes(results), |b, now| {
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
        self.read_constants(rebuild, b, results);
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

/// What starts the loop of `body`, each at the class the loop holds it at,
/// which is what its body reads where a parameter goes.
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

/// The values whose parameters stay.
pub(super) fn kept(values: &[ValueId], dropped: &[bool]) -> Vec<ValueId> {
    values
        .iter()
        .zip(dropped)
        .filter(|&(_, &goes)| !goes)
        .map(|(&value, _)| value)
        .collect()
}

/// What the body reads for each parameter of a loop started with `before`:
/// what started it where it goes, and the loop's own `now` where it stays.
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
