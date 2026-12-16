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
//! same constant written afresh on each edge. Removing one parameter can
//! expose another, so repeat until nothing changes.

mod ahead;

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Exit, Op, Program, Range, RegionId, Terminator, ValueId};

/// `source` with each loop's unchanging state read from before the loop.
#[must_use]
pub fn steady(source: &Program) -> Program {
    steady_if_needed(source).unwrap_or_else(|| source.clone())
}

pub(crate) fn steady_if_needed(source: &Program) -> Option<Program> {
    plan(source, source.bodies()).map(|mut pass| rewrite::rebuild(source, &mut pass))
}

pub(super) fn plan(
    source: &Program,
    roots: impl Iterator<Item = RegionId>,
) -> Option<impl Pass + '_> {
    let found = Found::of(source, roots);
    if found.dropped.is_empty() {
        return None;
    }
    Some(Steady {
        dropped: found.dropped,
        advance: found.advance,
        loops: Vec::new(),
    })
}

struct LoopEntry {
    initial: Vec<ValueId>,
    body: RegionId,
}

/// Loop parameters that can be replaced by their initial values.
struct Found {
    dropped: HashMap<RegionId, Vec<bool>>,
    advance: HashMap<RegionId, ahead::Advance>,
    same: Vec<Option<ValueId>>,
}

impl Found {
    fn of(source: &Program, roots: impl Iterator<Item = RegionId>) -> Self {
        let mut found = Self {
            dropped: HashMap::default(),
            advance: HashMap::default(),
            same: vec![None; source.values_count()],
        };
        let loops: Vec<LoopEntry> = roots
            .flat_map(|body| source.walk_within(body))
            .filter_map(|(op, _)| match *op {
                Op::Loop { initial, body } => Some(LoopEntry {
                    initial: source.values(initial).to_vec(),
                    body,
                }),
                _ => None,
            })
            .collect();
        let rounds: Vec<Vec<Vec<ValueId>>> = loops
            .iter()
            .map(|entry| continues(source, entry.body))
            .collect();
        while loops
            .iter()
            .zip(&rounds)
            .fold(false, |changed, (entry, rounds)| {
                found.settle(source, entry, rounds) || changed
            })
        {}
        let uses = std::cell::OnceCell::new();
        for (entry, rounds) in loops.iter().zip(&rounds) {
            if let Some(plan) = ahead::find(source, entry.body, rounds, &uses) {
                let dropped = found
                    .dropped
                    .entry(entry.body)
                    .or_insert_with(|| vec![false; entry.initial.len()]);
                if !dropped[plan.at] {
                    found.advance.insert(entry.body, plan);
                }
            }
        }
        found
    }

    /// What `value` is, following what each parameter that goes is.
    fn canonical(&self, mut value: ValueId) -> ValueId {
        while let Some(same) = self.same[value.index()] {
            value = same;
        }
        value
    }

    /// Drop every parameter of the loop of `body`, started with `initial`
    /// and passed `rounds` where it iterates, that each round hands
    /// itself or what started it. Whether any went.
    fn settle(&mut self, source: &Program, entry: &LoopEntry, rounds: &[Vec<ValueId>]) -> bool {
        let params = source.values(source.region(entry.body).params);
        let mut changed = false;
        for (at, (&param, &start)) in params.iter().zip(&entry.initial).enumerate() {
            if self.same[param.index()].is_some() {
                continue;
            }
            let start = self.canonical(start);
            let constant = source.constant_value(start);
            let steady = rounds.iter().all(|values| {
                let passed = self.canonical(values[at]);
                passed == param
                    || passed == start
                    || (constant.is_some()
                        && source.class(start) == source.class(passed)
                        && constant == source.constant_value(passed))
            });
            if steady {
                self.same[param.index()] = Some(start);
                self.dropped
                    .entry(entry.body)
                    .or_insert_with(|| vec![false; params.len()])[at] = true;
                changed = true;
            }
        }
        changed
    }
}

/// What each `Continue` of the loop of `body` hands it: those in its arms,
/// and not those of a loop within it, which iterate that loop.
pub(super) fn continues(source: &Program, body: RegionId) -> Vec<Vec<ValueId>> {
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
        if let Some(exit) = source.region(region).terminator
            && exit.exit == Exit::Continue
        {
            found.push(source.values(exit.values).to_vec());
        }
    }
    found
}

/// The rewrite: each loop started and forwarded without what goes, which
/// its body reads from before it.
struct Steady {
    dropped: HashMap<RegionId, Vec<bool>>,
    advance: HashMap<RegionId, ahead::Advance>,
    /// What each loop being written keeps, innermost last.
    loops: Vec<Option<(Vec<bool>, Option<ahead::Advance>)>>,
}

impl Pass for Steady {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Some(Some((_, Some(plan)))) = self.loops.last()
            && let &[v] = results
            && plan.chain.iter().any(|&(_, x)| x == v)
        {
            if v == plan.first {
                rebuild.stands_for(v, rebuild.value(plan.param));
            }
            return true;
        }
        let Op::Loop { initial, body } = op else {
            return false;
        };
        let Some(dropped) = self.dropped.get(&body).cloned() else {
            self.loops.push(None);
            rebuild.copy(b, op, results, self);
            self.loops.pop();
            return true;
        };
        let mut before = started(rebuild, b, initial, body);
        let advance = self.advance.remove(&body);
        if let Some(plan) = &advance {
            rebuild.stands_for(plan.param, before[plan.at]);
            for &(op, v) in &plan.chain {
                rebuild.copy(b, op, &[v], self);
            }
            before[plan.at] = rebuild.value(plan.first);
        }
        let start: Vec<ValueId> = kept(&before, &dropped);
        self.loops.push(Some((dropped.clone(), advance)));
        let fresh = b.loop_(&start, &rebuild.classes(results), |b, now| {
            let own = within(&before, &dropped, now);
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
        let Some(Some((dropped, advance))) = self.loops.last() else {
            return false;
        };
        let mut args = rebuild.args(terminator.values);
        if let Some(plan) = advance {
            args[plan.at] = rebuild.value(plan.second);
        }
        b.continue_(&kept(&args, dropped));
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
