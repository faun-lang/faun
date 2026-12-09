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
//! itself or what started it. That can make another one so, a loop handing
//! a parameter one it no longer carries, so it is asked again until nothing
//! more goes.

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Exit, Op, Program, Range, RegionId, Terminator, ValueId};

/// `source` with each loop's unchanging state read from before the loop.
#[must_use]
pub fn steady(source: &Program) -> Program {
    let found = Found::of(source);
    if found.dropped.is_empty() {
        return source.clone();
    }
    rewrite::rebuild(
        source,
        &mut Steady {
            dropped: found.dropped,
            loops: Vec::new(),
        },
    )
}

struct LoopEntry {
    initial: Vec<ValueId>,
    body: RegionId,
}

/// Loop parameters that can be replaced by their initial values.
struct Found {
    dropped: HashMap<RegionId, Vec<bool>>,
    same: Vec<Option<ValueId>>,
}

impl Found {
    fn of(source: &Program) -> Self {
        let mut found = Self {
            dropped: HashMap::default(),
            same: if source.word().bits() >= 32 {
                forwarded(source)
            } else {
                vec![None; source.values_count()]
            },
        };
        let loops: Vec<LoopEntry> = source
            .functions()
            .iter()
            .filter_map(super::Function::body)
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
            let steady = rounds.iter().all(|values| {
                let passed = self.canonical(values[at]);
                passed == param || passed == start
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

fn forwarded(source: &Program) -> Vec<Option<ValueId>> {
    let mut same = vec![None; source.values_count()];
    let yielded = |arm| {
        let exit = source.region(arm).terminator?;
        (exit.exit == Exit::Yield).then(|| source.values(exit.values))
    };
    for (region, _) in source.regions.iter_enumerated() {
        for (op, results) in source.walk(region) {
            let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            else {
                continue;
            };
            let (then, otherwise) = (yielded(then_region), yielded(else_region));
            let Some(first) = then.or(otherwise) else {
                continue;
            };
            let second = otherwise.unwrap_or(first);
            for (&result, (&first, &second)) in results.iter().zip(first.iter().zip(second)) {
                if first == second {
                    same[result.index()] = Some(first);
                }
            }
        }
    }
    same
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
    /// What each loop being written keeps, innermost last.
    loops: Vec<Option<Vec<bool>>>,
}

impl Pass for Steady {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Loop { initial, body } = op else {
            return false;
        };
        let Some(dropped) = self.dropped.get(&body).cloned() else {
            self.loops.push(None);
            rebuild.copy(b, op, results, self);
            self.loops.pop();
            return true;
        };
        let before = started(rebuild, b, initial, body);
        let start: Vec<ValueId> = kept(&before, &dropped);
        self.loops.push(Some(dropped.clone()));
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
