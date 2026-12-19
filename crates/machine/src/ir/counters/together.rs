//! Two counters a loop steps up together are one counter and a difference.
//!
//! A walk over two lists at once, such as a zip or an enumeration, carries
//! a position in each and steps both by the same number each round:
//!
//! ```text
//! loop(i = a, j = b):                     d = b - a
//!   read base + j * 4                      loop(i = a):
//!   if j == end then done                    read (base + d * 4) + i * 4
//!   else continue(i + 1, j + 1)              if i == end - d then done
//!                                            else continue(i + 1)
//! ```
//!
//! `j - i` never changes, so `j` is `i + d` on every round. `j` is a word,
//! and each sum of it, its scaled copies and the tests of it wrap at the
//! word, so the same sums of `i` and `d` wrap alike. Where `j` is read only
//! by its own step, scaled, added to a value from before the loop or
//! compared with one, each such value takes `d` in once before the loop,
//! and the loop carries one register fewer.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::super::definitions::Definitions;
use super::super::rewrite::{self, Pass, Rebuild};
use super::super::steady::{continues, kept, started, within};
use super::super::{
    Binary, Builder, Class, Direction, Exit, Op, Program, Range, RegionId, Relation, Terminator,
    ValueId,
};

/// `source` with each counter a loop steps up with another read from that
/// other, if any loop has one.
pub(crate) fn together(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let uses = source.use_counts();
    let mut plans = HashMap::default();
    for op in &source.ops {
        let Op::Loop { body, .. } = *op else {
            continue;
        };
        if let Some(plan) = Plan::of(source, &definitions, &uses, body) {
            plans.insert(body, plan);
        }
    }
    if plans.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(
        source,
        &mut Together {
            plans,
            loops: Vec::new(),
            reads: HashMap::default(),
        },
    ))
}

/// How a counter that goes is read.
#[derive(Clone, Copy)]
enum Read {
    /// Its own step, which goes with it.
    Step,
    /// The counter scaled up by `by`, which is the kept one scaled.
    Scaled { by: u16 },
    /// `invariant` plus the counter, or plus its scaled `copy`, which is the
    /// invariant with the difference added before the loop, plus the kept
    /// one or its copy.
    Sum {
        invariant: Invariant,
        copy: Option<(ValueId, u16)>,
    },
    /// A test of the counter against `invariant`, which tests the kept one
    /// against the invariant less the difference.
    Equal { invariant: Invariant },
}

/// How one instruction reads a counter.
enum Classified {
    Read(Read),
    /// It does not read it this way; the count of its reads says whether
    /// it reads it at all.
    Other,
    /// It reads it some other way, so the counter stays.
    Refused,
}

/// What a loop reads from before it, a number it writes itself, or a
/// conversion it makes of what it reads from before it.
#[derive(Clone, Copy)]
enum Invariant {
    Value(ValueId),
    Number(u64),
    Converted { class: Class, from: ValueId },
}

impl Invariant {
    fn of(
        source: &Program,
        definitions: &Definitions<'_>,
        inside: &HashSet<ValueId>,
        value: ValueId,
    ) -> Option<Self> {
        if !inside.contains(&value) {
            return Some(Self::Value(value));
        }
        match definitions.op(value) {
            Some(Op::Constant { value }) => Some(Self::Number(value)),
            Some(Op::Convert { value: from }) if !inside.contains(&from) => Some(Self::Converted {
                class: source.class(value),
                from,
            }),
            _ => None,
        }
    }

    fn before(self, rebuild: &Rebuild<'_>, b: &mut Builder) -> ValueId {
        match self {
            Self::Value(value) => rebuild.value(value),
            Self::Number(number) => b.constant(Class::Word, number),
            Self::Converted { class, from } => b.convert(class, rebuild.value(from)),
        }
    }
}

/// The counters of one loop that go, each with the one it is read from.
#[derive(Clone)]
struct Plan {
    /// For each parameter, the parameter it is read from, where it goes.
    from: Vec<Option<usize>>,
    /// What reads the counters that go, by the value each read writes.
    reads: HashMap<ValueId, (usize, Read)>,
}

impl Plan {
    fn of(
        source: &Program,
        definitions: &Definitions<'_>,
        uses: &[usize],
        body: RegionId,
    ) -> Option<Self> {
        let params = source.values(source.region(body).params);
        let rounds = continues(source, body);
        if rounds.is_empty() {
            return None;
        }
        let inside = defined_inside(source, body);
        let steps: Vec<Option<u64>> = (0..params.len())
            .map(|at| step(source, definitions, &rounds, params[at], at))
            .collect();
        let mut from = vec![None; params.len()];
        let mut reads = HashMap::default();
        let mut keeps = vec![false; params.len()];
        for (at, &param) in params.iter().enumerate() {
            if steps[at].is_none() || keeps[at] || source.class(param) != Class::Word {
                continue;
            }
            let Some(kept) = partner(source, params, &steps, &from, at) else {
                continue;
            };
            let mut found = HashMap::default();
            let reading = Reading {
                source,
                definitions,
                uses,
                inside: &inside,
                rounds: &rounds,
            };
            if reading.only_through(param, at, &mut found) {
                keeps[kept] = true;
                from[at] = Some(kept);
                reads.extend(found.into_iter().map(|(value, read)| (value, (at, read))));
            }
        }
        from.iter()
            .any(Option::is_some)
            .then_some(Self { from, reads })
    }
}

/// Which other counter stepping as the one at `at` does it is read from:
/// one a word holds, since the reads add it to words, and a narrower one
/// first, which keeps what is known of its bounds.
fn partner(
    source: &Program,
    params: &[ValueId],
    steps: &[Option<u64>],
    from: &[Option<usize>],
    at: usize,
) -> Option<usize> {
    let word = source.word();
    (0..params.len())
        .filter(|&k| k != at && steps[k] == steps[at] && from[k].is_none())
        .filter(|&k| source.class(params[k]).fits(Class::Word, word))
        .min_by_key(|&k| source.class(params[k]) == Class::Word)
}

/// What the loop of `body` writes or takes, and the instructions in it
/// that write something, each with its first result: only those can read
/// the loop's parameters, so a loop's reads are found without walking the
/// rest of the program.
struct Inside {
    values: HashSet<ValueId>,
    ops: Vec<(Op, ValueId)>,
}

fn defined_inside(source: &Program, body: RegionId) -> Inside {
    let mut inside = Inside {
        values: HashSet::default(),
        ops: Vec::new(),
    };
    let mut regions = vec![body];
    while let Some(region) = regions.pop() {
        inside
            .values
            .extend(source.values(source.region(region).params));
        for (op, results) in source.walk(region) {
            inside.values.extend(results);
            if let Some(&result) = results.first() {
                inside.ops.push((*op, result));
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => regions.extend([then_region, else_region]),
                Op::Loop { body, .. } => regions.push(body),
                _ => {}
            }
        }
    }
    inside
}

/// What the parameter at `at` steps up by on every round, if each round
/// hands it itself plus one constant, in a word or a narrower number.
fn step(
    source: &Program,
    definitions: &Definitions<'_>,
    rounds: &[Vec<ValueId>],
    param: ValueId,
    at: usize,
) -> Option<u64> {
    let mut by = None;
    for round in rounds {
        let Some(Op::Binary {
            op: Binary::Add,
            left,
            right,
        }) = definitions.op(round[at])
        else {
            return None;
        };
        let constant = match (left == param, right == param) {
            (true, false) => right,
            (false, true) => left,
            _ => return None,
        };
        let Some(Op::Constant { value }) = definitions.op(constant) else {
            return None;
        };
        let class = source.class(round[at]);
        if !class.is_number() || class == Class::Natural {
            return None;
        }
        if by.is_some_and(|by| by != value) {
            return None;
        }
        by = Some(value);
    }
    by
}

/// What decides how a loop's counters are read.
struct Reading<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    uses: &'a [usize],
    inside: &'a Inside,
    rounds: &'a [Vec<ValueId>],
}

impl Reading<'_> {
    fn invariant(&self, value: ValueId) -> Option<Invariant> {
        Invariant::of(self.source, self.definitions, &self.inside.values, value)
    }

    fn word(&self, value: ValueId) -> bool {
        self.source.class(value) == Class::Word
    }

    /// Whether each step of the parameter at `at` is read only where a
    /// round hands it back there.
    fn steps(&self, at: usize, found: &mut HashMap<ValueId, Read>) -> Option<usize> {
        let steps: HashSet<ValueId> = self.rounds.iter().map(|round| round[at]).collect();
        for &step in &steps {
            let handed = self
                .rounds
                .iter()
                .flatten()
                .filter(|&&value| value == step)
                .count();
            let at_own = self.rounds.iter().filter(|round| round[at] == step).count();
            if self.uses[step.index()] != handed || handed != at_own {
                return None;
            }
            found.insert(step, Read::Step);
        }
        Some(steps.len())
    }

    /// Whether `param`, at `at`, is read only by its own steps, scaled,
    /// added to values from before the loop or tested against them, each
    /// in a word; each read noted in `found`.
    fn only_through(&self, param: ValueId, at: usize, found: &mut HashMap<ValueId, Read>) -> bool {
        let Some(mut reads) = self.steps(at, found) else {
            return false;
        };
        let mut copies = 0;
        for &(op, result) in &self.inside.ops {
            if found.contains_key(&result) {
                continue;
            }
            match self.read(op, result, param) {
                Classified::Read(read) => {
                    copies += usize::from(matches!(read, Read::Scaled { .. }));
                    found.insert(result, read);
                    reads += 1;
                }
                Classified::Other => {}
                Classified::Refused => return false,
            }
        }
        self.uses[param.index()] == reads && (copies == 0 || self.copies_summed(found))
    }

    /// How `op`, writing `result`, reads `param`.
    fn read(&self, op: Op, result: ValueId, param: ValueId) -> Classified {
        let other = |left: ValueId, right: ValueId| {
            let other = if left == param { right } else { left };
            self.invariant(other)
                .filter(|_| other != param)
                .map(|invariant| (other, invariant))
        };
        match op {
            Op::Shift {
                direction: Direction::Up,
                value,
                by,
            } if value == param && self.word(result) => Classified::Read(Read::Scaled { by }),
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } if left == param || right == param => match other(left, right) {
                Some((_, invariant)) if self.word(result) => Classified::Read(Read::Sum {
                    invariant,
                    copy: None,
                }),
                _ => Classified::Refused,
            },
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } if left == param || right == param => match other(left, right) {
                Some((other, invariant))
                    if self.word(other) || matches!(invariant, Invariant::Number(_)) =>
                {
                    Classified::Read(Read::Equal { invariant })
                }
                _ => Classified::Refused,
            },
            _ => Classified::Other,
        }
    }

    /// Whether each scaled copy in `found` is read only where it is added
    /// to a value from before the loop, in a word; each sum noted.
    fn copies_summed(&self, found: &mut HashMap<ValueId, Read>) -> bool {
        let copies: HashMap<ValueId, u16> = found
            .iter()
            .filter_map(|(&value, read)| match *read {
                Read::Scaled { by } => Some((value, by)),
                _ => None,
            })
            .collect();
        let mut sums: HashMap<ValueId, usize> = HashMap::default();
        for &(op, result) in &self.inside.ops {
            let Op::Binary { op, left, right } = op else {
                continue;
            };
            let copy = [left, right]
                .into_iter()
                .find(|value| copies.contains_key(value));
            let Some(copy) = copy else { continue };
            let other = if left == copy { right } else { left };
            let Some(invariant) = self.invariant(other).filter(|_| op == Binary::Add) else {
                return false;
            };
            if !self.word(result) || copies.contains_key(&other) {
                return false;
            }
            *sums.entry(copy).or_default() += 1;
            found.insert(
                result,
                Read::Sum {
                    invariant,
                    copy: Some((copy, copies[&copy])),
                },
            );
        }
        copies
            .keys()
            .all(|copy| sums.get(copy).copied().unwrap_or(0) == self.uses[copy.index()])
    }
}

struct Together {
    plans: HashMap<RegionId, Plan>,
    /// What each loop being written drops, innermost last.
    loops: Vec<Option<Vec<bool>>>,
    /// What each read of a counter that goes becomes: the kept counter's
    /// parameter and the value from before the loop that stands for the
    /// read's invariant, or the difference.
    reads: HashMap<ValueId, Rewritten>,
}

#[derive(Clone, Copy)]
struct Rewritten {
    read: Read,
    kept: ValueId,
    /// The invariant with the difference taken in, or the difference.
    hoisted: ValueId,
}

impl Pass for Together {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { initial, body } = op {
            return self.loop_(rebuild, b, initial, body, results);
        }
        let Some(&result) = results.first() else {
            return false;
        };
        let Some(&Rewritten {
            read,
            kept,
            hoisted,
        }) = self.reads.get(&result)
        else {
            return false;
        };
        let class = rebuild.source().class(result);
        let new = match read {
            // Nothing reads it once the counter goes.
            Read::Step => kept,
            Read::Scaled { by } => b.shift(class, Direction::Up, kept, by),
            Read::Sum { copy, .. } => {
                let read = copy.map_or(kept, |(copy, _)| rebuild.value(copy));
                b.binary_at(class, Binary::Add, hoisted, read)
            }
            Read::Equal { .. } => b.compare(Relation::Equal, kept, hoisted),
        };
        rebuild.stands_for(result, new);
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

impl Together {
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) -> bool {
        let Some(plan) = self.plans.get(&body).cloned() else {
            self.loops.push(None);
            rebuild.copy(b, Op::Loop { initial, body }, results, self);
            self.loops.pop();
            return true;
        };
        let before = started(rebuild, b, initial, body);
        let hoisted = hoist(rebuild, b, &plan, &before);
        let dropped: Vec<bool> = plan.from.iter().map(Option::is_some).collect();
        self.loops.push(Some(dropped.clone()));
        let fresh = b.loop_(
            &kept(&before, &dropped),
            &rebuild.classes(results),
            |b, now| {
                let own = within(&before, &dropped, now);
                for &(value, at, read, taken) in &hoisted {
                    let kept = own[plan.from[at].expect("a counter that goes")];
                    self.reads.insert(
                        value,
                        Rewritten {
                            read,
                            kept,
                            hoisted: taken,
                        },
                    );
                }
                rebuild.region(b, body, &own, self);
            },
        );
        self.loops.pop();
        for (&was, now) in results.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
        true
    }
}

/// Each difference of a counter that goes from the one it is read from,
/// and each invariant with it taken in, written before the loop: by the
/// read that takes it, in the order of the reads.
fn hoist(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    plan: &Plan,
    before: &[ValueId],
) -> Vec<(ValueId, usize, Read, ValueId)> {
    let differences: Vec<Option<ValueId>> = plan
        .from
        .iter()
        .enumerate()
        .map(|(at, kept)| {
            kept.map(|kept| b.binary_at(Class::Word, Binary::Sub, before[at], before[kept]))
        })
        .collect();
    let mut reads: Vec<(ValueId, (usize, Read))> = plan
        .reads
        .iter()
        .map(|(&value, &read)| (value, read))
        .collect();
    reads.sort_unstable_by_key(|&(value, _)| value);
    reads
        .into_iter()
        .map(|(value, (at, read))| {
            let difference = differences[at].expect("a counter that goes");
            let taken = match read {
                Read::Step | Read::Scaled { .. } => difference,
                Read::Sum { invariant, copy } => {
                    let scaled = copy.map_or(difference, |(_, by)| {
                        b.shift(Class::Word, Direction::Up, difference, by)
                    });
                    let invariant = invariant.before(rebuild, b);
                    b.binary_at(Class::Word, Binary::Add, invariant, scaled)
                }
                Read::Equal { invariant } => {
                    let invariant = invariant.before(rebuild, b);
                    b.binary_at(Class::Word, Binary::Sub, invariant, difference)
                }
            };
            (value, at, read, taken)
        })
        .collect()
}
