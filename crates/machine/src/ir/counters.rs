//! Two counters a loop steps together, kept as one.
//!
//! A walk over a range carries the number it is at, going up, and how many
//! are left, going down, and stops where none are left:
//!
//! ```text
//! loop(at = from, left = count):          end = from + count
//!   if left == 0 then done               loop(at = from):
//!   else continue(at + 1, left - 1)        if at == end then done
//!                                          else continue(at + 1)
//! ```
//!
//! Their sum never changes, so `left` is zero exactly where `at` has reached
//! that sum. Each is a word, or a number a word holds, so the sum is taken
//! in a word and the comparison made there: both wrap alike, if either does.
//! What is left is carried only where something besides that test reads it.
//!
//! A walk over two lists at once steps a position in each, and there the
//! difference never changes:
//!
//! ```text
//! loop(i = a, j = b):                     d = b - a
//!   read base + j * 4                     loop(i = a):
//!   continue(i + 1, j + 1)                  read base + (i + d) * 4
//!                                           continue(i + 1)
//! ```
//!
//! `d` then joins the base before the loop, as any other part of an address
//! the loop does not change.

use rustc_hash::FxHashMap as HashMap;

use barb::Bounds;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, Builder, Class, Direction, Exit, FunctionId, Op, Program, Range, RegionId, Relation,
    Terminator, ValueId, prune,
};

pub(super) mod address;
pub(super) mod bases;
pub(super) mod division;
pub(super) mod prefix;

/// `source` with each loop stepping two counters together carrying one, and
/// with quotients and addresses carried in place of the rest.
#[must_use]
pub fn counters(source: &Program) -> Program {
    counters_owned(source.clone())
}

pub(crate) fn counters_owned(source: Program) -> Program {
    let paired = paired_counters(&source).unwrap_or(source);
    let divided = division::carry(&paired).unwrap_or(paired);
    // An address no slot is reached from is read by nothing.
    address::carry(&divided, true).map_or(divided, prune)
}

/// `source` with each loop carrying addresses in place of counters used
/// only to reach memory, its counters otherwise as they are, for a machine
/// whose loads take no index.
pub(crate) fn carry_addresses(source: Program) -> Program {
    address::carry(&source, false).unwrap_or(source)
}

fn paired_counters(source: &Program) -> Option<Program> {
    let definitions = source.definitions();
    let uses = source.use_counts();
    let mut gone = HashMap::default();
    for op in &source.ops {
        let Op::Loop { initial, body } = *op else {
            continue;
        };
        let reading = Reading {
            source,
            definitions: &definitions,
            uses: &uses,
            body,
            initial: source.values(initial),
            rounds: source.exits(body, Exit::Continue),
        };
        let found = reading.gone();
        if !found.is_empty() {
            gone.insert(body, found);
        }
    }
    if gone.is_empty() {
        return None;
    }
    let mut pass = Counters {
        gone,
        loops: Vec::new(),
        ending: HashMap::default(),
    };
    Some(prune(rewrite::rebuild(source, &mut pass)))
}

/// A counter that goes, and the one the loop keeps that stands for it.
#[derive(Clone, Copy)]
struct Gone {
    at: usize,
    kept: usize,
    role: Role,
}

impl Gone {
    /// What never changes between the two, where they differ: where the kept
    /// one ends, or how far ahead of it the other is, from what the loop
    /// starts them with.
    fn fixed(self, b: &mut Builder, before: &[ValueId]) -> Option<ValueId> {
        let (gone, kept) = (before[self.at], before[self.kept]);
        match self.role {
            Role::Left => Some(ending(b, kept, gone)),
            Role::Ahead => Some(b.binary_at(Class::Word, Binary::Sub, gone, kept)),
            Role::Same => None,
        }
    }
}

#[derive(Clone, Copy)]
enum Role {
    /// Counts down as the kept one counts up, and is only tested for zero.
    Left,
    /// Counts up with the kept one, always as far ahead of it.
    Ahead,
    /// Always holds what the kept one does.
    Same,
}

/// One loop being read for counters.
struct Reading<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    uses: &'a [usize],
    body: RegionId,
    initial: &'a [ValueId],
    rounds: Vec<Vec<ValueId>>,
}

impl Reading<'_> {
    fn gone(&self) -> Vec<Gone> {
        let params = self.params();
        let up: Vec<_> = (0..params.len())
            .map(|at| self.stepped(at, Binary::Add))
            .collect();
        let mut gone: Vec<Gone> = Vec::new();
        for at in 0..params.len() {
            if gone.iter().any(|other| other.kept == at) {
                continue;
            }
            let (role, step) = if let Some(step) = self.stepped(at, Binary::Sub)
                && self.only_tested(at).is_some()
            {
                (Role::Left, step)
            } else if let Some(step) = up[at]
                && self.only_summed(at)
            {
                (Role::Ahead, step)
            } else {
                let twin = (0..params.len()).find(|&k| {
                    k != at && gone.iter().all(|other| other.at != k) && self.alike(at, k, &up)
                });
                if let Some(kept) = twin {
                    gone.push(Gone {
                        at,
                        kept,
                        role: Role::Same,
                    });
                }
                continue;
            };
            // A narrower counter keeps what is known of its bounds.
            let kept = (0..params.len())
                .filter(|&k| k != at && up[k] == Some(step))
                .filter(|&k| gone.iter().all(|other| other.at != k))
                .min_by_key(|&k| self.source.class(params[k]) == Class::Word);
            if let Some(kept) = kept {
                gone.push(Gone { at, kept, role });
            }
        }
        gone
    }

    /// Whether the word at `at` starts and steps as the number at `kept`
    /// does, so that both always hold the same.
    fn alike(&self, at: usize, kept: usize, up: &[Option<u64>]) -> bool {
        let (a, b) = (self.initial[at], self.initial[kept]);
        let known = |value| self.source.constant_value(value);
        up[at].is_some()
            && up[at] == up[kept]
            && self.source.class(self.params()[at]) == Class::Word
            && (a == b || known(a).is_some() && known(a) == known(b))
    }

    fn params(&self) -> &[ValueId] {
        self.source.values(self.source.region(self.body).params)
    }

    /// Whether parameter `at` is a word read only by sums and scaled, as an
    /// index is: its distance from another counter joins the sum.
    fn only_summed(&self, at: usize) -> bool {
        let param = self.params()[at];
        let reads: usize = self
            .source
            .walk_within(self.body)
            .map(|(op, _)| match *op {
                Op::Binary {
                    op: Binary::Add,
                    left,
                    right,
                } => usize::from(left == param) + usize::from(right == param),
                Op::Shift {
                    direction: Direction::Up,
                    value,
                    ..
                } => usize::from(value == param),
                _ => 0,
            })
            .sum();
        self.source.class(param) == Class::Word && self.uses[param.index()] == reads
    }

    /// The constant every round steps parameter `at` by with `operation`,
    /// each step read by nothing but that round and every value a word holds.
    fn stepped(&self, at: usize, operation: Binary) -> Option<u64> {
        let param = self.params()[at];
        let word = self.source.word();
        let fits = |value: ValueId| self.source.class(value).fits(Class::Word, word);
        if !fits(param) {
            return None;
        }
        let mut step = None;
        for round in &self.rounds {
            let next = round[at];
            let Some(Op::Binary { op, left, right }) = self.definitions.op(next) else {
                return None;
            };
            let by = match (left == param, right == param) {
                (true, false) => self.source.constant_value(right)?,
                (false, true) if operation == Binary::Add => self.source.constant_value(left)?,
                _ => return None,
            };
            let read_only_here = operation == Binary::Add || self.uses[next.index()] == 1;
            if op != operation || !fits(next) || !read_only_here || step.is_some_and(|s| s != by) {
                return None;
            }
            step = Some(by);
        }
        step.filter(|&by| by != 0)
    }

    /// Every test of parameter `at` against zero, where those and the steps
    /// each round hands it are all that read it.
    fn only_tested(&self, at: usize) -> Option<Vec<ValueId>> {
        let param = self.params()[at];
        let mut tests = Vec::new();
        let mut steps = 0;
        for (op, results) in self.source.walk_within(self.body) {
            match *op {
                Op::Compare {
                    relation: Relation::Equal,
                    left,
                    right,
                } if (left == param && self.is_zero(right))
                    || (right == param && self.is_zero(left)) =>
                {
                    tests.push(results[0]);
                }
                Op::Binary {
                    op: Binary::Sub,
                    left,
                    ..
                } if left == param && self.rounds.iter().any(|round| round[at] == results[0]) => {
                    steps += 1;
                }
                _ => {}
            }
        }
        (self.uses[param.index()] == tests.len() + steps && !tests.is_empty()).then_some(tests)
    }

    /// Whether parameter `at` and each step of it are numbers held exactly:
    /// bounded, and not wrapping at the word.
    fn is_exact(&self, at: usize) -> bool {
        let param = self.params()[at];
        let exact = |value: ValueId| {
            let class = self.source.class(value);
            matches!(class, Class::Bounded(_)) && !class.wraps()
        };
        exact(param) && self.rounds.iter().all(|round| exact(round[at]))
    }

    fn is_zero(&self, value: ValueId) -> bool {
        self.source.constant_value(value) == Some(0)
    }
}

/// The rewrite: each loop carried without the counters that go.
struct Counters {
    gone: HashMap<RegionId, Vec<Gone>>,
    /// What each loop being written drops, innermost last.
    loops: Vec<Option<Vec<bool>>>,
    /// For each count left that goes, by its old parameter: the count done
    /// as now written, and the sum it is tested against.
    ending: HashMap<ValueId, Ending>,
}

#[derive(Clone, Copy)]
struct Ending {
    done: ValueId,
    end: ValueId,
}

impl Pass for Counters {
    fn keeps(&self, source: &Program, _: FunctionId, body: RegionId) -> bool {
        !source.holds_loop(body, |body| self.gone.contains_key(&body))
    }

    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Loop { initial, body } => self.loop_(rebuild, b, initial, body, results),
            Op::Compare { left, right, .. } => {
                let ending = self.ending.get(&left).or_else(|| self.ending.get(&right));
                let Some(&Ending { done, end }) = ending else {
                    return false;
                };
                let test = b.compare(Relation::Equal, done, end);
                rebuild.stands_for(results[0], test);
                true
            }
            _ => false,
        }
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

impl Counters {
    /// Write the loop of `body` without the counters that go, or copy it
    /// where none do.
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) -> bool {
        let Some(gone) = self.gone.remove(&body) else {
            self.loops.push(None);
            rebuild.copy(b, Op::Loop { initial, body }, results, self);
            self.loops.pop();
            return true;
        };
        let source = rebuild.source();
        let params = source.values(source.region(body).params);
        let before = started(rebuild, b, initial, body);
        let dropped: Vec<bool> = (0..params.len())
            .map(|at| gone.iter().any(|gone| gone.at == at))
            .collect();
        let fixed: Vec<_> = gone.iter().map(|gone| gone.fixed(b, &before)).collect();
        self.loops.push(Some(dropped.clone()));
        let fresh = b.loop_(
            &kept(&before, &dropped),
            &rebuild.classes(results),
            |b, now| {
                let mut own = within(&before, &dropped, now);
                for (&Gone { at, kept, role }, &fixed) in gone.iter().zip(&fixed) {
                    let done = own[kept];
                    match (role, fixed) {
                        (Role::Left, Some(end)) => {
                            self.ending.insert(params[at], Ending { done, end });
                        }
                        (Role::Ahead, Some(ahead)) => {
                            own[at] = b.binary_at(Class::Word, Binary::Add, done, ahead);
                        }
                        // Read as it is: a conversion would come before the
                        // test of a loop, which then is not rotated.
                        _ => own[at] = done,
                    }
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

/// The sum of a pair's starts: a constant where both are, and what is left
/// where the count done starts from zero, so that a loop whose start is
/// known is still known to go round.
fn ending(b: &mut Builder, done: ValueId, left: ValueId) -> ValueId {
    let class = ending_class(b, done, left);
    match (b.known_number(done), b.known_number(left)) {
        (Some(0), _) => left,
        (Some(done), Some(left)) if let Some(sum) = done.checked_add(left) => {
            b.constant(class, sum)
        }
        _ => b.binary_at(class, Binary::Add, done, left),
    }
}

/// The class the sum of a pair is held at: exactly, where both are bounded
/// numbers and a word holds the sum, and otherwise a word, where both wrap
/// alike.
fn ending_class(b: &Builder, done: ValueId, left: ValueId) -> Class {
    let facts = |value: ValueId| b.class(value).facts().filter(|_| !b.class(value).wraps());
    let exact = facts(done).zip(facts(left)).and_then(|(done, left)| {
        Some(Bounds {
            low: done.low.checked_add(left.low)?,
            high: Some(done.high?.checked_add(left.high?)?),
        })
    });
    exact
        .map(Class::Bounded)
        .filter(|&class| class.fits(Class::Word, b.word()))
        .unwrap_or(Class::Word)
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
