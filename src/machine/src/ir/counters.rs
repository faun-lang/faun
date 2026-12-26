//! Replaces two counters that a loop steps together by one.
//!
//! A loop over a range often counts its position up and the remaining rounds
//! down, and stops when none remain:
//!
//! ```text
//! loop(at = from, left = count):          end = from + count
//!   if left == 0 then done               loop(at = from):
//!   else continue(at + 1, left - 1)        if at == end then done
//!                                          else continue(at + 1)
//! ```
//!
//! The sum of the two never changes, so `left` is zero exactly when `at`
//! reaches that sum. Both numbers fit in a word, so the sum and the comparison
//! are done in words. If they wrap, both sides wrap in the same way. `left` is
//! only kept if something other than the test reads it.
//!
//! A loop over two lists steps a position in each. There, the difference of
//! the two never changes:
//!
//! ```text
//! loop(i = a, j = b):                     d = b - a
//!   read base + j * 4                     loop(i = a):
//!   continue(i + 1, j + 1)                  read base + (i + d) * 4
//!                                           continue(i + 1)
//! ```
//!
//! `d` is then added to `base` before the loop, like any other part of an
//! address that the loop doesn't change.

use rustc_hash::FxHashMap as HashMap;

use barb::Bounds;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, Builder, Class, Direction, Exit, Op, Program, Range, RegionId, Relation, Terminator,
    ValueId, prune,
};

pub(super) mod address;
pub(super) mod bases;
pub(super) mod division;
pub(super) mod prefix;

/// Reduces the values that each loop of `source` carries. Counters stepped
/// together become one, and quotients and addresses are carried in place of
/// the counters they are computed from.
#[must_use]
pub fn counters(source: &Program) -> Program {
    counters_owned(source.clone())
}

pub(crate) fn counters_owned(source: Program) -> Program {
    let paired = paired_counters(&source).unwrap_or(source);
    let divided = division::carry(&paired).unwrap_or(paired);
    // Carrying addresses can leave calculations that nothing reads any more.
    address::carry(&divided, true).map_or(divided, prune)
}

/// Makes loops carry addresses in place of counters that are only used to
/// reach memory. This is for machines whose load instructions can't add an
/// index.
pub(crate) fn carry_addresses(source: Program) -> Program {
    address::carry(&source, false).unwrap_or(source)
}

fn paired_counters(source: &Program) -> Option<Program> {
    let mut gone = HashMap::default();
    Reading::visit(
        source,
        |_| true,
        |reading| {
            if let Some(plan) = reading.plan() {
                gone.insert(reading.body, plan);
            }
        },
    );
    reduce(source, gone).map(prune)
}

/// How a loop body reads one of its old parameters after reduction.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Read {
    Itself,
    Start,
    /// Equal to the parameter at this position.
    Same(usize),
    /// Counts down as this counter counts up. Only tested for zero.
    Left(usize),
    /// Counts up with this counter, at a constant distance.
    Ahead(usize),
}

/// A loop that is searched for counters to remove.
struct Reading<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    uses: &'a [usize],
    body: RegionId,
    initial: &'a [ValueId],
    rounds: Vec<Vec<ValueId>>,
}

impl Reading<'_> {
    /// Inspect each candidate in instruction order. Only build the program
    /// indexes if at least one loop qualifies, and share them across loops.
    fn visit(
        source: &Program,
        eligible: impl Fn(RegionId) -> bool,
        mut inspect: impl FnMut(&Reading<'_>),
    ) {
        let mut loops = source
            .ops
            .iter()
            .filter_map(|op| match *op {
                Op::Loop { initial, body } if eligible(body) => Some((initial, body)),
                _ => None,
            })
            .peekable();
        if loops.peek().is_none() {
            return;
        }
        let definitions = source.definitions();
        let uses = source.use_counts();
        for (initial, body) in loops {
            inspect(&Reading {
                source,
                definitions: &definitions,
                uses: &uses,
                body,
                initial: source.values(initial),
                rounds: source.exits(body, Exit::Continue),
            });
        }
    }

    fn plan(&self) -> Option<Vec<Read>> {
        let params = self.params();
        let up: Vec<_> = (0..params.len())
            .map(|at| self.stepped(at, Binary::Add))
            .collect();
        let mut reads = vec![Read::Itself; params.len()];
        let mut needed = vec![false; params.len()];
        for at in 0..params.len() {
            if needed[at] {
                continue;
            }
            let available = |k: usize| k != at && reads[k] == Read::Itself;
            let down = self
                .stepped(at, Binary::Sub)
                .filter(|_| self.only_tested(at).is_some());
            let step = down.or_else(|| up[at].filter(|_| self.only_summed(at)));
            if let Some(step) = step {
                // Prefer a bounded counter so its bounds stay known.
                let kept = (0..params.len())
                    .filter(|&k| available(k) && up[k] == Some(step))
                    .min_by_key(|&k| self.source.class(params[k]) == Class::Word);
                if let Some(k) = kept {
                    reads[at] = if down.is_some() {
                        Read::Left(k)
                    } else {
                        Read::Ahead(k)
                    };
                    needed[k] = true;
                }
            } else if let Some(k) =
                (0..params.len()).find(|&k| available(k) && self.alike(at, k, &up))
            {
                reads[at] = Read::Same(k);
                needed[k] = true;
            }
        }
        needed.contains(&true).then_some(reads)
    }

    /// Returns whether the word at `at` always equals the number at `kept`,
    /// because both start and step alike.
    fn alike(&self, at: usize, kept: usize, up: &[Option<u64>]) -> bool {
        let (a, b) = (self.initial[at], self.initial[kept]);
        let known = |value| self.source.constant_value(value);
        up[at].is_some()
            && up[at] == up[kept]
            && self.source.class(self.params()[at]) == Class::Word
            && (a == b || known(a).is_some() && known(a) == known(b))
    }

    fn params(&self) -> &[ValueId] {
        self.source.params(self.body)
    }

    /// Returns whether parameter `at` is a word that is only read by additions
    /// and left shifts, as an index is. Its distance from another counter can
    /// then become part of the sum.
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

    /// Returns the constant that every round adds to parameter `at` or
    /// subtracts from it, depending on `operation`.
    ///
    /// All the values must fit in a word. A subtraction may only be read by
    /// the round it belongs to.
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

    /// Returns the comparisons of parameter `at` with zero, if nothing else
    /// reads it except the step of each round.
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

    /// Returns whether parameter `at` and each of its steps are bounded
    /// numbers that never wrap.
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

/// Both steady parameters and paired counters change the loop entry, the
/// body's parameter bindings and every continue, with the same slot order.
pub(super) fn reduce(source: &Program, plans: HashMap<RegionId, Vec<Read>>) -> Option<Program> {
    if plans.is_empty() {
        return None;
    }
    let mut pass = Reduce {
        plans,
        active: None,
        ending: HashMap::default(),
    };
    Some(rewrite::rebuild(source, &mut pass))
}

struct Reduce {
    plans: HashMap<RegionId, Vec<Read>>,
    /// The plan for the innermost loop, used by its continues.
    active: Option<Vec<Read>>,
    /// For each removed counter that counted down, by its old parameter, the
    /// comparison that replaces its test for zero.
    ending: HashMap<ValueId, Ending>,
}

#[derive(Clone, Copy)]
struct Ending {
    done: ValueId,
    end: ValueId,
}

impl Pass for Reduce {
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
        let Some(reads) = &self.active else {
            return false;
        };
        b.continue_(&kept(&rebuild.args(terminator.values), reads));
        true
    }
}

/// A replacement that depends on another parameter. Fix its sum or distance
/// before entering the loop so only the changing value needs to be carried.
enum Replacement {
    Same(usize),
    Left(usize, ValueId),
    Ahead(usize, ValueId),
}

fn replacements(b: &mut Builder, reads: &[Read], start: &[ValueId]) -> Vec<(usize, Replacement)> {
    let mut changes = Vec::new();
    for (at, &read) in reads.iter().enumerate() {
        let change = match read {
            Read::Itself | Read::Start => continue,
            Read::Same(k) => Replacement::Same(k),
            Read::Left(k) => Replacement::Left(k, ending(b, start[k], start[at])),
            Read::Ahead(k) => Replacement::Ahead(
                k,
                b.binary_at(Class::Word, Binary::Sub, start[at], start[k]),
            ),
        };
        changes.push((at, change));
    }
    changes
}

impl Reduce {
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) -> bool {
        let outer = self.active.take();
        let Some(reads) = self.plans.remove(&body) else {
            rebuild.copy(b, Op::Loop { initial, body }, results, self);
            self.active = outer;
            return true;
        };
        let params = rebuild.source().params(body);
        let mut own = rebuild.started(b, initial, body);
        let held = kept(&rebuild.held(body), &reads);
        let start = kept(&own, &reads);
        let changes = replacements(b, &reads, &own);
        let fresh = b.loop_at(&held, &start, &rebuild.classes(results), |b, now| {
            let mut now = now.iter();
            for (value, &read) in own.iter_mut().zip(&reads) {
                if read == Read::Itself {
                    *value = *now.next().expect("a kept parameter");
                }
            }
            // A steady parameter can alias an earlier one, itself replaced.
            for (at, change) in changes {
                match change {
                    // No conversion before the loop test: it would block rotation.
                    Replacement::Same(k) => own[at] = own[k],
                    Replacement::Left(k, end) => {
                        self.ending.insert(params[at], Ending { done: own[k], end });
                    }
                    Replacement::Ahead(k, by) => {
                        own[at] = b.binary_at(Class::Word, Binary::Add, own[k], by);
                    }
                }
            }
            self.active = Some(reads);
            rebuild.region(b, body, &own, self);
        });
        self.active = outer;
        rebuild.stand(results, &fresh);
        true
    }
}

/// Returns the `values` of the parameters that are kept.
fn kept<T: Copy>(values: &[T], reads: &[Read]) -> Vec<T> {
    values
        .iter()
        .zip(reads)
        .filter(|&(_, &read)| read == Read::Itself)
        .map(|(&value, _)| value)
        .collect()
}

/// Returns the sum of a pair's starting values.
///
/// If both are constants, or the first starts at zero, no addition is written.
/// A loop with known starting values can then still be proved to run at least
/// once.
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

/// Returns the class for the sum of a pair: a bounded class if both numbers
/// are bounded and the sum fits in a word, and otherwise `Word`, where both
/// sides of the test wrap alike.
fn ending_class(b: &Builder, done: ValueId, left: ValueId) -> Class {
    let facts = |value: ValueId| b.class(value).facts().filter(|_| !b.class(value).wraps());
    let exact = facts(done).zip(facts(left)).and_then(|(done, left)| {
        Some(Bounds::new(
            done.low.checked_add(left.low)?,
            Some(done.high?.checked_add(left.high?)?),
        ))
    });
    exact
        .map(Class::Bounded)
        .filter(|&class| class.fits(Class::Word, b.word()))
        .unwrap_or(Class::Word)
}
