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
use super::steady::{kept, started, within};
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

/// A counter that is removed, at position `at`, and the counter that replaces
/// it.
#[derive(Clone, Copy)]
struct Gone {
    at: usize,
    kept: usize,
    role: Role,
}

impl Gone {
    /// Computes the value that relates the two counters and never changes,
    /// from their values before the loop. It is their sum or their difference.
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
    /// Counts up with the kept one, at a constant distance.
    Ahead,
    /// Always equal to the kept one.
    Same,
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
            // A bounded counter is preferred, so that its bounds stay known.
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
        self.source.values(self.source.region(self.body).params)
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

/// Rebuilds each loop without the removed counters.
struct Counters {
    gone: HashMap<RegionId, Vec<Gone>>,
    /// For each loop being written, the innermost last, the parameters it
    /// drops.
    loops: Vec<Option<Vec<bool>>>,
    /// For each removed counter that counted down, by its old parameter, the
    /// comparison that replaces its test for zero.
    ending: HashMap<ValueId, Ending>,
}

#[derive(Clone, Copy)]
struct Ending {
    done: ValueId,
    end: ValueId,
}

impl Pass for Counters {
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
        let fresh = b.loop_at(
            &kept(&rebuild.held(body), &dropped),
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
                        // The value is used without a conversion. A conversion
                        // would come before the loop's test and prevent the
                        // loop from being rotated.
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
