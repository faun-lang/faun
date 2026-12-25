//! Writes out the rounds of a loop that runs a small, known number of times.
//!
//! In a fold over `range(7)`, the count and its tests are known in every round.
//! When the rounds are written one after another, the count, the tests and the
//! jumps disappear. Later passes can then simplify and share what each round
//! computed from its index: seven reads become reads at seven known offsets
//! from one address.
//!
//! A loop is written out if constants decide in every round whether it goes on,
//! there are at most [`MOST_ROUNDS`] rounds, and the rounds leave at most
//! [`MOST_WRITTEN`] instructions together, not counting those that fold to
//! constants. A loop that contains another loop is left as it is.
//!
//! If the rounds each add an element to a list, room for all of them is still
//! made once: see [`super::reserved`]. If the list then gets elements at its
//! front, or is joined with another list, the loop is kept, because it can
//! then make room for those elements too.
//!
//! `range(9).all(fits)` also leaves at the first index that doesn't fit, which
//! is only known at run time. The later rounds are then written inside the arm
//! that goes on:
//!
//! ```text
//! if fits(0) then (if fits(1) then ... else false) else false
//! ```

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::model::{Exit, Terminator, wrap};
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// The most rounds to write out. The last one only leaves the loop.
pub(super) const MOST_ROUNDS: usize = barb::ROUNDS_WRITTEN + 1;

/// The most instructions that the rounds of a loop may leave, not counting
/// constants and the values computed from them.
const MOST_WRITTEN: usize = 320;

/// A loop that may leave early may never run its later rounds. Such a loop is
/// only written out if, apart from the count, an instruction folds away for at
/// least every `LEAST_FOLDED` that stay.
const LEAST_FOLDED: usize = 8;

/// Writes out each loop in `source` that has a small, known number of rounds.
/// Returns `None` if there is no such loop.
#[must_use]
pub(super) fn unroll(source: &Program) -> Option<Program> {
    let mut constants = vec![None; source.values_count()];
    for (op, results) in source.ops.iter().zip(&source.results) {
        if let Op::Constant { value } = *op {
            constants[source.values(*results)[0].index()] = Some(value);
        }
    }
    let extended = extended(source);
    let mut rounds = HashMap::default();
    for (op, &results) in source.ops.iter().zip(&source.results) {
        if let Op::Loop { initial, body } = *op
            && !(source.values(results).iter()).any(|result| extended.contains(result))
            && let Some(taken) = Counted::new(source, &constants).rounds(initial, body, results)
        {
            rounds.insert(body, taken);
        }
    }
    if rounds.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(source, &mut Unroll { rounds }))
}

/// Returns the lists that get another element at the front, or that are joined
/// into a longer list.
fn extended(source: &Program) -> HashSet<ValueId> {
    source
        .ops
        .iter()
        .filter_map(|op| match *op {
            Op::BufferPush { operands, .. } => source.values(operands).get(..1),
            Op::BufferConcat { operands, .. } => Some(source.values(operands)),
            _ => None,
        })
        .flatten()
        .copied()
        .filter(|&value| source.class(value).is_buffer())
        .collect()
}

/// The arms that a deciding branch takes in one round.
#[derive(Clone, Copy)]
enum Taken {
    Then,
    Else,
    /// The test is only known at run time. Both arms are written, each followed
    /// by the instructions after the branch.
    Either,
}

/// The instructions after a deciding branch. An arm that yields continues with
/// them.
struct Rest<'a> {
    region: RegionId,
    /// The index of the first instruction after the branch.
    from: usize,
    results: &'a [ValueId],
    outer: Option<&'a Self>,
}

/// Returns whether some path through `region` leaves the current round of the
/// loop that contains it.
fn leaves(source: &Program, region: RegionId) -> bool {
    source
        .region(region)
        .terminator
        .is_some_and(|terminator| terminator.exit != Exit::Yield)
        || source.walk(region).any(|(op, _)| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => leaves(source, then_region) || leaves(source, else_region),
            _ => false,
        })
}

/// A branch with an arm that leaves the round.
struct Deciding {
    condition: ValueId,
    then_region: RegionId,
    else_region: RegionId,
}

impl Deciding {
    fn of(source: &Program, op: Op) -> Option<Self> {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = op
        else {
            return None;
        };
        (leaves(source, then_region) || leaves(source, else_region)).then_some(Self {
            condition,
            then_region,
            else_region,
        })
    }
}

/// Works out the rounds of a loop from the constants it counts with.
struct Counted<'a> {
    source: &'a Program,
    constants: &'a [Option<u64>],
    /// The values that are constants in this round.
    round: HashMap<ValueId, u64>,
    /// The arms that each deciding branch of this round takes, in order.
    taken: Vec<Taken>,
    /// The values passed to the next round, if an arm of this one goes on.
    passed: Option<Vec<Option<u64>>>,
    /// How many instructions the rounds so far leave to run.
    written: usize,
    /// How many instructions the rounds so far fold to constants.
    folded: usize,
    /// Whether a test that is only known at run time may leave the loop.
    early: bool,
    /// Whether some round breaks out of the loop. If none does, every way out
    /// of the loop returns from the function.
    answers: bool,
}

impl<'a> Counted<'a> {
    fn new(source: &'a Program, constants: &'a [Option<u64>]) -> Self {
        Self {
            source,
            constants,
            round: HashMap::default(),
            taken: Vec::new(),
            passed: None,
            written: 0,
            folded: 0,
            early: false,
            answers: false,
        }
    }

    /// Returns the arms that each round's branches take, or `None` if the loop
    /// shouldn't be written out.
    ///
    /// If every way out returns from the function, no round computes the loop's
    /// results. The code after the loop is never reached but may still read
    /// them, so a loop with results is then left alone.
    fn rounds(
        mut self,
        initial: super::Range,
        body: RegionId,
        results: super::Range,
    ) -> Option<Vec<Vec<Taken>>> {
        let source = self.source;
        if source
            .walk_within(body)
            .any(|(op, _)| matches!(op, Op::Loop { .. }))
        {
            return None;
        }
        let params = source.values(source.region(body).params);
        self.passed = Some(self.known_of(initial));
        let mut rounds = Vec::new();
        while let Some(passed) = self.passed.take() {
            if rounds.len() == MOST_ROUNDS {
                return None;
            }
            self.enter(params, &passed);
            self.walk(body, 0, None)?;
            rounds.push(std::mem::take(&mut self.taken));
        }
        if !self.answers && !source.values(results).is_empty() {
            return None;
        }
        // Every loop that is written out saves the step and the test of its
        // count, so those two don't count towards the benefit.
        let folded = self.folded.saturating_sub(2 * rounds.len());
        (!self.early || folded * LEAST_FOLDED >= self.written).then_some(rounds)
    }

    /// Starts a round whose parameters have the values `passed`.
    fn enter(&mut self, params: &[ValueId], passed: &[Option<u64>]) {
        self.round.clear();
        for (&param, number) in params.iter().zip(passed) {
            if let Some(number) = *number {
                let class = self.source.class(param);
                self.round.insert(param, wrap(class, number));
            }
        }
    }

    /// Counts `op` as folded if it only reads constants, and as written
    /// otherwise.
    fn count(&mut self, op: Op, results: &[ValueId]) {
        let source = self.source;
        if let &[result] = results
            && let Some(number) = self.folded(op, source.class(result))
        {
            self.round.insert(result, number);
            self.folded += usize::from(!matches!(op, Op::Convert { .. }));
            return;
        }
        match op {
            Op::Constant { .. } | Op::Convert { .. } => return,
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                for arm in [then_region, else_region] {
                    for (&op, results) in source.walk(arm) {
                        self.count(op, results);
                    }
                }
            }
            _ => {}
        }
        self.written += 1;
    }

    fn known(&self, value: ValueId) -> Option<u64> {
        self.round
            .get(&value)
            .copied()
            .or_else(|| self.constants[value.index()])
    }

    fn known_of(&self, values: super::Range) -> Vec<Option<u64>> {
        let values = self.source.values(values);
        values.iter().map(|&value| self.known(value)).collect()
    }

    /// Walks a round from instruction `from` of `region`. Returns `None` if
    /// more than one path goes on to another round, or if the rounds become too
    /// long.
    fn walk(&mut self, region: RegionId, from: usize, rest: Option<&Rest<'_>>) -> Option<()> {
        let source = self.source;
        for (at, (op, results)) in source.walk(region).enumerate().skip(from) {
            if let Some(branch) = Deciding::of(source, *op) {
                let rest = Rest {
                    region,
                    from: at + 1,
                    results,
                    outer: rest,
                };
                return self.decide(&branch, &rest);
            }
            self.count(*op, results);
            if self.written > MOST_WRITTEN {
                return None;
            }
        }
        self.finish(source.region(region).terminator?, rest)
    }

    /// Walks the arms that `branch` may take, each followed by `rest`.
    fn decide(&mut self, branch: &Deciding, rest: &Rest<'_>) -> Option<()> {
        let Some(held) = self.known(branch.condition) else {
            self.taken.push(Taken::Either);
            self.early = true;
            self.written += 1;
            let before = self.round.clone();
            self.walk(branch.then_region, 0, Some(rest))?;
            self.round = before;
            return self.walk(branch.else_region, 0, Some(rest));
        };
        let (taken, arm) = if held == 0 {
            (Taken::Else, branch.else_region)
        } else {
            (Taken::Then, branch.then_region)
        };
        self.taken.push(taken);
        self.walk(arm, 0, Some(rest))
    }

    /// Follows `terminator` to `rest`, out of the loop, or to the next round.
    fn finish(&mut self, terminator: Terminator, rest: Option<&Rest<'_>>) -> Option<()> {
        match terminator.exit {
            Exit::Yield => {
                let rest = rest?;
                for (&result, number) in rest.results.iter().zip(self.known_of(terminator.values)) {
                    if let Some(number) = number {
                        self.round.insert(result, number);
                    }
                }
                self.walk(rest.region, rest.from, rest.outer)
            }
            Exit::Break => {
                self.answers = true;
                Some(())
            }
            Exit::Return | Exit::TailCall(_) => Some(()),
            Exit::Continue if self.passed.is_none() => {
                self.passed = Some(self.known_of(terminator.values));
                Some(())
            }
            Exit::Continue => None,
        }
    }

    /// Returns the result of `op` if it only reads constants and the result
    /// fits `class` without wrapping.
    fn folded(&self, op: Op, class: Class) -> Option<u64> {
        if !matches!(class, Class::Word | Class::Bounded(_)) {
            return None;
        }
        let number = match op {
            Op::Convert { value } => self.known(value)?,
            Op::Binary { op, left, right } => {
                let (left, right) = (self.known(left)?, self.known(right)?);
                match op {
                    Binary::Add => left.checked_add(right)?,
                    Binary::Sub => left.checked_sub(right)?,
                    Binary::Monus => left.saturating_sub(right),
                    Binary::Mul => left.checked_mul(right)?,
                    Binary::Div => left.checked_div(right)?,
                    Binary::Mod => left.checked_rem(right)?,
                    _ => return None,
                }
            }
            Op::Compare {
                relation,
                left,
                right,
            } => {
                let (left, right) = (self.known(left)?, self.known(right)?);
                u64::from(match relation {
                    Relation::Equal => left == right,
                    Relation::Less => left < right,
                    Relation::FloatNotAbove(_) => return None,
                })
            }
            _ => return None,
        };
        (wrap(class, number) == number).then_some(number)
    }
}

struct Unroll {
    /// The arms that the branches take in each round of a loop, by the loop's
    /// body.
    rounds: HashMap<RegionId, Vec<Vec<Taken>>>,
}

/// A loop that is being written out.
struct Written<'a> {
    rebuild: &'a Rebuild<'a>,
    body: RegionId,
    results: &'a [ValueId],
    /// The old values that a round defines. The next round defines them again.
    named: Vec<ValueId>,
}

impl Written<'_> {
    /// Writes `rounds`, starting with the values `passed`. Returns the results
    /// of the loop, or `None` if every path returns from the function.
    fn rounds(
        &self,
        b: &mut Builder,
        rounds: &[Vec<Taken>],
        passed: &[ValueId],
        pass: &mut Unroll,
    ) -> Option<Vec<ValueId>> {
        let source = self.rebuild.source();
        let (taken, later) = rounds.split_first().expect("a round for each that goes on");
        let params = source.values(source.region(self.body).params);
        self.rebuild.stand(params, passed);
        let mut round = Round {
            taken: taken.iter(),
            later,
            pass,
        };
        self.walk(b, self.body, 0, None, &mut round)
    }

    /// Writes a round from instruction `from` of `region`, and all later
    /// rounds.
    fn walk(
        &self,
        b: &mut Builder,
        region: RegionId,
        from: usize,
        rest: Option<&Rest<'_>>,
        round: &mut Round<'_>,
    ) -> Option<Vec<ValueId>> {
        let source = self.rebuild.source();
        for (at, (op, results)) in source.walk(region).enumerate().skip(from) {
            if let Some(branch) = Deciding::of(source, *op) {
                let rest = Rest {
                    region,
                    from: at + 1,
                    results,
                    outer: rest,
                };
                return self.decide(b, &branch, &rest, round);
            }
            self.rebuild.copy(b, *op, results, round.pass);
        }
        let terminator = source.region(region).terminator;
        let terminator = terminator.expect("a walk the rounds were counted along");
        self.finish(b, terminator, rest, round)
    }

    /// Writes the arms that `branch` may take, each followed by `rest`.
    fn decide(
        &self,
        b: &mut Builder,
        branch: &Deciding,
        rest: &Rest<'_>,
        round: &mut Round<'_>,
    ) -> Option<Vec<ValueId>> {
        let taken = round.taken.next();
        let arm = match taken.expect("a decision for each deciding branch") {
            Taken::Then => branch.then_region,
            Taken::Else => branch.else_region,
            Taken::Either => {
                let round = std::cell::RefCell::new(round);
                let goes_on = std::cell::Cell::new(false);
                let arm = |b: &mut Builder, arm| {
                    if let Some(answers) = self.walk(b, arm, 0, Some(rest), &mut round.borrow_mut())
                    {
                        b.yield_(&answers);
                        goes_on.set(true);
                    }
                };
                let answers = b.if_(
                    self.rebuild.value(branch.condition),
                    &self.rebuild.classes(self.results),
                    |b| arm(b, branch.then_region),
                    |b| arm(b, branch.else_region),
                );
                return goes_on.get().then_some(answers);
            }
        };
        self.walk(b, arm, 0, Some(rest), round)
    }

    /// Writes what comes after `terminator`: `rest`, the next round or the
    /// results of the loop.
    fn finish(
        &self,
        b: &mut Builder,
        terminator: Terminator,
        rest: Option<&Rest<'_>>,
        round: &mut Round<'_>,
    ) -> Option<Vec<ValueId>> {
        match terminator.exit {
            Exit::Yield => {
                let rest = rest.expect("a branch that is yielded to");
                let values = fitted(self.rebuild, b, terminator, rest.results);
                self.rebuild.stand(rest.results, &values);
                self.walk(b, rest.region, rest.from, rest.outer, round)
            }
            Exit::Continue => {
                let source = self.rebuild.source();
                let params = source.values(source.region(self.body).params);
                let passed = fitted(self.rebuild, b, terminator, params);
                // Another arm of this round may be written after the next
                // round, so the old values have to mean this round's again.
                let before: Vec<_> = self
                    .named
                    .iter()
                    .map(|&value| self.rebuild.standing(value))
                    .collect();
                let answers = self.rounds(b, round.later, &passed, round.pass);
                for (&value, stood) in self.named.iter().zip(before) {
                    self.rebuild.restand(value, stood);
                }
                answers
            }
            Exit::Break => Some(fitted(self.rebuild, b, terminator, self.results)),
            Exit::Return | Exit::TailCall(_) => {
                self.rebuild.exit(b, terminator);
                None
            }
        }
    }
}

struct Round<'a> {
    /// The arms taken by the branches that are still to be written.
    taken: std::slice::Iter<'a, Taken>,
    later: &'a [Vec<Taken>],
    pass: &'a mut Unroll,
}

/// Converts the values of `terminator` to the classes of the old values in
/// `as_old`, which they replace.
fn fitted(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    terminator: Terminator,
    as_old: &[ValueId],
) -> Vec<ValueId> {
    rebuild
        .args(terminator.values)
        .into_iter()
        .zip(as_old)
        .map(|(value, &old)| {
            let class = rebuild.source().class(old);
            if b.class(value) == class {
                value
            } else {
                b.convert(class, value)
            }
        })
        .collect()
}

impl Pass for Unroll {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Loop { initial, body } = op else {
            return false;
        };
        let Some(rounds) = self.rounds.remove(&body) else {
            return false;
        };
        let source = rebuild.source();
        let params = source.values(source.region(body).params);
        let passed: Vec<ValueId> = rebuild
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
            .collect();
        let mut named = params.to_vec();
        named.extend(source.walk_within(body).flat_map(|(_, results)| results));
        let written = Written {
            rebuild,
            body,
            results,
            named,
        };
        if let Some(answers) = written.rounds(b, &rounds, &passed, self) {
            rebuild.stand(results, &answers);
        }
        self.rounds.insert(body, rounds);
        true
    }
}
