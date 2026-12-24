//! A loop of a few known rounds, written out round by round.
//!
//! A fold over `range(7)` counts in constants: each round's tests of the
//! count are known before the program runs. Writing the rounds out one
//! after another leaves no count, no test and no jump, and lets the passes
//! after this one share and fold what each round worked out from its
//! index: seven reads at seven known offsets from one address.
//!
//! A loop is written out where one test that decides whether it goes on
//! reads only constants in every round, its rounds are at most
//! [`MOST_ROUNDS`], and the rounds together hold at most [`MOST_WRITTEN`]
//! instructions that writing them out does not fold away, or up to
//! [`MOST_TURNED`] where the rounds hand on many values in other places: a
//! cipher's round permutes its words, each a move the loop makes and rounds
//! written out do not. One holding another loop is left as it is. What the
//! rounds add to a list one after another still finds room once: see
//! [`super::reserved`]. A list that more is then put in front of or built
//! round is left to its loop, which finds the room for that too.
//!
//! `range(9).all(fits)` also leaves at the first index that does not fit,
//! which only the running program finds. The rounds after such a test are
//! written in the arm that goes on:
//!
//! ```text
//! if fits(0) then (if fits(1) then ... else false) else false
//! ```

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::model::{Exit, Terminator, wrap};
use super::rewrite::{self, Pass, Rebuild};
use super::unread_params::reshapable;
use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// The most rounds written out, the last of which only leaves.
pub(super) const MOST_ROUNDS: usize = barb::ROUNDS_WRITTEN + 1;

/// The most instructions the rounds of one loop may come to, without the
/// constants and what is worked out from them.
const MOST_WRITTEN: usize = 320;

/// The most they may come to where values changing places pay for them.
const MOST_TURNED: usize = 1280;

/// Rounds that may leave early may never run, so they are written out only
/// where, beside the count, one instruction folds away for this many that
/// stay.
const LEAST_FOLDED: usize = 8;

/// `source` with each loop of a few known rounds written out, if any is.
#[must_use]
pub(super) fn unroll(source: &Program) -> Option<Program> {
    let mut constants = vec![None; source.values_count()];
    for (op, results) in source.ops.iter().zip(&source.results) {
        if let Op::Constant { value } = *op {
            constants[source.values(*results)[0].index()] = Some(value);
        }
    }
    for (param, passed) in passed_alike(source, &constants) {
        constants[param.index()] = passed;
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

/// The constant each parameter is, where every call passes that one: a loop
/// that is a function's own may count from what its callers write.
fn passed_alike(source: &Program, constants: &[Option<u64>]) -> HashMap<ValueId, Option<u64>> {
    let mut passed: HashMap<ValueId, Option<u64>> = HashMap::default();
    let mut enter = |function, args| {
        let Some(body) = source.function(function).body() else {
            return;
        };
        if !reshapable(source, function) {
            return;
        }
        let params = source.values(source.region(body).params);
        for (&param, &arg) in params.iter().zip(source.values(args)) {
            let known = constants[arg.index()];
            let all = passed.entry(param).or_insert(known);
            *all = all.filter(|_| *all == known);
        }
    };
    for op in &source.ops {
        if let Op::Call { function, args, .. } = *op {
            enter(function, args);
        }
    }
    for region in &source.regions {
        if let Some(Terminator {
            exit: Exit::TailCall(function),
            values,
            ..
        }) = region.terminator
        {
            enter(function, values);
        }
    }
    passed
}

/// The lists put behind another element, or copied into a longer one.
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

/// What a deciding branch does in one round.
#[derive(Clone, Copy)]
enum Taken {
    Then,
    Else,
    /// Its test is not known until the program runs, so both arms are
    /// written, each with what follows the branch.
    Either,
}

/// What follows a deciding branch, for an arm that yields to it.
struct Rest<'a> {
    region: RegionId,
    /// The first instruction after the branch.
    from: usize,
    /// What the branch answers.
    results: &'a [ValueId],
    outer: Option<&'a Self>,
}

/// Whether `region` holds a way out of the loop round it is in.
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

/// The rounds of a loop, worked out from the constants it counts in.
struct Counted<'a> {
    source: &'a Program,
    constants: &'a [Option<u64>],
    /// What a round is passed.
    params: &'a [ValueId],
    /// What this round has worked out as constants.
    round: HashMap<ValueId, u64>,
    /// What each deciding branch of this round does, in the order written.
    taken: Vec<Taken>,
    /// What this round passes the next, where one of its arms goes on.
    passed: Option<Vec<Option<u64>>>,
    /// How many instructions the rounds so far leave to run.
    written: usize,
    /// How many they work out from constants.
    folded: usize,
    /// How many values they hand on in the place of another.
    turned: usize,
    /// Whether a round leaves on what the program finds as it runs.
    early: bool,
    /// Whether some round leaves the loop and not the whole function.
    answers: bool,
}

impl<'a> Counted<'a> {
    fn new(source: &'a Program, constants: &'a [Option<u64>]) -> Self {
        Self {
            source,
            constants,
            params: &[],
            round: HashMap::default(),
            taken: Vec::new(),
            passed: None,
            written: 0,
            folded: 0,
            turned: 0,
            early: false,
            answers: false,
        }
    }

    /// What each round's branches do, where the loop is one to write out.
    ///
    /// One whose rounds are all found to leave the function has no answer for
    /// what follows it to read, though nothing reaches that.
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
        self.params = params;
        self.passed = Some(self.known_of(initial));
        let mut rounds = Vec::new();
        while let Some(passed) = self.passed.take() {
            if rounds.len() == MOST_ROUNDS {
                return None;
            }
            self.enter(params, &passed);
            self.walk(body, 0, None)?;
            // A loop of more words than registers loads and stores each turned.
            if self.written > MOST_WRITTEN && !self.pays(2 * self.turned) {
                return None;
            }
            rounds.push(std::mem::take(&mut self.taken));
        }
        if !self.answers && !source.values(results).is_empty() {
            return None;
        }
        // Every loop written out saves stepping and testing its count.
        let folded = self.folded.saturating_sub(2 * rounds.len());
        (!self.early || self.pays(folded)).then_some(rounds)
    }

    /// Whether `saved` instructions pay for those written.
    const fn pays(&self, saved: usize) -> bool {
        saved * LEAST_FOLDED >= self.written
    }

    /// Start a round whose parameters are passed these constants.
    fn enter(&mut self, params: &[ValueId], passed: &[Option<u64>]) {
        self.round.clear();
        for (&param, number) in params.iter().zip(passed) {
            if let Some(number) = *number {
                let class = self.source.class(param);
                self.round.insert(param, wrap(class, number));
            }
        }
    }

    /// Count `op` as one written out, or as one folded away where it reads
    /// only constants.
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

    /// Walk what a round does from an instruction of `region` on, if no
    /// more than one way through it goes on to another round.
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
            if self.written > MOST_TURNED {
                return None;
            }
        }
        self.finish(source.region(region).terminator?, rest)
    }

    /// Walk the arms `branch` may take, and `rest` after each.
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

    /// Go where `terminator` does: to `rest`, out of the loop or to the
    /// next round.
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
                let passed = self.source.values(terminator.values).iter();
                self.turned += (passed.zip(self.params))
                    .filter(|&(value, param)| value != param && self.params.contains(value))
                    .count();
                Some(())
            }
            Exit::Continue => None,
        }
    }

    /// What `op` answers at `class` where it reads only constants and the
    /// answer is one the class holds without wrapping.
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
    /// What the branches of each round of a loop do, by the loop's body.
    rounds: HashMap<RegionId, Vec<Vec<Taken>>>,
}

/// A loop being written out.
struct Written<'a> {
    rebuild: &'a Rebuild<'a>,
    body: RegionId,
    /// What the loop answers.
    results: &'a [ValueId],
    /// Every value a round names, which the next one names again.
    named: Vec<ValueId>,
}

impl Written<'_> {
    /// Write `rounds` from what the first is passed, and give what the loop
    /// answers, or `None` where every way through them leaves the function.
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

    /// Write what a round does from an instruction of `region` on, and
    /// every round after it.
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

    /// Write the arms `branch` may take, and `rest` after each.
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

    /// Write what `terminator` goes on to: `rest`, the next round or what
    /// the loop answers.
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
                // An arm of this round may be written after the next round.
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

/// A round being written.
struct Round<'a> {
    /// What its branches do, from the next one on.
    taken: std::slice::Iter<'a, Taken>,
    later: &'a [Vec<Taken>],
    pass: &'a mut Unroll,
}

/// What `terminator` carries, each value at the class of the old value in
/// `as_old` it becomes.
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
