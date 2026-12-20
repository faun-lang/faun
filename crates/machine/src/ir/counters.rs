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
//! A walk that writes a list where it lies finds its place as the length
//! less what is left. Where the count left starts at that length, the place
//! is the count done, and is inside the list wherever rounds are left. The
//! loop converts the length afresh, so equal conversions are one number.

use rustc_hash::FxHashMap as HashMap;

use barb::Bounds;

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::steady::{continues, kept, started, within};
use super::{
    Binary, Builder, Class, Exit, Op, Program, Range, RegionId, Relation, Terminator, ValueId,
};

pub(super) mod address;
pub(super) mod division;
pub(super) mod prefix;
pub(super) mod together;

/// `source` with each loop's count of rounds left read from the count of
/// rounds done, where nothing else reads it.
#[must_use]
pub fn counters(source: &Program) -> Program {
    let paired = paired_counters(source).unwrap_or_else(|| source.clone());
    carry(paired)
}

pub(crate) fn counters_owned(source: Program) -> Program {
    let paired = paired_counters(&source).unwrap_or(source);
    carry(paired)
}

/// `source` with each loop carrying addresses in place of counters used
/// only to reach memory, its counters otherwise as they are, for a machine
/// whose loads take no index.
pub(crate) fn carry_addresses(source: Program) -> Program {
    address::carry(&source, false).unwrap_or(source)
}

fn carry(paired: Program) -> Program {
    let divided = division::carry(&paired).unwrap_or(paired);
    address::carry(&divided, true).unwrap_or(divided)
}

fn paired_counters(source: &Program) -> Option<Program> {
    plan(source, source.bodies()).map(|mut pass| rewrite::rebuild(source, &mut pass))
}

pub(super) fn plan(
    source: &Program,
    roots: impl Iterator<Item = RegionId>,
) -> Option<impl Pass + '_> {
    let paired = Paired::of(source, roots);
    if paired.loops.is_empty() {
        return None;
    }
    Some(Counters {
        paired,
        loops: Vec::new(),
        ending: HashMap::default(),
        positions: HashMap::default(),
    })
}

/// A count of rounds left, and the parameter counting rounds done that
/// stands for it.
#[derive(Clone, Copy)]
struct Pair {
    left: usize,
    remaining: ValueId,
    done: Option<usize>,
    position: Option<Position>,
    base: Option<(ValueId, Class)>,
}

#[derive(Clone, Copy)]
struct Position {
    value: ValueId,
    length: ValueId,
    start: PositionStart,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PositionStart {
    Zero,
    Difference,
}

struct CountUses {
    tests: Vec<ValueId>,
    position: Option<Position>,
}

/// The pairs of each loop, by its body.
struct Paired {
    loops: HashMap<RegionId, Vec<Pair>>,
    /// The parameter each test of a count left reads, by the test.
    tests: HashMap<ValueId, ValueId>,
    /// Each step of a count left, which goes.
    steps: Vec<bool>,
    rising: HashMap<ValueId, ValueId>,
    indices: HashMap<ValueId, ValueId>,
    strides: HashMap<ValueId, ValueId>,
    /// Each constant read only by steps and tests that go, which goes too.
    unread: Vec<bool>,
    /// Each comparison of a count done with where it ends, made where the
    /// count left is not zero, which holds.
    below: Vec<bool>,
}

impl Paired {
    fn of(source: &Program, roots: impl Iterator<Item = RegionId>) -> Self {
        let definitions = source.definitions();
        let uses = source.use_counts();
        let mut paired = Self {
            loops: HashMap::default(),
            tests: HashMap::default(),
            steps: vec![false; source.values_count()],
            rising: HashMap::default(),
            indices: HashMap::default(),
            strides: HashMap::default(),
            unread: vec![false; source.values_count()],
            below: vec![false; source.values_count()],
        };
        let bodies =
            roots
                .flat_map(|body| source.walk_within(body))
                .filter_map(|(op, _)| match *op {
                    Op::Loop { initial, body } => Some((initial, body)),
                    _ => None,
                });
        for (initial, body) in bodies {
            let reading = Reading {
                source,
                definitions: &definitions,
                uses: &uses,
                body,
                initial: source.values(initial),
                rounds: continues(source, body),
            };
            let mut pairs = reading.pairs(&mut paired);
            if let [pair] = pairs.as_mut_slice() {
                pair.base = reading.stride(*pair, &mut paired);
            }
            if !pairs.is_empty() {
                paired.loops.insert(body, pairs);
            }
        }
        paired.unread = paired.unread_constants(&definitions, &uses);
        paired
    }

    /// Constants that nothing but the steps and tests that go reads.
    fn unread_constants(&self, definitions: &Definitions<'_>, uses: &[usize]) -> Vec<bool> {
        let mut reads = vec![0; uses.len()];
        let steps = (0..self.steps.len())
            .filter(|&at| self.steps[at])
            .map(ValueId::at);
        for gone in self.tests.keys().copied().chain(steps) {
            let operands = match definitions.op(gone) {
                Some(Op::Compare { left, right, .. } | Op::Binary { left, right, .. }) => {
                    [left, right]
                }
                _ => continue,
            };
            for operand in operands {
                if matches!(definitions.op(operand), Some(Op::Constant { .. })) {
                    reads[operand.index()] += 1;
                }
            }
        }
        reads
            .iter()
            .zip(uses)
            .map(|(&read, &used)| read > 0 && read == used)
            .collect()
    }
}

/// One loop being read for pairs.
struct Reading<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    uses: &'a [usize],
    body: RegionId,
    initial: &'a [ValueId],
    rounds: Vec<Vec<ValueId>>,
}

impl Reading<'_> {
    fn pairs(&self, paired: &mut Paired) -> Vec<Pair> {
        if self.rounds.is_empty() {
            return Vec::new();
        }
        let params = self.source.values(self.source.region(self.body).params);
        let mut pairs = Vec::new();
        for left in 0..params.len() {
            let Some(step) = self.stepped(left, Binary::Sub) else {
                continue;
            };
            let limit = (step == 1 && self.is_exact(left)).then_some(self.initial[left]);
            let Some(CountUses { tests, position }) = self.only_tested(left, limit) else {
                continue;
            };
            let done = (0..params.len())
                .find(|&done| done != left && self.stepped(done, Binary::Add) == Some(step));
            if !self.can_project(left, done, position) {
                continue;
            }
            let pair = Pair {
                left,
                remaining: params[left],
                done,
                position,
                base: None,
            };
            self.answer_below(pair, &tests, paired);
            for test in tests {
                paired.tests.insert(test, params[left]);
            }
            for round in &self.rounds {
                if done.is_some() {
                    paired.steps[round[left].index()] = true;
                } else {
                    paired.rising.insert(round[left], params[left]);
                }
            }
            pairs.push(pair);
        }
        pairs
    }

    /// Reuse the discarded countdown for base + counter * stride.
    /// The counter starts at zero and advances exactly once per round.
    /// A dynamic stride saves a multiply, while a constant may already fit
    /// the addressing mode. Keep both operands outside the loop.
    fn stride(&self, pair: Pair, paired: &mut Paired) -> Option<(ValueId, Class)> {
        let at = pair.done?;
        if pair.position.is_some()
            || self.rounds.len() != 1
            || !self.is_zero(self.initial[at])
            || !self.is_exact(at)
            || self.stepped(at, Binary::Add) != Some(1)
        {
            return None;
        }
        let source = self.source;
        let body = division::backedge(source, self.body)?;
        for (op, results) in source.walk(body) {
            let Op::Binary {
                op: Binary::Add,
                left,
                right,
            } = *op
            else {
                continue;
            };
            let index = results[0];
            for (product, base) in [(left, right), (right, left)] {
                let Some(step) = self.factor(at, product, base, index) else {
                    continue;
                };
                paired.steps[product.index()] = true;
                paired.indices.insert(index, pair.remaining);
                paired.strides.insert(self.rounds[0][pair.left], step);
                // Only the low bits are needed. The last advance can go
                // past the index bound, but its value is never read.
                let class = source
                    .class(index)
                    .width()
                    .map_or(Class::Word, Class::fixed);
                return Some((base, class));
            }
        }
        None
    }

    fn factor(
        &self,
        at: usize,
        product: ValueId,
        base: ValueId,
        index: ValueId,
    ) -> Option<ValueId> {
        let source = self.source;
        let params = source.values(source.region(self.body).params);
        let Op::Binary {
            op: Binary::Mul,
            left,
            right,
        } = self.definitions.op(product)?
        else {
            return None;
        };
        let step = if left == params[at] {
            right
        } else if right == params[at] {
            left
        } else {
            return None;
        };
        let fits = |v| source.class(v).fits(Class::Word, source.word());
        let outside =
            |v| !params.contains(&v) && !source.walk_within(self.body).any(|(_, r)| r.contains(&v));
        (self.uses[product.index()] == 1
            && self.constant(step).is_none()
            && [base, step, product, index].into_iter().all(fits)
            && matches!(source.class(product), Class::Bounded(_))
            && !source.class(product).wraps()
            && outside(step)
            && outside(base))
        .then_some(step)
    }

    fn can_project(&self, left: usize, done: Option<usize>, position: Option<Position>) -> bool {
        match (done, position) {
            (Some(done), Some(_)) => self.is_exact(done) && self.end(left, done).is_some(),
            (None, None) => false,
            (Some(_), None) | (None, Some(_)) => true,
        }
    }

    /// Answer each comparison of the count done of `pair` with where it
    /// ends, made where one of `tests` has failed: the count done is below.
    fn answer_below(&self, pair: Pair, tests: &[ValueId], paired: &mut Paired) {
        if !self.is_exact(pair.left) {
            return;
        }
        let direct = pair
            .done
            .filter(|&done| self.is_exact(done))
            .and_then(|done| {
                let end = self.end(pair.left, done)?;
                let param = self.source.values(self.source.region(self.body).params)[done];
                Some((param, end))
            });
        self.within_untested(self.body, tests, false, &mut |op, results| {
            if let Op::Compare {
                relation: Relation::Less,
                left,
                right,
            } = *op
                && (direct.is_some_and(|(done, end)| left == done && self.is_at_most(end, right))
                    || pair
                        .position
                        .is_some_and(|at| at.value == left && self.is_at_most(at.length, right)))
            {
                paired.below[results[0].index()] = true;
            }
        });
    }

    /// The constant every round steps parameter `at` by with `operation`,
    /// each step read by nothing but that round and every value a word holds.
    fn stepped(&self, at: usize, operation: Binary) -> Option<u64> {
        let param = self.source.values(self.source.region(self.body).params)[at];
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
                (true, false) => self.constant(right)?,
                (false, true) if operation == Binary::Add => self.constant(left)?,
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
    /// Also accepts one position, the length minus the count remaining.
    fn only_tested(&self, at: usize, limit: Option<ValueId>) -> Option<CountUses> {
        let param = self.source.values(self.source.region(self.body).params)[at];
        let mut tests = Vec::new();
        let mut steps = 0;
        let mut position = None;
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
                _ if position.is_none() => {
                    position = self.position_read(*op, results, param, limit);
                }
                _ => {}
            }
        }
        if self.uses[param.index()] != tests.len() + steps + usize::from(position.is_some())
            || tests.is_empty()
            || position.is_some_and(|pos| !self.guards_projection(at, &tests, pos.value))
        {
            return None;
        }
        Some(CountUses { tests, position })
    }

    fn position_read(
        &self,
        op: Op,
        results: &[ValueId],
        remaining: ValueId,
        limit: Option<ValueId>,
    ) -> Option<Position> {
        let Op::Binary {
            op: Binary::Monus,
            left: length,
            right,
        } = op
        else {
            return None;
        };
        if right != remaining
            || !self
                .source
                .class(length)
                .fits(Class::Word, self.source.word())
        {
            return None;
        }
        // Read the length where the loop starts, since the loop can convert
        // it again in each round.
        let length = self.source_of(limit?, length)?;
        Some(Position {
            value: results[0],
            length,
            start: self.position_start(limit, length, results[0]),
        })
    }

    fn position_start(
        &self,
        limit: Option<ValueId>,
        length: ValueId,
        position: ValueId,
    ) -> PositionStart {
        let Some(mut limit) = limit else {
            return PositionStart::Difference;
        };
        let Some(bits) = self.source.class(position).width() else {
            return PositionStart::Difference;
        };
        // Subtracting a truncation of the length leaves its low bits zero.
        while limit != length {
            if !self
                .source
                .class(limit)
                .fits(Class::Word, self.source.word())
                || self
                    .source
                    .class(limit)
                    .width()
                    .is_some_and(|kept| kept < bits)
            {
                return PositionStart::Difference;
            }
            let Some(Op::Convert { value }) = self.definitions.op(limit) else {
                return PositionStart::Difference;
            };
            limit = value;
        }
        PositionStart::Zero
    }

    /// The count starts at most at the length and only decreases where
    /// positive. The position there is strictly below the length.
    fn guards_projection(&self, at: usize, tests: &[ValueId], position: ValueId) -> bool {
        let mut needed: rustc_hash::FxHashSet<_> =
            self.rounds.iter().map(|round| round[at]).collect();
        needed.insert(position);
        self.within_untested(self.body, tests, false, &mut |_, results| {
            for value in results {
                needed.remove(value);
            }
        });
        needed.is_empty()
    }

    /// Whether parameter `at` and each step of it are numbers held exactly:
    /// bounded, and not wrapping at the word.
    fn is_exact(&self, at: usize) -> bool {
        let param = self.source.values(self.source.region(self.body).params)[at];
        let exact = |value: ValueId| {
            let class = self.source.class(value);
            matches!(class, Class::Bounded(_)) && !class.wraps()
        };
        exact(param) && self.rounds.iter().all(|round| exact(round[at]))
    }

    /// Where the count done ends, as the loop is started: what is left,
    /// where the count done starts at zero.
    fn end(&self, left: usize, done: usize) -> Option<ValueId> {
        (self.constant(self.initial[done]) == Some(0)).then_some(self.initial[left])
    }

    /// Whether `end` is no more than `value`: it is `value`, or conversions
    /// of it, each of which keeps at most its low bits.
    fn is_at_most(&self, end: ValueId, value: ValueId) -> bool {
        self.source_of(end, value).is_some()
    }

    /// `value` as `end` was made from it: `end`, or what conversions of it
    /// read, where that is the same number as `value`.
    fn source_of(&self, mut end: ValueId, value: ValueId) -> Option<ValueId> {
        loop {
            if self.is_same(end, value) {
                return Some(end);
            }
            match self.definitions.op(end) {
                Some(Op::Convert { value: from }) => end = from,
                _ => return None,
            }
        }
    }

    /// Whether two values are one number: one value, or one value converted
    /// to one class twice, as a length is before a loop and again inside it.
    fn is_same(&self, mut first: ValueId, mut second: ValueId) -> bool {
        loop {
            if first == second {
                return true;
            }
            match (self.definitions.op(first), self.definitions.op(second)) {
                (Some(Op::Convert { value: from }), Some(Op::Convert { value: other }))
                    if self.source.class(first) == self.source.class(second) =>
                {
                    first = from;
                    second = other;
                }
                _ => return false,
            }
        }
    }

    /// Pass `found` each instruction of `region` where one of `tests` has
    /// failed: in the arm of a branch on it that it failed, or after a
    /// branch on it whose other arm does not come back, within loops and
    /// branches.
    fn within_untested(
        &self,
        region: RegionId,
        tests: &[ValueId],
        mut untested: bool,
        found: &mut dyn FnMut(&Op, &[ValueId]),
    ) {
        for (op, results) in self.source.walk(region) {
            if untested {
                found(op, results);
            }
            match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.within_untested(then_region, tests, untested, found);
                    let tested = tests.contains(&condition);
                    self.within_untested(else_region, tests, untested || tested, found);
                    let comes_back = self
                        .source
                        .region(then_region)
                        .terminator
                        .is_some_and(|terminator| terminator.exit == Exit::Yield);
                    untested = untested || (tested && !comes_back);
                }
                Op::Loop { body, .. } => self.within_untested(body, tests, untested, found),
                _ => {}
            }
        }
    }

    fn constant(&self, value: ValueId) -> Option<u64> {
        match self.definitions.op(value) {
            Some(Op::Constant { value }) => Some(value),
            _ => None,
        }
    }

    fn is_zero(&self, value: ValueId) -> bool {
        self.constant(value) == Some(0)
    }
}

/// The rewrite: each paired loop started with the sum of its pair and
/// carried without what is left.
struct Counters {
    paired: Paired,
    /// What each loop being written drops, innermost last.
    loops: Vec<Option<Vec<bool>>>,
    /// For each count left that goes, by its old parameter: the count done
    /// as now written, and the sum it is tested against.
    ending: HashMap<ValueId, Ending>,
    positions: HashMap<ValueId, Projection>,
}

#[derive(Clone, Copy)]
struct Projection {
    left: ValueId,
    base: Option<ValueId>,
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
            Op::Compare { .. } if self.paired.below[results[0].index()] => {
                rebuild.stands_for(results[0], b.constant(Class::Word, 1));
                true
            }
            Op::If {
                condition,
                then_region,
                ..
            } if self.paired.below[condition.index()] => {
                self.taken(rebuild, b, then_region, results)
            }
            Op::Compare { .. } => self.test(rebuild, b, results[0]),
            Op::Binary {
                op: Binary::Mul, ..
            } if rebuild.standing(results[0]).is_some() => true,
            Op::Constant { .. } if self.paired.unread[results[0].index()] => true,
            Op::Binary {
                op: Binary::Monus | Binary::Add,
                ..
            } => self.position(rebuild, b, results[0]),
            Op::Binary { right, .. } if self.paired.rising.contains_key(&results[0]) => {
                let done = self.ending[&self.paired.rising[&results[0]]].done;
                let one = rebuild.value(right);
                let next = b.binary(Binary::Add, done, one);
                rebuild.stands_for(results[0], next);
                true
            }
            Op::Binary { left, .. } if self.paired.steps[results[0].index()] => {
                rebuild.stands_for(results[0], rebuild.value(left));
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
        let mut next = rebuild.args(terminator.values);
        // Advance after the last use of the old index so the register is free.
        for (value, step) in next
            .iter_mut()
            .zip(rebuild.source().values(terminator.values))
        {
            if let Some(&stride) = self.paired.strides.get(step) {
                *value = b.binary(Binary::Add, *value, rebuild.value(stride));
            }
        }
        b.continue_(&kept(&next, dropped));
        true
    }
}

impl Counters {
    fn test(&self, rebuild: &Rebuild<'_>, b: &mut Builder, result: ValueId) -> bool {
        let Some(left) = self.paired.tests.get(&result) else {
            return false;
        };
        let Ending { done, end } = self.ending[left];
        let test = b.compare(Relation::Equal, done, end);
        rebuild.stands_for(result, test);
        true
    }

    fn position(&self, rebuild: &Rebuild<'_>, b: &mut Builder, result: ValueId) -> bool {
        if let Some(&slot) = self.paired.indices.get(&result) {
            let index = b.convert(rebuild.source().class(result), rebuild.value(slot));
            rebuild.stands_for(result, index);
            return true;
        }
        let Some(&Projection { left, base }) = self.positions.get(&result) else {
            return false;
        };
        let class = rebuild.source().class(result);
        let done = self.ending[&left].done;
        let storage = class.width().map_or(Class::Word, Class::fixed);
        let Some(base) = base else {
            rebuild.stands_for(result, b.convert(class, done));
            return true;
        };
        let done = if b.class(done).fits(storage, b.word()) {
            done
        } else {
            b.convert(storage, done)
        };
        let value = b.binary_at(class, Binary::Add, base, done);
        rebuild.stands_for(result, value);
        true
    }

    fn start_pair(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        pair: Pair,
        start: ValueId,
        param: ValueId,
    ) {
        let Some(Position {
            value,
            length,
            start: position_start,
        }) = pair.position
        else {
            return;
        };
        let length = rebuild.value(length);
        let base = (length != start && position_start == PositionStart::Difference).then(|| {
            let delta = b.binary_at(Class::Word, Binary::Sub, length, start);
            let storage = rebuild
                .source()
                .class(value)
                .width()
                .map_or(Class::Word, Class::fixed);
            b.convert(storage, delta)
        });
        self.positions
            .insert(value, Projection { left: param, base });
    }

    /// The arm a branch known to take it takes, written in its place: what
    /// it yields is what the branch returns.
    fn taken(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        arm: RegionId,
        results: &[ValueId],
    ) -> bool {
        let source = rebuild.source();
        let region = source.region(arm);
        let Some(terminator) = region.terminator else {
            return false;
        };
        if terminator.exit != Exit::Yield || !source.values(region.params).is_empty() {
            return false;
        }
        for (op, written) in source.walk(arm) {
            if !Pass::op(self, rebuild, b, *op, written) {
                rebuild.copy(b, *op, written, self);
            }
        }
        for (&result, &value) in results.iter().zip(source.values(terminator.values)) {
            rebuild.stands_for(result, rebuild.value(value));
        }
        true
    }

    // Products of two enclosing values are fixed for the entire walk.
    // Only move total, word-sized arithmetic on the recurring path.
    fn products(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, body: RegionId) {
        let source = rebuild.source();
        let Some(step) = division::backedge(source, body) else {
            return;
        };
        for (&op, results) in source.walk(step) {
            if let Op::Binary {
                op: Binary::Mul,
                left,
                right,
            } = op
                && rebuild.standing(left).is_some()
                && rebuild.standing(right).is_some()
                && [left, right, results[0]]
                    .iter()
                    .all(|&v| source.class(v).fits(Class::Word, source.word()))
            {
                rebuild.copy(b, op, results, self);
            }
        }
    }

    /// Write the loop of `body` without the counts left its pairs replace,
    /// or copy it where it has none.
    fn loop_(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: Range,
        body: RegionId,
        results: &[ValueId],
    ) -> bool {
        let Some(pairs) = self.paired.loops.get(&body).cloned() else {
            self.loops.push(None);
            rebuild.copy(b, Op::Loop { initial, body }, results, self);
            self.loops.pop();
            return true;
        };
        let source = rebuild.source();
        let params = source.values(source.region(body).params);
        self.products(rebuild, b, body);
        let mut before = started(rebuild, b, initial, body);
        let mut dropped = vec![false; params.len()];
        let ends: Vec<(Pair, ValueId)> = pairs
            .iter()
            .map(|&pair| self.start_counter(rebuild, b, pair, &mut before, &mut dropped))
            .collect();
        self.loops.push(Some(dropped.clone()));
        let fresh = b.loop_(
            &kept(&before, &dropped),
            &rebuild.classes(results),
            |b, now| {
                let own = within(&before, &dropped, now);
                for &(pair, end) in &ends {
                    let done = own[pair.done.unwrap_or(pair.left)];
                    self.ending.insert(params[pair.left], Ending { done, end });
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

    fn start_counter(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        pair: Pair,
        before: &mut [ValueId],
        dropped: &mut [bool],
    ) -> (Pair, ValueId) {
        let left = before[pair.left];
        self.start_pair(rebuild, b, pair, left, pair.remaining);
        if let Some(done) = pair.done {
            if let Some((base, class)) = pair.base {
                before[pair.left] = b.convert(class, rebuild.value(base));
            } else {
                dropped[pair.left] = true;
            }
            (pair, ending(b, before[done], left))
        } else {
            before[pair.left] = b.constant(b.class(left).down_to_zero(), 0);
            (pair, left)
        }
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
