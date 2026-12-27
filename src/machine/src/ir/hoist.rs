//! What every round of a loop works out alike, worked out once before it.
//!
//! A walk along a row reads the rows above and below it for every cell:
//! which rows they are, their addresses and their lengths are the same all
//! along the row, and each cell worked them out again.
//!
//! ```text
//! loop(at, row):                    if at == end then done
//!   if at == end then done          else
//!   else                              above = rows[(row + n - 1) % n]
//!     above = rows[(row + n - 1) % n] loop(at, row):
//!     ...above[at]...                   if at == end then done
//!     continue(at + 1, row)             else ...above[at]...
//! ```
//!
//! Arithmetic whose bounds hold even for an empty loop can precede the
//! entry test. Other work, such as reading a row from a buffer, goes
//! under a copy of those tests, asked of what starts the loop: it is worked
//! out only where the first round would have worked it out, by a program
//! that reads nothing the loop would not have read. The tests are cheap
//! and asked once more each time the loop starts.
//!
//! Only instructions that write nothing go, each a number of one word, and
//! only from the part of a round every pass through it reaches: one after a
//! branch that may leave, a call or a loop within waits for it.
//!
//! The remainder of a loop's count by a divisor its rounds do not change
//! is not alike, but each round's is one past the last. The loop carries
//! it: the first is worked out under the same tests, and each time the
//! loop goes round it is stepped, a sum, a test and a choice in place of a
//! division. Enter through [`hoist`].

use barb::Bounds;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::model::{Exit, Terminator};
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// What justifies copying the entry tests of a loop: a division,
/// or as much in reads and products, each a [`READ`].
const WORTH: usize = DIVISION;
const DIVISION: usize = 8;
const READ: usize = 2;
/// A quotient or a remainder by a constant.
const QUOTIENT: usize = 3;

/// `source` with what each loop's rounds work out alike worked out before
/// the loop, for a target whose word is `word_bits` wide, or `None` where
/// no loop has enough of it.
#[must_use]
pub(super) fn hoist(source: &Program, word_bits: u16) -> Option<Program> {
    let written = Written {
        wrote: source.definitions(),
        word_bits,
    };
    let mut plans = HashMap::default();
    for (op, results) in source.ops.iter().zip(&source.results) {
        if let Op::Loop { body, .. } = *op
            && let Some(plan) = Plan::find(&written, body)
            && (plan.comes_back || source.values(*results).is_empty())
        {
            plans.insert(body, plan);
        }
    }
    if plans.is_empty() {
        return None;
    }
    let hoisted = plans
        .values()
        .flat_map(|plan: &Plan| plan.hoisted.iter().map(|(_, results)| results[0]))
        .collect();
    let mut pass = Hoist {
        plans,
        hoisted,
        remainders: HashMap::default(),
        loops: Vec::new(),
    };
    Some(rewrite::rebuild(source, &mut pass))
}

/// Definitions and the width available for hoisted arithmetic.
struct Written<'a> {
    wrote: super::definitions::Definitions<'a>,
    word_bits: u16,
}

/// Bounds of a calculation that needs no guard. In particular, never
/// introduce a division on a path where the divisor could be zero.
fn arithmetic(op: Op, bounds: impl Fn(ValueId) -> Option<Bounds>) -> Option<Bounds> {
    match op {
        Op::Constant { value } => Some(Bounds::at(value)),
        Op::Convert { value } => bounds(value),
        Op::Binary { op, left, right } => {
            let (a, b) = (bounds(left)?, bounds(right)?);
            match op {
                Binary::Mul => Some(a.times(b)),
                Binary::Add => Some(a.plus(b)),
                Binary::Div if b.low > 0 => Some(a.quotient(b)),
                Binary::Mod if b.low > 0 => Some(a.remainder(b)),
                _ => None,
            }
        }
        _ => None,
    }
}

impl Written<'_> {
    /// Whether `value` is a number a word holds.
    fn fits_a_word(&self, value: ValueId) -> bool {
        match self.wrote.source.class(value) {
            Class::Word => true,
            class @ Class::Bounded(_) => class.width().is_some_and(|bits| bits <= self.word_bits),
            _ => false,
        }
    }

    /// Check the arithmetic in order, without any facts from the entry
    /// tests. For instance, a remainder by 9 can be fitted to 0..8 even
    /// if the loop does no work. A load or a fit we cannot prove must wait.
    fn before_tests(&self, work: &[(Op, Vec<ValueId>)]) -> bool {
        let source = self.wrote.source;
        let mut known = HashMap::default();
        for (op, results) in work {
            let &[result] = results.as_slice() else {
                return false;
            };
            let Some(held) = source.class(result).facts() else {
                return false;
            };
            let bounds = |v| known.get(&v).copied().or_else(|| source.class(v).facts());
            let Some(range) = arithmetic(*op, bounds) else {
                return false;
            };
            if !self.fits_a_word(result) || !range.within(held) {
                return false;
            }
            known.insert(result, range);
        }
        true
    }

    /// Split a nonwrapping addition into a base and a constant offset.
    fn offset(&self, value: ValueId) -> Option<(ValueId, u64)> {
        let class = self.wrote.source.class(value);
        if !matches!(class, Class::Bounded(_)) || class.wraps() {
            return None;
        }
        let [a, b] = self.wrote.op(value)?.binary_inputs(Binary::Add)?;
        let number = |v| self.wrote.source.constant_value(v);
        number(b)
            .map(|n| (a, n))
            .or_else(|| number(a).map(|n| (b, n)))
    }

    /// The sums and differences that make `value` from one of `counts` and
    /// what is `steady`, the first first, where none of them can wrap.
    fn sums_past(
        &self,
        mut value: ValueId,
        counts: &HashSet<ValueId>,
        steady: impl Fn(ValueId) -> bool,
    ) -> Option<Vec<(Op, Vec<ValueId>)>> {
        let mut sums = Vec::new();
        while !counts.contains(&value) {
            let class = self.wrote.source.class(value);
            let op = self.wrote.op(value)?;
            let (kind, [left, right]) = op.binary()?;
            if !matches!(class, Class::Bounded(_)) || class.wraps() {
                return None;
            }
            let rest = match kind {
                Binary::Add | Binary::Sub if steady(right) => left,
                Binary::Add if steady(left) => right,
                _ => return None,
            };
            sums.push((op, vec![value]));
            value = rest;
        }
        sums.reverse();
        Some(sums)
    }
}

/// A remainder of a count by a divisor its loop does not change, which
/// the loop carries and steps each round in place of dividing.
struct Carried {
    remainder: ValueId,
    next: Next,
    /// What works out the first round's: the sums from the count to what
    /// is divided, then the division.
    first: Vec<(Op, Vec<ValueId>)>,
}

#[derive(Clone, Copy)]
enum Next {
    Increment { divisor: ValueId },
    Reuse { remainder: ValueId },
}

/// A test a round makes before its work: a region ending in a branch, one
/// arm of which leaves the loop and the other holds the rest of the round.
pub(super) struct Test {
    region: RegionId,
    pub(super) condition: ValueId,
    /// What the branch answers.
    results: Vec<ValueId>,
    leaving: RegionId,
    pub(super) staying: RegionId,
    /// Whether the arm that leaves is the one taken where the condition
    /// holds.
    pub(super) leaves_first: bool,
}

struct Plan {
    tests: Vec<Test>,
    hoisted: Vec<(Op, Vec<ValueId>)>,
    carried: Vec<Carried>,
    /// Whether a round may break, so that what follows the loop is reached.
    comes_back: bool,
}

impl Plan {
    fn find(written: &Written<'_>, body: RegionId) -> Option<Self> {
        let source = written.wrote.source;
        let rounds = source.exits(body, Exit::Continue);
        if rounds.is_empty() || source.every(body).any(holds_claims) {
            return None;
        }
        let mut changing = HashSet::default();
        let mut counts = HashSet::default();
        for (at, &param) in source.params(body).iter().enumerate() {
            if rounds.iter().any(|r| r[at] != param) {
                changing.insert(param);
                if rounds
                    .iter()
                    .all(|r| written.offset(r[at]) == Some((param, 1)))
                {
                    counts.insert(param);
                }
            }
        }
        for (_, results) in source.walk_within(body) {
            changing.extend(results.iter().copied());
        }
        let (mut tests, work) = tests(source, body);
        let alike = Alike::of(source, work, &changing);
        let carried = if source.every(body).any(divides) {
            Vec::new()
        } else {
            alike.carried(written, work, &counts)
        };
        let divisors = alike.divisors(work, &counts);
        let hoisted = alike.worth_hoisting(&carried, &divisors);
        let divisions = carried.len() + divisors.len();
        let saved: usize = hoisted.iter().map(|(op, _)| worth(source, op)).sum();
        if divisions == 0 && !hoisted.is_empty() && written.before_tests(&hoisted) {
            tests.clear();
        } else if saved + divisions * DIVISION < WORTH {
            return None;
        }
        Some(Self {
            tests,
            hoisted,
            carried,
            comes_back: source.has_exit(body, Exit::Break),
        })
    }
}

/// A quotient, which the pass that carries a count's quotient and
/// remainder together looks for.
const fn divides(op: &Op) -> bool {
    matches!(
        op,
        Op::Binary {
            op: Binary::Div,
            ..
        }
    )
}

/// The instructions of a loop's work that every round reaches and that
/// read nothing a round makes.
struct Alike<'a> {
    source: &'a Program,
    /// What a round of the loop makes.
    changing: &'a HashSet<ValueId>,
    made: HashSet<ValueId>,
    instructions: Vec<(Op, Vec<ValueId>)>,
}

impl<'a> Alike<'a> {
    fn of(source: &'a Program, work: RegionId, changing: &'a HashSet<ValueId>) -> Self {
        let mut alike = Self {
            source,
            changing,
            made: HashSet::default(),
            instructions: Vec::new(),
        };
        for (op, results) in source.walk(work) {
            if !goes_on(source, op) {
                break;
            }
            let goes = match *op {
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    alike.holds(condition)
                        && !results.is_empty()
                        && results.iter().all(|&result| is_number(source, result))
                        && alike.arm(then_region)
                        && alike.arm(else_region)
                }
                _ => {
                    writes_nothing(source, op, results)
                        && source.operands(op).all(|value| alike.holds(value))
                }
            };
            if goes {
                alike.made.extend(results);
                alike.instructions.push((*op, results.to_vec()));
            }
        }
        alike
    }

    /// Whether `value` is the same every round.
    fn holds(&self, value: ValueId) -> bool {
        !self.changing.contains(&value) || self.made.contains(&value)
    }

    /// Whether `arm` only answers its branch, from what is the same every
    /// round and what it works out from that, writing nothing.
    fn arm(&self, arm: RegionId) -> bool {
        let source = self.source;
        let mut within = HashSet::default();
        let Some(yields) = source.yielded(arm) else {
            return false;
        };
        for (op, results) in source.walk(arm) {
            if !writes_nothing(source, op, results)
                || !source
                    .operands(op)
                    .all(|v| within.contains(&v) || self.holds(v))
            {
                return false;
            }
            within.extend(results.iter().copied());
        }
        yields.iter().all(|&v| within.contains(&v) || self.holds(v))
    }

    /// The remainders in `work`, reached every round, of what is a steady
    /// way past one of `counts` by a steady divisor that is not a constant.
    fn carried(
        &self,
        written: &Written<'_>,
        work: RegionId,
        counts: &HashSet<ValueId>,
    ) -> Vec<Carried> {
        let source = self.source;
        let mut carried = Vec::new();
        let mut positions = HashMap::default();
        for (op, results) in source.walk(work) {
            if !goes_on(source, op) {
                break;
            }
            let Some((Binary::Mod, [left, right])) = op.binary() else {
                continue;
            };
            let numbers = [left, right, results[0]];
            if !self.holds(right)
                || source.constant_value(right).is_some()
                || !numbers.into_iter().all(|value| written.fits_a_word(value))
            {
                continue;
            }
            if let Some(mut first) = written.sums_past(left, counts, |value| self.holds(value)) {
                first.push((*op, results.to_vec()));
                let (base, offset) = written.offset(left).unwrap_or((left, 0));
                positions.insert((base, offset, right), carried.len());
                carried.push(Carried {
                    remainder: results[0],
                    next: Next::Increment { divisor: right },
                    first,
                });
            }
        }
        // Every dividend here advances by exactly one. So (i + k + 1) % d
        // already gives the next (i + k) % d, including when d is zero.
        for (&(base, offset, divisor), &at) in &positions {
            if let Some(next) = offset.checked_add(1)
                && let Some(&other) = positions.get(&(base, next, divisor))
            {
                carried[at].next = Next::Reuse {
                    remainder: carried[other].remainder,
                };
            }
        }
        carried
    }

    /// What each round makes alike and divides one of `counts` by. Known
    /// before the loop, it lets the loop carry the quotient.
    fn divisors(&self, work: RegionId, counts: &HashSet<ValueId>) -> HashSet<ValueId> {
        self.source
            .walk(work)
            .filter_map(|(op, _)| match *op {
                Op::Binary {
                    op: Binary::Div,
                    left,
                    right,
                } if counts.contains(&left) && self.made.contains(&right) => Some(right),
                _ => None,
            })
            .filter(|&divisor| self.source.constant_value(divisor).is_none())
            .collect()
    }

    /// The instructions worth hoisting, those that make `divisors`, and
    /// what they and the first of each of `carried` read. What costs little
    /// goes only where one of those reads it: held across the loop for its
    /// own sake, it takes a register the loop wants.
    fn worth_hoisting(
        &self,
        carried: &[Carried],
        divisors: &HashSet<ValueId>,
    ) -> Vec<(Op, Vec<ValueId>)> {
        let source = self.source;
        let mut needed: HashSet<ValueId> = carried
            .iter()
            .flat_map(|carried| &carried.first)
            .flat_map(|(op, _)| source.operands(op))
            .chain(divisors.iter().copied())
            .collect();
        let mut hoisted = Vec::new();
        for (op, results) in self.instructions.iter().rev() {
            if worth(source, op) >= READ || results.iter().any(|result| needed.contains(result)) {
                needed.extend(source.operands(op));
                if let Some((_, arms)) = op.branch() {
                    for arm in arms {
                        needed.extend(source.walk(arm).flat_map(|(op, _)| source.operands(op)));
                        let end = source.region(arm).terminator.expect("an arm that answers");
                        needed.extend(source.values(end.values));
                    }
                }
                hoisted.push((*op, results.clone()));
            }
        }
        hoisted.reverse();
        hoisted
    }
}

fn is_number(source: &Program, value: ValueId) -> bool {
    matches!(source.class(value), Class::Word | Class::Bounded(_))
}

const fn holds_claims(op: &Op) -> bool {
    matches!(op, Op::Claim { .. } | Op::Release { .. } | Op::Keep { .. })
}

/// What hoisting `op` saves a round. A quotient by a constant is a wide
/// product and a shift, and a product by one, or a quotient by a power of
/// two, is a shift and a sum or two.
fn worth(source: &Program, op: &Op) -> usize {
    use barb::float::Operation;
    match *op {
        Op::Binary {
            op: Binary::Div | Binary::Mod,
            right,
            ..
        } if source
            .constant_value(right)
            .is_some_and(|by| !by.is_power_of_two()) =>
        {
            QUOTIENT
        }
        Op::Binary {
            op: Binary::Div | Binary::Mod | Binary::Mul | Binary::MulHigh,
            left,
            right,
        } if source.constant_value(left).is_some() || source.constant_value(right).is_some() => 1,
        Op::Binary {
            op: Binary::Div | Binary::Mod,
            ..
        } => DIVISION,
        Op::Float { float, .. } if matches!(float.operation, Operation::Div | Operation::Sqrt) => {
            DIVISION
        }
        Op::Binary {
            op: Binary::Mul | Binary::MulHigh,
            ..
        }
        | Op::BufferField { .. }
        | Op::Float { .. } => READ,
        Op::Constant { .. } | Op::Convert { .. } => 0,
        _ => 1,
    }
}

/// The tests the round of `body` makes before its work, outermost first,
/// and the region of the work.
pub(super) fn tests(source: &Program, body: RegionId) -> (Vec<Test>, RegionId) {
    let mut tests = Vec::new();
    let mut region = body;
    while let Some(test) = test(source, region, region == body) {
        region = test.staying;
        tests.push(test);
    }
    (tests, region)
}

/// `region` as a test: instructions that write nothing, then a branch one
/// arm of which leaves at once and the other may go round.
fn test(source: &Program, region: RegionId, outermost: bool) -> Option<Test> {
    let mut ops = source.walk(region);
    let Some((
        &Op::If {
            condition,
            then_region,
            else_region,
        },
        results,
    )) = ops.next_back()
    else {
        return None;
    };
    if !ops.all(|(op, results)| writes_nothing(source, op, results)) {
        return None;
    }
    // An arm that answers the branch leaves where the region hands that
    // on at once: out of the loop, or to a test around it that does.
    let handed_on = match source.region(region).terminator.map(|end| end.exit) {
        Some(Exit::Break | Exit::Return) => true,
        Some(Exit::Yield) => !outermost,
        _ => false,
    };
    let leaves = |arm| leaves_at_once(source, arm, handed_on);
    let goes_round = |arm| source.has_exit(arm, Exit::Continue);
    let (leaving, staying) = if leaves(then_region) && goes_round(else_region) {
        (then_region, else_region)
    } else if leaves(else_region) && goes_round(then_region) {
        (else_region, then_region)
    } else {
        return None;
    };
    Some(Test {
        region,
        condition,
        results: results.to_vec(),
        leaving,
        staying,
        leaves_first: leaving == then_region,
    })
}

/// Whether `arm` makes no more than an empty list and then breaks or returns, or answers a
/// branch whose answer is `handed_on` out of the loop.
fn leaves_at_once(source: &Program, arm: RegionId, handed_on: bool) -> bool {
    let leaves = match source.region(arm).terminator.map(|end| end.exit) {
        Some(Exit::Break | Exit::Return) => true,
        Some(Exit::Yield) => handed_on,
        _ => false,
    };
    leaves
        && source.walk(arm).all(|(op, results)| {
            matches!(op, Op::BufferEmpty { .. }) || writes_nothing(source, op, results)
        })
}

/// Whether `op` is a number of one word worked out from others, writing
/// nothing and reading only what the program says is there.
fn writes_nothing(source: &Program, op: &Op, results: &[ValueId]) -> bool {
    let is_number = |value: ValueId| is_number(source, value);
    let &[result] = results else {
        return false;
    };
    if !is_number(result) {
        return false;
    }
    match *op {
        Op::Constant { .. } => true,
        Op::Binary { .. }
        | Op::Compare { .. }
        | Op::Shift { .. }
        | Op::Convert { .. }
        | Op::Select { .. }
        | Op::Count { .. }
        | Op::SwapBytes { .. }
        | Op::Float { .. } => source.operands(op).all(is_number),
        Op::BufferField { start, .. } => is_number(start),
        _ => false,
    }
}

/// Whether the instruction after `op` is reached wherever `op` is.
fn goes_on(source: &Program, op: &Op) -> bool {
    match *op {
        branch @ Op::If { .. } => branch.regions().all(|arm| {
            source.region(arm).terminator.map(|end| end.exit) == Some(Exit::Yield)
                && source.walk(arm).all(|(op, _)| goes_on(source, op))
        }),
        Op::Loop { .. } | Op::Call { .. } => false,
        _ => true,
    }
}

struct Hoist {
    plans: HashMap<RegionId, Plan>,
    /// What each hoisted instruction answers.
    hoisted: HashSet<ValueId>,
    /// What a loop being written carries for each remainder it steps.
    remainders: HashMap<ValueId, ValueId>,
    /// For each loop being written, the innermost last, what it carries
    /// for each remainder and how the next round gets it.
    loops: Vec<Vec<(ValueId, Next)>>,
}

impl Hoist {
    /// Write the tests of `plan` from `level` in, the hoisted instructions
    /// under them and then the loop, and say what the loop answers.
    fn under(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        plan: &Plan,
        level: usize,
        (op, results): (Op, &[ValueId]),
    ) -> Vec<ValueId> {
        let source = rebuild.source();
        let Some(test) = plan.tests.get(level) else {
            for (op, results) in &plan.hoisted {
                rebuild.copy(b, *op, results, self);
            }
            self.carrying(rebuild, b, plan, (op, results));
            return rebuild.values(results);
        };
        let mut ops = source.walk(test.region);
        ops.next_back();
        for (op, results) in ops {
            rebuild.plain(b, *op, results);
        }
        // The arm that leaves is written first: the loop, once written,
        // stands where what the arm reads stood.
        let condition = rebuild.value(test.condition);
        let leaves = if test.leaves_first {
            condition
        } else {
            let zero = b.constant(b.class(condition), 0);
            b.compare(Relation::Equal, condition, zero)
        };
        let this = std::cell::RefCell::new(self);
        let classes = rebuild.classes(results);
        b.if_(
            leaves,
            &classes,
            |b| leave(rebuild, b, plan, level, results),
            |b| {
                let answered = this
                    .borrow_mut()
                    .under(rebuild, b, plan, level + 1, (op, results));
                if plan.comes_back {
                    b.yield_(&answered);
                }
            },
        )
    }
}

impl Hoist {
    /// Write the loop `op`, carrying each remainder `plan` has it step from
    /// the first, worked out here from what starts the loop.
    fn carrying(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        plan: &Plan,
        (op, results): (Op, &[ValueId]),
    ) {
        let Op::Loop { initial, body } = op else {
            unreachable!("a plan is of a loop");
        };
        let mut starting = rebuild.started(b, initial, body);
        let own = starting.len();
        let mut held = rebuild.held(body);
        held.resize(own + plan.carried.len(), Class::Word);
        for carried in &plan.carried {
            for (op, results) in &carried.first {
                rebuild.plain(b, *op, results);
            }
            let first = rebuild.value(carried.remainder);
            starting.push(b.convert(Class::Word, first));
        }
        let answered = b.loop_at(&held, &starting, &rebuild.classes(results), |b, params| {
            let (params, remainders) = params.split_at(own);
            let carried = plan.carried.iter().zip(remainders);
            self.remainders.extend(
                carried
                    .clone()
                    .map(|(carried, &now)| (carried.remainder, now)),
            );
            self.loops
                .push(carried.map(|(carried, &now)| (now, carried.next)).collect());
            rebuild.region(b, body, params, self);
            self.loops.pop();
        });
        rebuild.stand(results, &answered);
    }
}

/// Leave as the loop does where the test at `level` of `plan` is done
/// before its first round: answer what the arm that leaves hands on,
/// through each region around it, or return it where the round does.
fn leave(rebuild: &Rebuild<'_>, b: &mut Builder, plan: &Plan, level: usize, results: &[ValueId]) {
    let source = rebuild.source();
    let test = &plan.tests[level];
    for (op, results) in source.walk(test.leaving) {
        rebuild.plain(b, *op, results);
    }
    let mut end = source.region(test.leaving).terminator;
    for test in plan.tests[..=level].iter().rev() {
        let handed = end.expect("an arm that leaves hands something on");
        if handed.exit != Exit::Yield {
            break;
        }
        let values = fitted(rebuild, b, rebuild.args(handed.values), &test.results);
        rebuild.stand(&test.results, &values);
        end = source.region(test.region).terminator;
    }
    let last = end.expect("a round that leaves with what its tests hand on");
    let values = rebuild.args(last.values);
    if last.exit == Exit::Return {
        b.leave(Exit::Return, &values);
    } else {
        let values = fitted(rebuild, b, values, results);
        b.yield_(&values);
    }
}

/// `values`, each at the class of the old value in `as_old` it becomes.
fn fitted(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    values: Vec<ValueId>,
    as_old: &[ValueId],
) -> Vec<ValueId> {
    values
        .into_iter()
        .zip(as_old)
        .map(|(value, &old)| b.convert(rebuild.source().class(old), value))
        .collect()
}

impl Pass for Hoist {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Loop { initial, body } = op {
            let Some(plan) = self.plans.remove(&body) else {
                self.loops.push(Vec::new());
                rebuild.copy(b, op, results, self);
                self.loops.pop();
                return true;
            };
            let source = rebuild.source();
            let params = source.params(body);
            rebuild.stand(params, &rebuild.started(b, initial, body));
            let answered = self.under(rebuild, b, &plan, 0, (op, results));
            rebuild.stand(results, &answered);
            return true;
        }
        let Some(&first) = results.first() else {
            return false;
        };
        if let Some(&carried) = self.remainders.get(&first) {
            // The loop steps the remainder on to a round that may not
            // divide, so it fits its class only here.
            let fitted = b.fit_word(rebuild.source().class(first), carried);
            rebuild.stands_for(first, fitted);
            return true;
        }
        self.hoisted.contains(&first)
    }

    /// A loop that carries remainders hands on each one stepped.
    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let carried = match self.loops.last() {
            Some(carried) if terminator.exit == Exit::Continue && !carried.is_empty() => carried,
            _ => return false,
        };
        let mut values = rebuild.args(terminator.values);
        for &(now, next) in carried {
            values.push(match next {
                Next::Increment { divisor } => one_past(b, now, rebuild.value(divisor)),
                Next::Reuse { remainder } => self.remainders[&remainder],
            });
        }
        b.leave(Exit::Continue, &values);
        true
    }
}

/// The word one past the word `remainder` as a remainder by `divisor`: one
/// more, or zero where that is `divisor`.
fn one_past(b: &mut Builder, remainder: ValueId, divisor: ValueId) -> ValueId {
    let divisor = b.convert(Class::Word, divisor);
    let one = b.constant(Class::Word, 1);
    let next = b.binary_at(Class::Word, Binary::Add, remainder, one);
    let around = b.compare(Relation::Equal, next, divisor);
    b.if_one(
        around,
        Class::Word,
        |b| b.constant(Class::Word, 0),
        |_| next,
    )
}
