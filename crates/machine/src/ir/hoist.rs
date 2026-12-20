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
//! A loop tests whether it leaves before it works, so what is hoisted goes
//! under a copy of those tests, asked of what starts the loop: it is worked
//! out only where the first round would have worked it out, by a program
//! that reads nothing the loop would not have read. The tests are cheap
//! and asked once more each time the loop starts.
//!
//! Only instructions that write nothing go, each a number of one word, and
//! only from the part of a round every pass through it reaches: one after a
//! branch that may leave, a call or a loop within waits for it. Enter
//! through [`hoist`].

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::model::Exit;
use super::rewrite::{self, Pass, Rebuild};
use super::steady::{continues, started};
use super::{Binary, Builder, Class, Op, Program, RegionId, Relation, ValueId};

/// What the instructions hoisted from one loop must come to: a division,
/// or as much in reads and products, each a [`READ`].
const WORTH: usize = DIVISION;
const DIVISION: usize = 8;
const READ: usize = 2;

/// `source` with what each loop's rounds work out alike worked out before
/// the loop, or `None` where no loop has enough of it.
#[must_use]
pub(super) fn hoist(source: &Program) -> Option<Program> {
    let mut constants = HashSet::default();
    for (op, results) in source.ops.iter().zip(&source.results) {
        if matches!(op, Op::Constant { .. }) {
            constants.insert(source.values(*results)[0]);
        }
    }
    let mut plans = HashMap::default();
    for op in &source.ops {
        if let Op::Loop { body, .. } = *op
            && let Some(plan) = Plan::find(source, &constants, body)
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
    Some(rewrite::rebuild(source, &mut Hoist { plans, hoisted }))
}

/// A test a round makes before its work: a region ending in a branch, one
/// arm of which leaves the loop and the other holds the rest of the round.
struct Test {
    region: RegionId,
    condition: ValueId,
    /// What the branch answers.
    results: Vec<ValueId>,
    leaving: RegionId,
    staying: RegionId,
    /// Whether the arm that leaves is the one taken where the condition
    /// holds.
    leaves_first: bool,
}

struct Plan {
    tests: Vec<Test>,
    hoisted: Vec<(Op, Vec<ValueId>)>,
}

impl Plan {
    fn find(source: &Program, constants: &HashSet<ValueId>, body: RegionId) -> Option<Self> {
        let rounds = continues(source, body);
        if rounds.is_empty() || source.every(body).any(holds_claims) {
            return None;
        }
        let params = source.values(source.region(body).params);
        let mut changing: HashSet<ValueId> = params
            .iter()
            .enumerate()
            .filter(|&(at, param)| rounds.iter().any(|round| round[at] != *param))
            .map(|(_, &param)| param)
            .collect();
        changing.extend(
            source
                .walk_within(body)
                .flat_map(|(_, results)| results.iter().copied()),
        );
        let (tests, work) = tests(source, body);
        // What costs little goes only where something worth hoisting reads
        // it: held across the loop for its own sake, it takes a register
        // the loop wants.
        let mut needed = HashSet::default();
        let mut hoisted = Vec::new();
        for (op, results) in alike(source, work, &changing).into_iter().rev() {
            if worth(constants, &op) >= READ || needed.contains(&results[0]) {
                needed.extend(source.operands(&op));
                hoisted.push((op, results));
            }
        }
        hoisted.reverse();
        let worth: usize = hoisted.iter().map(|(op, _)| worth(constants, op)).sum();
        (worth >= WORTH).then_some(Self { tests, hoisted })
    }
}

/// The instructions of `work` that every round reaches and that read
/// nothing in `changing`, which holds what a round of their loop makes.
fn alike(source: &Program, work: RegionId, changing: &HashSet<ValueId>) -> Vec<(Op, Vec<ValueId>)> {
    let mut made_alike = HashSet::default();
    let mut alike = Vec::new();
    for (op, results) in source.walk(work) {
        if !goes_on(source, op) {
            break;
        }
        let is_alike = |value| !changing.contains(&value) || made_alike.contains(&value);
        if writes_nothing(source, op, results) && source.operands(op).all(is_alike) {
            made_alike.insert(results[0]);
            alike.push((*op, results.to_vec()));
        }
    }
    alike
}

const fn holds_claims(op: &Op) -> bool {
    matches!(op, Op::Claim { .. } | Op::Release { .. } | Op::Keep { .. })
}

/// What hoisting `op` saves a round. A product or a quotient by a constant
/// is a shift and a sum or two.
fn worth(constants: &HashSet<ValueId>, op: &Op) -> usize {
    use barb::float::Operation;
    match *op {
        Op::Binary {
            op: Binary::Div | Binary::Mod | Binary::Mul | Binary::MulHigh,
            left,
            right,
        } if constants.contains(&left) || constants.contains(&right) => 1,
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
fn tests(source: &Program, body: RegionId) -> (Vec<Test>, RegionId) {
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
        Some(Exit::Break) => true,
        Some(Exit::Yield) => !outermost,
        _ => false,
    };
    let leaves = |arm| leaves_at_once(source, arm, handed_on);
    let goes_round = |arm| !continues(source, arm).is_empty();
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

/// Whether `arm` writes nothing and then breaks, or answers a branch
/// whose answer is `handed_on` out of the loop.
fn leaves_at_once(source: &Program, arm: RegionId, handed_on: bool) -> bool {
    let leaves = match source.region(arm).terminator.map(|end| end.exit) {
        Some(Exit::Break) => true,
        Some(Exit::Yield) => handed_on,
        _ => false,
    };
    leaves
        && source
            .walk(arm)
            .all(|(op, results)| writes_nothing(source, op, results))
}

/// Whether `op` is a number of one word worked out from others, writing
/// nothing and reading only what the program says is there.
fn writes_nothing(source: &Program, op: &Op, results: &[ValueId]) -> bool {
    let is_number = |value: ValueId| matches!(source.class(value), Class::Word | Class::Bounded(_));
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
        | Op::Float { .. } => source.operands(op).all(is_number),
        Op::BufferField { start, .. } => is_number(start),
        _ => false,
    }
}

/// Whether the instruction after `op` is reached wherever `op` is.
fn goes_on(source: &Program, op: &Op) -> bool {
    match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => [then_region, else_region].into_iter().all(|arm| {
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
                rebuild.plain(b, *op, results);
            }
            rebuild.copy(b, op, results, self);
            return results.iter().map(|&old| rebuild.value(old)).collect();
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
            |b| {
                let left = left(rebuild, b, plan, level, results);
                b.yield_(&left);
            },
            |b| {
                let answered = this
                    .borrow_mut()
                    .under(rebuild, b, plan, level + 1, (op, results));
                b.yield_(&answered);
            },
        )
    }
}

/// What the loop answers where the test at `level` of `plan` leaves it
/// before its first round: what the arm that leaves hands on, through each
/// region around it.
fn left(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    plan: &Plan,
    level: usize,
    results: &[ValueId],
) -> Vec<ValueId> {
    let source = rebuild.source();
    let test = &plan.tests[level];
    for (op, results) in source.walk(test.leaving) {
        rebuild.plain(b, *op, results);
    }
    let mut end = source.region(test.leaving).terminator;
    for test in plan.tests[..=level].iter().rev() {
        let handed = end.expect("an arm that leaves hands something on");
        if handed.exit == Exit::Break {
            break;
        }
        let values = fitted(rebuild, b, rebuild.args(handed.values), &test.results);
        rebuild.stand(&test.results, &values);
        end = source.region(test.region).terminator;
    }
    let broken = end.expect("a round that breaks with what its tests hand on");
    fitted(rebuild, b, rebuild.args(broken.values), results)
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
        if results
            .first()
            .is_some_and(|result| self.hoisted.contains(result))
        {
            return true;
        }
        let Op::Loop { initial, body } = op else {
            return false;
        };
        let Some(plan) = self.plans.remove(&body) else {
            return false;
        };
        let source = rebuild.source();
        let params = source.values(source.region(body).params);
        rebuild.stand(params, &started(rebuild, b, initial, body));
        let answered = self.under(rebuild, b, &plan, 0, (op, results));
        rebuild.stand(results, &answered);
        true
    }
}
