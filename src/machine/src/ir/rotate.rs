//! Moves the test of a loop from its start to its end.
//!
//! Lowering writes a loop that first tests whether it is done:
//!
//! ```text
//! loop(p):                          h = header(p)
//!   h = header(p)                   if done(h) then answer(p, h)
//!   if done(h) then answer(p, h)    else loop(p):
//!   else step(p); continue(n)              step(p)
//!                                           h' = header(n)
//!                                           if done(h') then break answer(n, h')
//!                                           else continue(n)
//! ```
//!
//! With the test at the end, each round takes one jump: the conditional jump
//! back to the start. With the test at the start, each round jumps back and
//! also tests and skips the answer. The tests are the same and run in the same
//! order, and the header runs as often as before.
//!
//! The header and the answer are written twice. A loop is therefore only
//! changed if neither contains a branch or a loop and both are short. The step
//! may read constants of the header, which are written again at its start. If
//! it reads anything else from the header, the loop is left alone.
//!
//! If the test is known to continue in the first round, the copy before the
//! loop isn't needed, and nothing is written twice.
//!
//! A step may also leave the loop from a branch of its own, as a search does
//! when it finds its element. Such a loop is only changed if the first test is
//! known. Its header is longer, because the step reads from it too. When such
//! headers were written twice, every program grew a little and only searches of
//! a known length ran faster.

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Exit, Op, Program, RegionId, Terminator, ValueId};

/// The most instructions that an answer may have to be written twice.
const MAX_EXIT_OPS: usize = 4;
/// The most instructions that a header may have to be written twice.
const HEADER: usize = 8;

/// Moves the test to the end of each loop in `source` that has the right form.
#[must_use]
pub fn rotate(source: &Program) -> Program {
    let mut pass = Rotate {
        known: known(source),
        ..Rotate::default()
    };
    rewrite::rebuild(source, &mut pass)
}

#[derive(Clone, Copy)]
struct ValueBounds {
    low: u64,
    high: u64,
}

impl ValueBounds {
    const fn compare(self, relation: super::Relation, right: Self) -> Option<bool> {
        match relation {
            super::Relation::Less if self.high < right.low => Some(true),
            super::Relation::Less if self.low >= right.high => Some(false),
            super::Relation::Equal if self.high < right.low || right.high < self.low => Some(false),
            super::Relation::Equal
                if self.low == self.high && right.low == right.high && self.low == right.low =>
            {
                Some(true)
            }
            _ => None,
        }
    }
}

/// Returns the least and greatest number that each value can be.
///
/// They usually come from the value's class. A constant has its own value for
/// both, and a conversion keeps the bounds of its operand if its class can hold
/// them. A counter starts as a constant zero but is converted to the class it
/// counts in, and that class only says how far it can get.
fn known(source: &Program) -> Vec<Option<ValueBounds>> {
    let mut known = vec![None; source.values_count()];
    for body in source.bodies() {
        for (op, results) in source.walk_within(body) {
            let &[result] = results else {
                continue;
            };
            let own = source.class(result).facts().and_then(|facts| {
                Some(ValueBounds {
                    low: facts.low,
                    high: facts.high?,
                })
            });
            known[result.index()] = match *op {
                Op::Constant { value } => Some(ValueBounds {
                    low: value,
                    high: value,
                }),
                Op::Convert { value } => match (known[value.index()], own) {
                    (Some(inner), Some(outer))
                        if outer.low <= inner.low && inner.high <= outer.high =>
                    {
                        Some(inner)
                    }
                    _ => own,
                },
                _ => own,
            };
        }
    }
    known
}

/// A loop body split into its header, test, answer and step.
#[derive(Clone)]
struct Shape {
    body: RegionId,
    params: Vec<ValueId>,
    header: Vec<(Op, Vec<ValueId>)>,
    condition: ValueId,
    arms: LoopArms,
    /// Whether the step may leave the loop itself, by yielding.
    leaves: bool,
    /// The constants of the header that the step reads, which are written again
    /// at its start.
    ///
    /// Any other value would have to be passed from round to round, and a
    /// machine may not have enough registers for that.
    constants: Vec<(Op, Vec<ValueId>)>,
}

#[derive(Clone, Copy)]
enum ExitArm {
    Then,
    Else,
}

#[derive(Clone)]
struct LoopArms {
    exit: RegionId,
    step: RegionId,
    exit_arm: ExitArm,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum EntryTest {
    Proven,
    Required,
}

struct ActiveLoop {
    depth: usize,
    branches: usize,
    shape: Shape,
}

/// The loops being rewritten, and how many loops and branches the walk is in.
#[derive(Default)]
struct Rotate {
    rotating: Vec<ActiveLoop>,
    depth: usize,
    branches: usize,
    /// The bounds that [`known`] found for the source program.
    known: Vec<Option<ValueBounds>>,
}

impl Pass for Rotate {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if matches!(op, Op::If { .. }) {
            self.branches += 1;
            rebuild.copy(b, op, results, self);
            self.branches -= 1;
            return true;
        }
        let Op::Loop { initial, body } = op else {
            return false;
        };
        self.depth += 1;
        let found = shape(rebuild.source(), body).map(|shape| {
            let step_when = matches!(shape.arms.exit_arm, ExitArm::Else);
            let test = if self.test_initial_condition(rebuild.source(), &shape, initial)
                == Some(step_when)
            {
                EntryTest::Proven
            } else {
                EntryTest::Required
            };
            (shape, test)
        });
        match found {
            // If the step may leave, only rewrite the loop when the first test
            // is known, so that nothing is written twice.
            Some((shape, test)) if test == EntryTest::Proven || !shape.leaves => {
                let initial = rebuild.args(initial);
                let fresh = self.rotated(rebuild, b, &shape, &initial, test, results);
                for (&was, now) in results.iter().zip(fresh) {
                    rebuild.stands_for(was, now);
                }
            }
            _ => rebuild.copy(b, op, results, self),
        }
        self.depth -= 1;
        true
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let Some(ActiveLoop {
            depth,
            branches,
            shape,
        }) = self.rotating.last()
        else {
            return false;
        };
        if *depth != self.depth {
            return false;
        }
        match terminator.exit {
            Exit::Continue => {
                let shape = shape.clone();
                let next = rebuild.args(terminator.values);
                self.bottom(rebuild, b, &shape, &next);
                true
            }
            // The step yields from its outermost region, which leaves the loop.
            Exit::Yield if *branches == self.branches => {
                b.break_(&rebuild.args(terminator.values));
                true
            }
            _ => false,
        }
    }
}

impl Rotate {
    /// Returns the result of the first test if the bounds of the compared
    /// values decide it. A parameter has the bounds of its value in `initial`.
    ///
    /// For example, a count that starts at zero is below a length that is never
    /// zero. The loop then runs at least once.
    fn test_initial_condition(
        &self,
        source: &Program,
        shape: &Shape,
        initial: super::Range,
    ) -> Option<bool> {
        let initial = source.values(initial);
        let (op, _) = shape
            .header
            .iter()
            .find(|(_, results)| results.contains(&shape.condition))?;
        let Op::Compare {
            relation,
            left,
            right,
        } = *op
        else {
            return None;
        };
        let bounds = |value: ValueId| -> Option<ValueBounds> {
            let value = match shape.params.iter().position(|&param| param == value) {
                Some(at) => *initial.get(at)?,
                None => value,
            };
            match shape
                .header
                .iter()
                .find(|(_, results)| results.contains(&value))
            {
                Some((Op::Constant { value }, _)) => Some(ValueBounds {
                    low: *value,
                    high: *value,
                }),
                Some(_) => None,
                None => self.known[value.index()].or_else(|| {
                    let facts = source.class(value).facts()?;
                    Some(ValueBounds {
                        low: facts.low,
                        high: facts.high?,
                    })
                }),
            }
        };
        bounds(left)?.compare(relation, bounds(right)?)
    }

    /// Writes the end of a round, which continues with `next`: the header and
    /// the test, then the answer or the next round.
    fn bottom(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, shape: &Shape, next: &[ValueId]) {
        // The header and the answer read the next round's values here. The rest
        // of the step still reads this round's, so those are restored
        // afterwards.
        let saved: Vec<_> = shape
            .params
            .iter()
            .chain(shape.header.iter().flat_map(|(_, results)| results))
            .map(|&old| (old, rebuild.standing(old)))
            .collect();
        for (&param, &now) in shape.params.iter().zip(next) {
            rebuild.stands_for(param, now);
        }
        for (op, results) in &shape.header {
            rebuild.copy(b, *op, results, self);
        }
        let condition = rebuild.value(shape.condition);
        let source = rebuild.source();
        let exit = source.region(shape.arms.exit);
        let done = |b: &mut Builder| {
            for (op, results) in source.walk(shape.arms.exit) {
                rebuild.copy(b, *op, results, &mut Self::default());
            }
            let values = exit
                .terminator
                .map_or_else(Vec::new, |exit| rebuild.args(exit.values));
            b.break_(&values);
        };
        let round = |b: &mut Builder| b.continue_(next);
        if matches!(shape.arms.exit_arm, ExitArm::Then) {
            b.if_(condition, &[], done, round);
        } else {
            b.if_(condition, &[], round, done);
        }
        for (old, standing) in saved {
            rebuild.restand(old, standing);
        }
    }

    /// Writes the rewritten loop, started with `initial`, and returns its
    /// results. The header and the test come first unless the first test is
    /// known.
    fn rotated(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        shape: &Shape,
        initial: &[ValueId],
        test: EntryTest,
        results: &[ValueId],
    ) -> Vec<ValueId> {
        let initial = at_classes(rebuild.source(), b, initial, &shape.params);
        if test == EntryTest::Proven {
            let classes = rebuild.classes(results);
            return self.going_round(rebuild, b, shape, &initial, &classes);
        }
        for (&param, &now) in shape.params.iter().zip(&initial) {
            rebuild.stands_for(param, now);
        }
        for (op, results) in &shape.header {
            rebuild.copy(b, *op, results, self);
        }
        let condition = rebuild.value(shape.condition);
        let classes = rebuild.classes(results);
        // The values computed before the loop. An arm written after the loop
        // reads them, so they are restored.
        let guard: Vec<_> = shape
            .params
            .iter()
            .chain(shape.header.iter().flat_map(|(_, results)| results))
            .map(|&old| (old, rebuild.standing(old)))
            .collect();
        let pass = std::cell::RefCell::new(self);
        let exit = |b: &mut Builder| {
            let mut pass = pass.borrow_mut();
            rebuild.region(b, shape.arms.exit, &[], &mut **pass);
        };
        let round = |b: &mut Builder| {
            let mut pass = pass.borrow_mut();
            let returned = pass.going_round(rebuild, b, shape, &initial, &classes);
            for &(old, standing) in &guard {
                rebuild.restand(old, standing);
            }
            b.yield_(&returned);
        };
        if matches!(shape.arms.exit_arm, ExitArm::Then) {
            b.if_(condition, &classes, exit, round)
        } else {
            b.if_(condition, &classes, round, exit)
        }
    }

    /// Writes the loop itself: the constants that the step reads, then the
    /// step. [`Self::bottom`] writes the end of each round.
    fn going_round(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        shape: &Shape,
        initial: &[ValueId],
        classes: &[super::Class],
    ) -> Vec<ValueId> {
        let held = rebuild.held(shape.body);
        b.loop_at(&held, initial, classes, |b, params| {
            b.ends(rebuild.source().region(shape.body).termination);
            for (&param, &value) in shape.params.iter().zip(params) {
                rebuild.stands_for(param, value);
            }
            for (op, results) in &shape.constants {
                rebuild.copy(b, *op, results, self);
            }
            self.rotating.push(ActiveLoop {
                depth: self.depth,
                branches: self.branches,
                shape: shape.clone(),
            });
            rebuild.region(b, shape.arms.step, &[], self);
            self.rotating.pop();
        })
    }
}

/// Converts each value to the class of the parameter it starts. The loop keeps
/// its parameters' classes even if the new starting values have narrower ones.
fn at_classes(
    source: &Program,
    b: &mut Builder,
    values: &[ValueId],
    params: &[ValueId],
) -> Vec<ValueId> {
    values
        .iter()
        .zip(params)
        .map(|(&value, &param)| {
            let class = source.class(param);
            if b.class(value) == class {
                value
            } else {
                b.convert(class, value)
            }
        })
        .collect()
}

/// Splits `body` into its parts, or returns `None` if it doesn't have the right
/// form.
///
/// The body must have a header without regions, then a test with one arm that
/// answers in a few instructions and one that continues. The loop must break
/// with the results of the test.
fn shape(source: &Program, body: RegionId) -> Option<Shape> {
    let region = source.region(body);
    let mut ops = source.walk(body);
    let (last, returned) = ops.next_back()?;
    let Op::If {
        condition,
        then_region,
        else_region,
    } = *last
    else {
        return None;
    };
    let leaves = region.terminator?;
    let (_, header) = source.ops(body).split_last()?;
    if leaves.exit != Exit::Break
        || source.values(leaves.values) != returned
        || header.len() > HEADER
        || header.iter().any(|op| contains_region(*op))
    {
        return None;
    }
    let arms = arms(source, then_region, else_region)?;
    let header: Vec<_> = ops.map(|(op, results)| (*op, results.to_vec())).collect();
    let constants = constants(source, &header, arms.step)?;
    let header = without_step_constants(source, &header, condition, arms.exit);
    let leaves = source.yielded(arms.step).is_some();
    // If the step neither continues nor yields, it ends the program. The
    // rewritten loop would then have no exit.
    if !leaves && source.exits(arms.step, Exit::Continue).is_empty() {
        return None;
    }
    Some(Shape {
        body,
        params: source.values(region.params).to_vec(),
        header,
        condition,
        arms,
        leaves,
        constants,
    })
}

/// Finds the arm that answers and the arm that continues. The first yields
/// after a few instructions and contains no region. The second only yields if a
/// branch inside it may continue instead.
fn arms(source: &Program, then_region: RegionId, else_region: RegionId) -> Option<LoopArms> {
    let results = |arm: RegionId| {
        source.yielded(arm).is_some()
            && source.ops(arm).len() <= MAX_EXIT_OPS
            && source.walk(arm).all(|(op, _)| !contains_region(*op))
    };
    let goes_round = |arm: RegionId| {
        source.yielded(arm).is_none() || source.walk(arm).any(|(op, _)| contains_region(*op))
    };
    if results(then_region) && goes_round(else_region) {
        Some(LoopArms {
            exit: then_region,
            step: else_region,
            exit_arm: ExitArm::Then,
        })
    } else if results(else_region) && goes_round(then_region) {
        Some(LoopArms {
            exit: else_region,
            step: then_region,
            exit_arm: ExitArm::Else,
        })
    } else {
        None
    }
}

/// Returns the constants of the header that `step` reads, or `None` if it reads
/// anything else from the header.
fn constants(
    source: &Program,
    header: &[(Op, Vec<ValueId>)],
    step: RegionId,
) -> Option<Vec<(Op, Vec<ValueId>)>> {
    let mut constants: Vec<(Op, Vec<ValueId>)> = Vec::new();
    for read in source
        .walk_within(step)
        .flat_map(|(op, _)| source.operands(op).collect::<Vec<_>>())
        .chain(within_exits(source, step))
    {
        let Some((op, results)) = header.iter().find(|(_, results)| results.contains(&read)) else {
            continue;
        };
        if !matches!(op, Op::Constant { .. }) {
            return None;
        }
        if !constants.iter().any(|(_, known)| known == results) {
            constants.push((*op, results.clone()));
        }
    }
    Some(constants)
}

/// Removes the constants that only the step reads. The step has its own copies,
/// so nothing would read these.
fn without_step_constants(
    source: &Program,
    header: &[(Op, Vec<ValueId>)],
    condition: ValueId,
    exit: RegionId,
) -> Vec<(Op, Vec<ValueId>)> {
    let read: Vec<ValueId> = header
        .iter()
        .flat_map(|(op, _)| source.operands(op).collect::<Vec<_>>())
        .chain(source.walk(exit).flat_map(|(op, _)| source.operands(op)))
        .chain(source.outgoing(exit).iter().copied())
        .chain([condition])
        .collect();
    header
        .iter()
        .filter(|(op, results)| {
            !matches!(op, Op::Constant { .. }) || results.iter().any(|value| read.contains(value))
        })
        .cloned()
        .collect()
}

/// Returns the values passed on by the terminators of `region` and of all
/// regions inside it.
fn within_exits(source: &Program, region: RegionId) -> Vec<ValueId> {
    let mut regions = vec![region];
    let mut leaving = Vec::new();
    while let Some(region) = regions.pop() {
        leaving.extend_from_slice(source.outgoing(region));
        for (op, _) in source.walk(region) {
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
    leaving
}

const fn contains_region(op: Op) -> bool {
    matches!(op, Op::If { .. } | Op::Loop { .. })
}
