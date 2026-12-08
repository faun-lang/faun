//! Loops tested where they go round rather than where they begin.
//!
//! A loop lowering writes asks whether it is done first, every time round:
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
//! Written the second way it asks the same questions in the same order, but
//! where it goes round: a machine then jumps back only when it does, rather
//! than jumping back to ask and over the answer to go on. The header runs as
//! often as before, once before the first time round and once at the end of
//! each; the step may read only its constants, written again where the step
//! begins, so what goes round is what went round before. The answer is written twice, so only a loop whose
//! header and answer hold no regions, and whose answer is a few
//! instructions, is written again.
//!
//! The step may leave the loop too, from a branch of its own: a search
//! that stops at what it was looking for, or at the end. It leaves by
//! answering where the question's answer does, which inside the loop
//! written again is leaving it with that.
//!
//! A loop started with what its question is certain to send round is
//! begun without asking: it is a body and a question after it, as one
//! written to run at least once is, and nothing is written twice. A loop
//! whose step may leave is written again only then. Its header is the
//! longer for what the step reads, and written twice it made every
//! program a little larger for a gain only a search of known length
//! showed.

mod lists;

use rustc_hash::FxHashMap as HashMap;

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Exit, Op, Program, RegionId, Terminator, ValueId};

/// The most instructions a result written twice may hold.
const MAX_EXIT_OPS: usize = 4;
/// The most instructions a header written twice may hold.
const HEADER: usize = 8;

/// Rewrite every loop of that shape in `source`.
#[must_use]
pub fn rotate(source: &Program) -> Program {
    rewrite::rebuild(
        source,
        &mut Rotate {
            known: known(source),
            ..Rotate::default()
        },
    )
}

/// Rotate only loops with a read-only list to build on the guarded entry.
pub(super) fn hoist_lists(source: &Program, word_bits: u16) -> Option<Program> {
    let lists = lists::plans(source, word_bits);
    if lists.is_empty() {
        return None;
    }
    Some(rewrite::rebuild(
        source,
        &mut Rotate {
            lists: Some(lists),
            ..Rotate::default()
        },
    ))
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

/// The least and the most each value can be: by its class, or, where it is
/// a number known before the program runs, or one read at a class that
/// holds all it can be, by that. A count started at zero is passed to
/// its loop at the class the count iterates at, which says only how far
/// it gets.
fn known(source: &Program) -> Vec<Option<ValueBounds>> {
    let mut known = vec![None; source.values_count()];
    for body in source.functions().iter().filter_map(super::Function::body) {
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

/// A loop's body read as a header, a question, a result and a step.
#[derive(Clone)]
struct Shape {
    params: Vec<ValueId>,
    header: Vec<(Op, Vec<ValueId>)>,
    condition: ValueId,
    arms: LoopArms,
    /// Whether the step may leave the loop itself, by answering.
    leaves: bool,
    /// The header's constants the step reads, written again where it
    /// begins: anything else of the header it reads would have to iterate
    /// with it, which a machine with few registers to carry a loop in may
    /// not have room for.
    constants: Vec<(Op, Vec<ValueId>)>,
    hoisted: Option<lists::Build>,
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

/// Each loop being written again, by how deep it is in loops and its step
/// in branches, and how deep the walk is in each.
#[derive(Default)]
struct Rotate {
    rotating: Vec<ActiveLoop>,
    depth: usize,
    branches: usize,
    /// What [`known`] found of the program being read.
    known: Vec<Option<ValueBounds>>,
    lists: Option<HashMap<RegionId, Shape>>,
}

impl Pass for Rotate {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if self.is_hoisted(results) {
            return true;
        }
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
        let found = self.plan(rebuild.source(), body, initial);
        match found {
            // A step that may leave is written again only where nothing
            // is written twice for it: where the loop is begun unasked.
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
            // The step itself answering, which is the loop leaving.
            Exit::Yield if *branches == self.branches => {
                b.break_(&rebuild.args(terminator.values));
                true
            }
            _ => false,
        }
    }
}

impl Rotate {
    fn is_hoisted(&self, results: &[ValueId]) -> bool {
        self.rotating.last().is_some_and(|active| {
            active.depth == self.depth
                && active.branches == self.branches
                && active
                    .shape
                    .hoisted
                    .as_ref()
                    .is_some_and(|build| build.contains(results))
        })
    }

    fn plan(
        &mut self,
        source: &Program,
        body: RegionId,
        initial: super::Range,
    ) -> Option<(Shape, EntryTest)> {
        if let Some(lists) = &mut self.lists {
            return lists
                .remove(&body)
                .map(|shape| (shape, EntryTest::Required));
        }
        let shape = shape(source, body, |_| true)?;
        let step_when = matches!(shape.arms.exit_arm, ExitArm::Else);
        let test = if self.test_initial_condition(source, &shape, initial) == Some(step_when) {
            EntryTest::Proven
        } else {
            EntryTest::Required
        };
        Some((shape, test))
    }

    /// What the question of `shape` comes to for a loop started with
    /// `initial`, where what is known of the numbers it compares says: the
    /// least and the most each can be, a parameter's being what starts it.
    ///
    /// A count from zero to a length that is never zero is below it
    /// the first time, whatever the length is; so the loop is a body and a
    /// question after it, as one written to run at least once is.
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

    /// Where the step iterates with `next`: the header and question
    /// again, then the result, leaving, or iterating.
    fn bottom(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, shape: &Shape, next: &[ValueId]) {
        // What the header and the result read is what iterates, here; the
        // rest of the step, written before or after, reads what came in.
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

    /// The loop `shape` describes, started with `initial`: its header and
    /// question once, then the result, or the loop iterating with its
    /// question at the end. What it answers.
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
        // Started with what the question is certain to send round, the
        // loop is begun without asking: there is nothing to guard against,
        // and nothing to answer before the first time round.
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
        // What the guard evaluated, which an arm built after the loop reads.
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

    /// The loop iterating from `initial`, answering at `classes`: the
    /// header's constants the step reads, then the step, whose iterating
    /// [`Self::bottom`] writes.
    fn going_round(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        shape: &Shape,
        initial: &[ValueId],
        classes: &[super::Class],
    ) -> Vec<ValueId> {
        self.write_hoisted(rebuild, b, shape, initial);
        b.loop_(initial, classes, |b, params| {
            for (&param, &value) in shape.params.iter().zip(params) {
                rebuild.stands_for(param, value);
            }
            if shape.hoisted.is_none() {
                for (op, results) in &shape.constants {
                    rebuild.copy(b, *op, results, self);
                }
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

    fn write_hoisted(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        shape: &Shape,
        initial: &[ValueId],
    ) {
        let Some(build) = &shape.hoisted else {
            return;
        };
        for (&param, &value) in shape.params.iter().zip(initial) {
            rebuild.stands_for(param, value);
        }
        for (op, results) in shape.constants.iter().chain(build.ops()) {
            rebuild.copy(b, *op, results, self);
        }
    }
}

/// `values`, each at the class of the parameter it starts: a loop iterates
/// at the classes it was written with, however much narrower what now
/// starts it is.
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

/// Whether `body` reads as a header of no regions, then a question whose
/// one arm answers in a few instructions and whose other iterates, the
/// loop leaving with what the result gives: and if so, its parts.
fn shape(
    source: &Program,
    body: RegionId,
    select: impl FnOnce(&LoopArms) -> bool,
) -> Option<Shape> {
    let region = source.region(body);
    let ops: Vec<(Op, Vec<ValueId>)> = source
        .walk(body)
        .map(|(op, results)| (*op, results.to_vec()))
        .collect();
    let ((last, returned), header) = ops.split_last()?;
    let Op::If {
        condition,
        then_region,
        else_region,
    } = *last
    else {
        return None;
    };
    let leaves = region.terminator?;
    if leaves.exit != Exit::Break
        || source.values(leaves.values) != returned.as_slice()
        || !is_small_header(header)
    {
        return None;
    }
    let arms = arms(source, then_region, else_region).filter(select)?;
    let constants = constants(source, header, arms.step)?;
    let header = without_step_constants(source, header, condition, arms.exit);
    let leaves = source
        .region(arms.step)
        .terminator
        .is_some_and(|exit| exit.exit == Exit::Yield);
    // A step that neither iterates nor returns ends the program, and the
    // loop written again would have nowhere to leave from.
    if !leaves && !continues(source, arms.step) {
        return None;
    }
    Some(Shape {
        params: source.values(region.params).to_vec(),
        header,
        condition,
        arms,
        leaves,
        constants,
        hoisted: None,
    })
}

fn is_small_header(header: &[(Op, Vec<ValueId>)]) -> bool {
    header.len() <= HEADER && header.iter().all(|(op, _)| !contains_region(*op))
}

/// Which of an `if`'s arms answers -- a few instructions holding no
/// region, then a yield -- and which iterates, yielding only where a
/// branch of its own may iterate instead; and whether the result is the
/// first.
fn arms(source: &Program, then_region: RegionId, else_region: RegionId) -> Option<LoopArms> {
    let results = |arm: RegionId| {
        let region = source.region(arm);
        region
            .terminator
            .is_some_and(|exit| exit.exit == Exit::Yield)
            && region.ops.len() <= MAX_EXIT_OPS
            && source.walk(arm).all(|(op, _)| !contains_region(*op))
    };
    let goes_round = |arm: RegionId| {
        source
            .region(arm)
            .terminator
            .is_none_or(|exit| exit.exit != Exit::Yield)
            || source.walk(arm).any(|(op, _)| contains_region(*op))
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

/// The header's constants `step` reads, where it reads nothing else the
/// header evaluates.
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

/// Whether `step` iterates its loop: it or a branch of it, but not a loop
/// it holds, which iterates itself.
fn continues(source: &Program, step: RegionId) -> bool {
    let mut regions = vec![step];
    while let Some(region) = regions.pop() {
        let exit = source.region(region).terminator;
        if exit.is_some_and(|exit| exit.exit == Exit::Continue) {
            return true;
        }
        for (op, _) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                regions.extend([then_region, else_region]);
            }
        }
    }
    false
}

/// `header` without the constants only the step reads: the step begins
/// with its own, so the header written before the loop and where it
/// iterates would write them for nothing to read.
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

/// What every region within `region`, and it, leaves with.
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
