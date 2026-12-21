//! Branches written as choices: an `If` whose arms differ only in values
//! becomes a [`Op::Select`] of them, for a target that chooses without a
//! branch. Enter through [`choose`].
//!
//! Choosing runs both arms, so it moves work onto a path that would not have
//! run it, which `docs/language/totality.md` allows only for work that cannot fail to
//! finish. So an arm is chosen only where it computes nothing but a few
//! cheap operations that are total: no load, call, store, division or loop.
//! A number the arm computes may have been narrowed by the test it would now
//! run without, so each is computed at the class its operands imply, and
//! the select holds the one it chooses at the narrower class.

use barb::Bounds;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{
    Binary, Builder, Class, Direction, Exit, Op, Program, RegionId, Relation, ValueId, WordWidth,
};

/// The most operations an arm may compute, besides constants, and still be
/// run on a path that would not have run it.
const CHEAP: usize = 2;

/// `program` with each `If` whose arms compute only cheap total operations
/// and leave alike written as a choice of the values they leave with.
#[must_use]
pub fn choose(program: &Program) -> Program {
    choose_if_needed(program).unwrap_or_else(|| program.clone())
}

pub(crate) fn choose_if_needed(program: &Program) -> Option<Program> {
    plan(program, program.bodies()).map(|mut pass| rewrite::rebuild(program, &mut pass))
}

pub(super) fn plan(
    program: &Program,
    roots: impl Iterator<Item = RegionId>,
) -> Option<impl Pass + '_> {
    let defined = program.definitions();
    let chosen = chosen(program, &defined, roots);
    if chosen.is_empty() {
        return None;
    }
    let reads = program.use_counts();
    let moved = chosen
        .iter()
        .filter_map(|&condition| {
            let op @ Op::Compare { .. } = defined.op(condition)? else {
                return None;
            };
            (reads[condition.index()] == 1).then_some((condition, op))
        })
        .collect();
    Some(Choices {
        defined,
        moved,
        chosen,
    })
}

/// The conditions of the `If`s to choose: in a loop, testing what was
/// loaded, and yielding nothing a later branch tests.
fn chosen(
    program: &Program,
    defined: &Definitions<'_>,
    roots: impl Iterator<Item = RegionId>,
) -> HashSet<ValueId> {
    let tested = tested(program, defined);
    looped(program, roots)
        .iter()
        .flat_map(|&region| program.walk(region))
        .filter_map(|(op, results)| match *op {
            Op::If {
                condition,
                then_region,
                else_region,
            } if distance(program, defined, condition, [then_region, else_region])
                || !results.iter().any(|result| tested.contains(result))
                    && (is_unpredictable(defined, condition, 0)
                        || follows_choice(
                            program,
                            defined,
                            condition,
                            [then_region, else_region],
                        )) =>
            {
                Leaving::of(program, [then_region, else_region], results).map(|_| condition)
            }
            _ => None,
        })
        .collect()
}

/// The regions that run once each time round a loop: a branch outside one
/// runs too seldom for a misprediction to cost what both arms do.
fn looped(program: &Program, roots: impl Iterator<Item = RegionId>) -> Vec<RegionId> {
    let mut looped = Vec::new();
    let mut pending: Vec<(RegionId, bool)> = roots.map(|body| (body, false)).collect();
    while let Some((region, in_loop)) = pending.pop() {
        if in_loop {
            looped.push(region);
        }
        for (op, _) in program.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => pending.extend([(then_region, in_loop), (else_region, in_loop)]),
                Op::Loop { body, .. } => pending.push((body, true)),
                _ => {}
            }
        }
    }
    looped
}

/// Values an `If` tests, directly or compared with another. A branch whose
/// arms yield what a later branch tests is one the selector threads into
/// that branch, which a choice would undo.
fn tested(program: &Program, defined: &Definitions<'_>) -> HashSet<ValueId> {
    let mut tested = HashSet::default();
    for op in &program.ops {
        let Op::If {
            condition,
            then_region,
            else_region,
        } = *op
        else {
            continue;
        };
        tested.insert(condition);
        if let Some(Op::Compare {
            left,
            right,
            relation,
        }) = defined.op(condition)
        {
            // A minimum or maximum uses both operands as data. Its arms
            // have no control flow to thread a previous branch into.
            if relation == Relation::Less
                && picks_operands(program, [then_region, else_region], left, right)
            {
                continue;
            }
            tested.extend([left, right]);
        }
    }
    include_yields(program, tested)
}

// What an arm yields is tested where the result it becomes is.
fn include_yields(program: &Program, mut tested: HashSet<ValueId>) -> HashSet<ValueId> {
    loop {
        let before = tested.len();
        for (op, results) in program.ops.iter().zip(&program.results) {
            let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            else {
                continue;
            };
            for (at, result) in program.values(*results).iter().enumerate() {
                if !tested.contains(result) {
                    continue;
                }
                for arm in [then_region, else_region] {
                    if let Some(values) = program.yielded(arm) {
                        tested.insert(values[at]);
                    }
                }
            }
        }
        if tested.len() == before {
            return tested;
        }
    }
}

/// A loaded absolute difference often feeds another comparison. Neither
/// arm yields a known outcome for that test, so there is no branch to
/// thread. Both subtractions can run in a word: only the discarded one
/// can underflow.
fn distance(
    program: &Program,
    defined: &Definitions<'_>,
    condition: ValueId,
    arms: [RegionId; 2],
) -> bool {
    let Some(Op::Compare {
        relation: Relation::Less,
        left,
        right,
    }) = defined.op(condition)
    else {
        return false;
    };
    let [then, otherwise] = arms;
    difference(program, then) == Some([right, left])
        && difference(program, otherwise) == Some([left, right])
        && (is_unpredictable(defined, condition, 0)
            || [left, right]
                .into_iter()
                .any(|v| loaded_choice(program, defined, v, 0)))
}

/// A subtraction used only as the arm's answer. Widening it cannot
/// change an intermediate value used by another operation.
fn difference(program: &Program, arm: RegionId) -> Option<[ValueId; 2]> {
    let [
        Op::Binary {
            op: Binary::Sub,
            left,
            right,
        },
    ] = *program.ops(arm)
    else {
        return None;
    };
    let &[answer] = program.yielded(arm)? else {
        return None;
    };
    let (_, results) = program.walk(arm).next()?;
    (results == [answer]
        && [left, right, answer]
            .into_iter()
            .all(|v| program.class(v).fits(Class::Word, program.word())))
    .then_some([left, right])
}

/// A bound applied to a data-dependent choice can be just as
/// unpredictable as the choice itself.
fn follows_choice(
    program: &Program,
    defined: &Definitions<'_>,
    condition: ValueId,
    arms: [RegionId; 2],
) -> bool {
    let Some(Op::Compare {
        left,
        right,
        relation: Relation::Less,
    }) = defined.op(condition)
    else {
        return false;
    };
    picks_operands(program, arms, left, right)
        && [left, right]
            .into_iter()
            .any(|value| loaded_choice(program, defined, value, 0))
}

// A predictable bounds check may still yield unpredictable data.
// Follow the selected field through one more choice for chained min/max.
fn loaded_choice(program: &Program, defined: &Definitions<'_>, value: ValueId, depth: u8) -> bool {
    let Some((op, at)) = defined.result(value) else {
        return false;
    };
    let Op::If {
        condition,
        then_region,
        else_region,
    } = op
    else {
        return false;
    };
    is_unpredictable(defined, condition, 0)
        || [then_region, else_region].into_iter().any(|arm| {
            program.yielded(arm).is_some_and(|values| {
                let input = values[at];
                is_unpredictable(defined, input, 0)
                    || (depth == 0 && loaded_choice(program, defined, input, depth + 1))
            })
        })
}

fn picks_operands(program: &Program, arms: [RegionId; 2], left: ValueId, right: ValueId) -> bool {
    let yields = arms.map(|arm| {
        let &[value] = program.yielded(arm)? else {
            return None;
        };
        program.ops(arm).is_empty().then_some(value)
    });
    yields == [Some(left), Some(right)] || yields == [Some(right), Some(left)]
}

/// Whether `value` is computed from what a load just read, which a
/// processor cannot predict as it can a count or an index: choosing pays
/// only where a branch would often be mispredicted, as on the flags a sieve
/// counts.
fn is_unpredictable(defined: &Definitions<'_>, value: ValueId, depth: u32) -> bool {
    if depth > 3 {
        return false;
    }
    let read = |value| is_unpredictable(defined, value, depth + 1);
    match defined.op(value) {
        Some(Op::Load { .. }) => true,
        Some(Op::Compare { left, right, .. } | Op::Binary { left, right, .. }) => {
            read(left) || read(right)
        }
        Some(Op::Convert { value } | Op::Shift { value, .. }) => read(value),
        _ => false,
    }
}

/// Which values are comparisons, and the comparisons that only an `If` to
/// be chosen tests: each is written just before its select instead, so the
/// select reads the flags it sets.
struct Choices<'a> {
    defined: Definitions<'a>,
    moved: HashMap<ValueId, Op>,
    /// The conditions of the `If`s to choose.
    chosen: HashSet<ValueId>,
}

impl Pass for Choices<'_> {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::Compare { .. } = op
            && self.moved.contains_key(&results[0])
        {
            return true;
        }
        let Op::If {
            condition,
            then_region,
            else_region,
        } = op
        else {
            return false;
        };
        let source = rebuild.source();
        if !self.chosen.contains(&condition) {
            return false;
        }
        let Some(leaving) = Leaving::of(source, [then_region, else_region], results) else {
            return false;
        };
        for arm in [then_region, else_region] {
            for (&op, results) in source.walk(arm) {
                speculate(rebuild, b, (op, results), &leaving.widened, self);
            }
        }
        if let Some(&compare) = self.moved.get(&condition) {
            rebuild.copy(b, compare, &[condition], self);
        }
        let chosen = self.choices(rebuild, b, condition, &leaving);
        match leaving.exit {
            None => {
                for (&result, value) in results.iter().zip(chosen) {
                    rebuild.stands_for(result, value);
                }
            }
            Some(exit) => b.leave(exit, &chosen),
        }
        true
    }
}

impl Choices<'_> {
    /// A choice of each pair of values the arms leave with.
    fn choices(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        leaving: &Leaving,
    ) -> Vec<ValueId> {
        let (bit, swapped) = self.bit(rebuild, b, condition);
        let [then, otherwise] = &leaving.values;
        (then.iter().zip(otherwise))
            .zip(&leaving.classes)
            .map(|((&then, &otherwise), &class)| {
                let [then, otherwise] = [then, otherwise].map(|old| rebuild.value(old));
                let values = if swapped {
                    [otherwise, then]
                } else {
                    [then, otherwise]
                };
                choice(b, class, bit, values)
            })
            .collect()
    }

    /// The condition as a bit, and whether it is one where it was zero.
    fn bit(&self, rebuild: &Rebuild<'_>, b: &mut Builder, condition: ValueId) -> (ValueId, bool) {
        let bit = Class::fixed(1);
        let value = rebuild.value(condition);
        if b.class(value).fits(bit, rebuild.source().word()) {
            (value, false)
        } else if matches!(self.defined.op(condition), Some(Op::Compare { .. })) {
            (b.convert(bit, value), false)
        } else {
            let zero = b.constant(b.class(value), 0);
            let is_zero = b.compare(Relation::Equal, value, zero);
            (b.convert(bit, is_zero), true)
        }
    }
}

/// `then` where `bit` is one and `otherwise` where it is zero, at `class`.
/// A choice of one and zero is the bit itself, or the bit flipped.
fn choice(b: &mut Builder, class: Class, bit: ValueId, values: [ValueId; 2]) -> ValueId {
    let [then, otherwise] = values;
    if then == otherwise {
        return then;
    }
    match values.map(|value| b.known_number(value)) {
        [Some(1), Some(0)] => b.convert(class, bit),
        [Some(0), Some(1)] => {
            let one = b.constant(Class::fixed(1), 1);
            let flipped = b.binary(Binary::Xor, bit, one);
            b.convert(class, flipped)
        }
        _ => b.select_at(class, bit, then, otherwise),
    }
}

/// Copies one operation of an arm, at the class `widened` gives it.
fn speculate(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    (op, results): (Op, &[ValueId]),
    widened: &HashMap<ValueId, Class>,
    pass: &mut Choices<'_>,
) {
    if let Op::Binary { op, left, right } = op
        && let Some(&class) = widened.get(&results[0])
    {
        let value = b.binary_at(class, op, rebuild.value(left), rebuild.value(right));
        rebuild.stands_for(results[0], value);
        return;
    }
    rebuild.copy(b, op, results, pass);
}

/// How both arms of an `If` leave: their values and the classes a choice
/// of them is held at, and the exit they take, or none where they yield
/// the `If`'s results.
struct Leaving {
    values: [Vec<ValueId>; 2],
    classes: Vec<Class>,
    exit: Option<Exit>,
    /// The arms' numbers computed at a class wider than their own.
    widened: HashMap<ValueId, Class>,
}

impl Leaving {
    fn of(source: &Program, arms: [RegionId; 2], results: &[ValueId]) -> Option<Self> {
        let [then, otherwise] = arms.map(|arm| source.region(arm));
        if !source.values(then.params).is_empty() || !source.values(otherwise.params).is_empty() {
            return None;
        }
        let widened = speculated(source, arms)?;
        let (then, otherwise) = (then.terminator?, otherwise.terminator?);
        if then.exit != otherwise.exit {
            return None;
        }
        let values = [then, otherwise].map(|exit| source.values(exit.values).to_vec());
        let exit = match then.exit {
            Exit::Yield if !results.is_empty() => None,
            Exit::Continue | Exit::Break | Exit::Return if results.is_empty() => Some(then.exit),
            _ => return None,
        };
        let word = source.word();
        let classes = (values[0].iter().zip(&values[1]))
            .enumerate()
            .map(|(at, (&left, &right))| {
                let class = match results.get(at) {
                    Some(&result) => source.class(result),
                    None => wider(source, left, right)?,
                };
                let held = |value| source.class(value).fits(class, word);
                (is_register(class, word) && held(left) && held(right)).then_some(class)
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            values,
            classes,
            exit,
            widened,
        })
    }
}

/// The class of `left` and `right` that holds every number the other can
/// be, if one does.
fn wider(source: &Program, left: ValueId, right: ValueId) -> Option<Class> {
    let word = source.word();
    let (left, right) = (source.class(left), source.class(right));
    let holds_all =
        |class, other| range(other, word).is_some_and(|other| holds(class, other, word));
    if left == right || holds_all(left, right) {
        Some(left)
    } else if holds_all(right, left) {
        Some(right)
    } else {
        None
    }
}

/// Whether a value of `class` is held in one register.
fn is_register(class: Class, word: WordWidth) -> bool {
    matches!(class, Class::Address | Class::Frame(_)) || class.fits(Class::Word, word)
}

/// The class each number the arms compute is computed at where that is
/// wider than its own, or `None` where an arm computes more than a few
/// operations, or one that may not run on a path that would not have run it.
fn speculated(source: &Program, arms: [RegionId; 2]) -> Option<HashMap<ValueId, Class>> {
    let mut widened = HashMap::default();
    for arm in arms {
        let mut counted = 0;
        for (op, results) in source.walk(arm) {
            let &[result] = results else {
                return None;
            };
            let class = if matches!(
                op,
                Op::Binary {
                    op: Binary::Sub,
                    ..
                }
            ) && difference(source, arm).is_some()
            {
                Class::Word
            } else {
                computed_at(source, &widened, *op, result)?
            };
            if class != source.class(result) {
                widened.insert(result, class);
            }
            if !matches!(op, Op::Constant { .. }) {
                counted += 1;
            }
        }
        if counted > CHEAP {
            return None;
        }
    }
    Some(widened)
}

/// The class `op` is computed at so that it finishes and holds what it
/// computes from any operands of the classes they are computed at, if it
/// may run on any path.
fn computed_at(
    source: &Program,
    widened: &HashMap<ValueId, Class>,
    op: Op,
    result: ValueId,
) -> Option<Class> {
    let (word, class) = (source.word(), source.class(result));
    let range_of = |value| computed_range(source, widened, value);
    if !is_register(class, word) {
        return None;
    }
    match op {
        Op::Constant { .. }
        | Op::Compare {
            relation: Relation::Equal | Relation::Less,
            ..
        } => Some(class),
        Op::Convert { value } => holds(class, range_of(value)?, word).then_some(class),
        Op::Shift {
            direction: Direction::Down,
            value,
            by,
        } => {
            let (_, high) = range_of(value)?;
            holds(class, (0, high >> by.min(63)), word).then_some(class)
        }
        Op::Binary {
            op: Binary::Mul | Binary::Add | Binary::Sub | Binary::And | Binary::Or | Binary::Xor,
            ..
        } if class == Class::Word || class == Class::fixed(64) => Some(class),
        Op::Binary { op, left, right } => {
            let implied = implied(op, range_of(left)?, range_of(right)?)?;
            // Computed at a word where its own class does not hold it, so
            // that it stays in one register.
            if holds(class, implied, word) {
                Some(class)
            } else {
                holds(Class::Word, implied, word).then_some(Class::Word)
            }
        }
        _ => None,
    }
}

/// The least and greatest `value` can be, at the class it is computed at.
fn computed_range(
    source: &Program,
    widened: &HashMap<ValueId, Class>,
    value: ValueId,
) -> Option<(u64, u64)> {
    let class = widened.get(&value).copied();
    range(class.unwrap_or_else(|| source.class(value)), source.word())
}

/// The least and greatest `op` computes from operands in `left` and
/// `right`, where it is one an arm may compute.
fn implied(op: Binary, left: (u64, u64), right: (u64, u64)) -> Option<(u64, u64)> {
    let ((left_low, left_high), (right_low, right_high)) = (left, right);
    match op {
        Binary::Add => Some((
            left_low.checked_add(right_low)?,
            left_high.checked_add(right_high)?,
        )),
        Binary::And => Some((0, left_high.min(right_high))),
        Binary::Or | Binary::Xor => {
            let high = left_high.max(right_high);
            Some((0, u64::MAX >> high.leading_zeros()))
        }
        _ => None,
    }
}

/// The least and greatest a number of `class` can be, where a word is
/// `word`.
const fn range(class: Class, word: WordWidth) -> Option<(u64, u64)> {
    match class {
        Class::Word => Some((0, u64::MAX >> (64 - word.bits()))),
        Class::Bounded(Bounds {
            low,
            high: Some(high),
        }) => Some((low, high)),
        _ => None,
    }
}

/// Whether `class` holds every number from the least to the greatest of
/// `range`.
fn holds(class: Class, (low, high): (u64, u64), word: WordWidth) -> bool {
    range(class, word).is_some_and(|(least, most)| least <= low && high <= most)
}
