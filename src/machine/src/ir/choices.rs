//! Replaces a branch with a choice of two values. If the arms of an `If` differ
//! only in the values they compute, the `If` becomes an [`Op::Select`], for
//! targets that can select without branching. Enter through [`choose`].
//!
//! A choice runs both arms, so it moves work onto a path that didn't have it.
//! `docs/language/computation.md` allows that only for work that is sure to
//! finish. An arm therefore qualifies only if it has a few cheap operations
//! that are total. It can't contain a load, call, store, division or loop.
//!
//! The test may have proved that a number in its arm fits a narrow class. That
//! proof doesn't hold when the arm runs regardless, so each number is computed
//! in a word, which wraps if the number doesn't fit. Only the chosen number has
//! to be right, and that one does fit.

use barb::Bounds;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId, WordWidth};

/// The most operations an arm may compute, besides constants and conversions,
/// to be run on both paths.
const CHEAP: usize = 4;

/// Returns `program` with each suitable `If` replaced by a choice. Both arms
/// must have only cheap total operations and leave by the same exit.
#[must_use]
pub fn choose(program: &Program) -> Program {
    choose_if_needed(program).unwrap_or_else(|| program.clone())
}

/// An arm that contains a branch may qualify once that branch is replaced, so
/// this repeats until nothing changes.
pub(crate) fn choose_if_needed(program: &Program) -> Option<Program> {
    let mut chosen = choose_innermost(program)?;
    while let Some(outer) = choose_innermost(&chosen) {
        chosen = outer;
    }
    Some(chosen)
}

fn choose_innermost(program: &Program) -> Option<Program> {
    let defined = program.definitions();
    let tested = tested(program, &defined);
    let looped = looped(program);
    let chosen = chosen(program, &defined, &looped, &tested);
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
    let mut pass = Choices {
        defined,
        moved,
        chosen,
    };
    Some(rewrite::rebuild(program, &mut pass))
}

/// Finds the conditions of the `If`s to replace. The `If` must be in a loop and
/// test something loaded, and no later branch may test its result.
///
/// A distance is replaced even if a later branch tests it, because that branch
/// learns nothing from the arm taken.
fn chosen(
    program: &Program,
    defined: &Definitions<'_>,
    looped: &[RegionId],
    tested: &HashSet<ValueId>,
) -> HashSet<ValueId> {
    looped
        .iter()
        .flat_map(|&region| program.walk(region))
        .filter_map(|(op, results)| match *op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                let arms = [then_region, else_region];
                // Few arms can be replaced, so this comes before the search
                // for a load.
                Leaving::of(program, arms, results)?;
                let is_untested = !results.iter().any(|result| tested.contains(result));
                let pays = is_untested && is_loaded(program, defined, condition)
                    || is_distance(program, defined, condition, arms);
                pays.then_some(condition)
            }
            _ => None,
        })
        .collect()
}

/// Finds the regions that run on every round of a loop. Outside a loop, a
/// branch runs too rarely for its mispredictions to cost more than running both
/// arms.
fn looped(program: &Program) -> Vec<RegionId> {
    let mut looped = Vec::new();
    let mut pending: Vec<(RegionId, bool)> = program.bodies().map(|body| (body, false)).collect();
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

/// Finds the values that an `If` tests, directly or in a comparison. If the
/// arms of a branch yield such a value, the selector can jump from each arm
/// straight into the later branch.
///
/// A choice would prevent that.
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
            // A minimum or maximum only uses the operands as data. It has no
            // control flow that an earlier branch could jump into.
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

// If a branch's result is tested, so is the value that each arm yields for it.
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

fn picks_operands(program: &Program, arms: [RegionId; 2], left: ValueId, right: ValueId) -> bool {
    let yields = arms.map(|arm| {
        let &[value] = program.yielded(arm)? else {
            return None;
        };
        program.ops(arm).is_empty().then_some(value)
    });
    yields == [Some(left), Some(right)] || yields == [Some(right), Some(left)]
}

/// Returns whether each arm is one operation on the two loaded numbers that the
/// test compares, as in `if a < b then b - a else a - b`.
///
/// Both arms wait for both loads, so a branch would only save one operation.
fn is_distance(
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
    let reads_both = |arm| {
        matches!(*program.ops(arm), [Op::Binary { left: one, right: other, .. }]
            if [one, other] == [left, right] || [one, other] == [right, left])
    };
    arms.into_iter().all(reads_both) && is_loaded(program, defined, condition)
}

const MOST_READ: usize = 64;

/// Returns whether `value` is computed from something loaded. A processor can
/// predict a count or an index, but often not a loaded value, such as the flags
/// that a sieve counts.
///
/// A choice pays only if the branch would often be mispredicted.
///
/// The bounds check around a load may be predictable when the loaded value
/// isn't, so this also looks at what each arm of a branch yields. It gives up
/// after [`MOST_READ`] values.
fn is_loaded(program: &Program, defined: &Definitions<'_>, value: ValueId) -> bool {
    let mut read = vec![value];
    let mut at = 0;
    while let Some(&value) = read.get(at).filter(|_| at < MOST_READ) {
        at += 1;
        let Some((op, result)) = defined.result(value) else {
            continue;
        };
        let from: Vec<ValueId> = match op {
            Op::Load { .. } => return true,
            Op::Float { .. }
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Convert { .. }
            | Op::Select { .. }
            | Op::Shift { .. } => program.operands(&op).collect(),
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region]
                .into_iter()
                .filter_map(|arm| Some(program.yielded(arm)?[result]))
                .collect(),
            _ => continue,
        };
        for value in from {
            if !read.contains(&value) {
                read.push(value);
            }
        }
    }
    false
}

/// `moved` holds the comparisons that only a replaced `If` reads. They are
/// emitted just before the select, so that it can read the flags they set.
struct Choices<'a> {
    defined: Definitions<'a>,
    moved: HashMap<ValueId, Op>,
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
        if !self.chosen.contains(&condition) {
            return false;
        }
        self.choose(rebuild, b, condition, [then_region, else_region], results)
    }
}

impl Choices<'_> {
    /// Emits the operations of both arms, then a choice of the values they
    /// leave with.
    fn choose(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let source = rebuild.source();
        let Some(leaving) = Leaving::of(source, arms, results) else {
            return false;
        };
        for arm in arms {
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
                let word = rebuild.source().word();
                if values.iter().all(|&value| b.class(value).fits(class, word)) {
                    return choice(b, class, bit, values);
                }
                let chosen = choice(b, Class::Word, bit, values);
                b.fit_word(class, chosen)
            })
            .collect()
    }

    /// Returns the condition as a bit, and whether that bit is inverted.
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

/// Emits `then` if `bit` is one and `otherwise` if it is zero. A choice of one
/// and zero is the bit itself, or its inverse.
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

/// Copies one operation of an arm, computed at the class that `widened` gives
/// it.
fn speculate(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    (op, results): (Op, &[ValueId]),
    widened: &HashMap<ValueId, Class>,
    pass: &mut Choices<'_>,
) {
    // A conversion to a narrower class may only be valid if this arm is taken.
    // Skip it here, and narrow the chosen value.
    if let Op::Convert { value } = op
        && rebuild.source().fitted.contains(&results[0])
        && (rebuild.source().class(value)).fits(Class::Word, rebuild.source().word())
    {
        rebuild.stands_for(results[0], rebuild.value(value));
        return;
    }
    let Some(&class) = widened.get(&results[0]) else {
        rebuild.copy(b, op, results, pass);
        return;
    };
    let value = match op {
        Op::Binary { op, left, right } => {
            // A difference above zero means that the subtraction didn't stop at
            // zero.
            let own = rebuild.source().class(results[0]);
            let above_zero = own.facts().is_some_and(|facts| facts.low > 0);
            let op = match op {
                Binary::Monus if above_zero => Binary::Sub,
                _ => op,
            };
            b.binary_at(class, op, rebuild.value(left), rebuild.value(right))
        }
        Op::Shift {
            direction,
            value,
            by,
        } => b.shift(class, direction, rebuild.value(value), by),
        Op::Select {
            condition,
            then,
            otherwise,
        } => b.select_at(
            class,
            rebuild.value(condition),
            rebuild.value(then),
            rebuild.value(otherwise),
        ),
        Op::Convert { value } => b.convert(class, rebuild.value(value)),
        _ => unreachable!("only arithmetic is widened"),
    };
    rebuild.stands_for(results[0], value);
}

/// How both arms of an `If` leave: the values, and the class to choose each at.
/// `exit` is `None` if the arms yield the results of the `If`.
struct Leaving {
    values: [Vec<ValueId>; 2],
    classes: Vec<Class>,
    exit: Option<Exit>,
    /// Numbers that must be computed at a wider class than their own.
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

/// Returns whichever class of `left` and `right` contains every number of the
/// other, if one does.
pub(super) fn wider(source: &Program, left: ValueId, right: ValueId) -> Option<Class> {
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

fn is_register(class: Class, word: WordWidth) -> bool {
    matches!(class, Class::Address | Class::Frame(_)) || class.fits(Class::Word, word)
}

/// Returns the numbers that must be computed at a wider class than their own,
/// with that class. Returns `None` if an arm has too many operations, or one
/// that isn't safe to run on both paths.
fn speculated(source: &Program, arms: [RegionId; 2]) -> Option<HashMap<ValueId, Class>> {
    let mut widened = HashMap::default();
    for arm in arms {
        let mut counted = 0;
        for (op, results) in source.walk(arm) {
            let &[result] = results else {
                return None;
            };
            let class = computed_at(source, source.class(result), *op)?;
            if class != source.class(result) {
                widened.insert(result, class);
            }
            if !matches!(op, Op::Constant { .. } | Op::Convert { .. }) {
                counted += 1;
            }
        }
        if counted > CHEAP {
            return None;
        }
    }
    Some(widened)
}

/// Returns the class at which `op` is sure to finish, whatever its operands
/// are. `class` is the class of its result. Returns `None` if `op` may not run
/// on both paths.
fn computed_at(source: &Program, class: Class, op: Op) -> Option<Class> {
    let in_register = |value| is_register(source.class(value), source.word());
    if !is_register(class, source.word()) {
        return None;
    }
    match op {
        Op::Constant { .. }
        | Op::Compare {
            relation: Relation::Equal | Relation::Less,
            ..
        } => Some(class),
        // A conversion keeps the low bits, which can be any number of that
        // width.
        Op::Convert { .. } => Some(class.width().map_or(class, Class::fixed)),
        Op::Binary {
            op: Binary::Monus,
            left,
            right,
        } => (in_register(left) && in_register(right)).then_some(Class::Word),
        Op::Shift { .. }
        | Op::Select { .. }
        | Op::Binary {
            op: Binary::Add | Binary::Sub | Binary::Mul | Binary::And | Binary::Or | Binary::Xor,
            ..
        } if class.is_number() => Some(Class::Word),
        _ => None,
    }
}

/// Returns the least and greatest number of `class`.
const fn range(class: Class, word: WordWidth) -> Option<(u64, u64)> {
    match class {
        Class::Word => Some((0, u64::MAX >> (64 - word.bits()))),
        Class::Bounded(Bounds {
            low,
            high: Some(high),
            ..
        }) => Some((low, high)),
        _ => None,
    }
}

fn holds(class: Class, (low, high): (u64, u64), word: WordWidth) -> bool {
    range(class, word).is_some_and(|(least, most)| least <= low && high <= most)
}
