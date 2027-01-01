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
    let mut defined = Definitions::empty(program);
    let mut branches = Branches::default();
    let mut chosen = HashSet::default();
    for body in program.bodies() {
        branches.collect(program, body);
        if !branches.candidates.is_empty() {
            branches.choose(program, &mut defined, &mut chosen);
        }
    }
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

/// Outside a loop a branch runs too rarely to pay for computing both arms.
/// Index a function's values only if a branch in a loop has cheap arms.
#[derive(Default)]
struct Branches {
    regions: Vec<(RegionId, bool)>,
    tests: Vec<usize>,
    candidates: Vec<usize>,
    tested: HashSet<ValueId>,
    pending: Vec<ValueId>,
    read: Vec<ValueId>,
}

impl Branches {
    fn collect(&mut self, program: &Program, body: RegionId) {
        self.regions.clear();
        self.tests.clear();
        self.candidates.clear();
        self.regions.push((body, false));
        let mut next = 0;
        while let Some(&(region, looped)) = self.regions.get(next) {
            next += 1;
            for at in program.region(region).ops.range() {
                let op = program.ops[at];
                if let Some((_, arms)) = op.branch() {
                    self.tests.push(at);
                    self.regions.extend(arms.map(|arm| (arm, looped)));
                    if looped
                        && Leaving::of(program, arms, program.values(program.results[at])).is_some()
                    {
                        self.candidates.push(at);
                    }
                } else if let Op::Loop { body, .. } = op {
                    self.regions.push((body, true));
                }
            }
        }
    }

    fn choose(
        &mut self,
        program: &Program,
        defined: &mut Definitions<'_>,
        chosen: &mut HashSet<ValueId>,
    ) {
        for &(region, _) in &self.regions {
            for id in program.instructions(region) {
                defined.record(id);
            }
        }
        self.tested.clear();
        for &at in &self.tests {
            let (condition, arms) = program.ops[at].branch().expect("a branch");
            self.pending.push(condition);
            if let Some((relation, [left, right])) = defined.op(condition).and_then(Op::comparison)
            {
                // A minimum or maximum uses both operands only as data.
                if relation != Relation::Less || !picks_operands(program, arms, left, right) {
                    self.pending.extend([left, right]);
                }
            }
        }
        self.include_yields(program, defined);
        for &at in &self.candidates {
            let (condition, arms) = program.ops[at].branch().expect("a branch");
            let results = program.values(program.results[at]);
            let tested = results.iter().any(|result| self.tested.contains(result));
            // A later branch can jump straight from the yielding arm.
            // A distance reveals nothing about the branch taken.
            if (!tested || is_distance(program, defined, condition, arms))
                && is_loaded(program, defined, condition, &mut self.read)
            {
                chosen.insert(condition);
            }
        }
    }

    /// Follow only the results a later branch actually tests. Each result
    /// can in turn be yielded by either arm of an earlier branch.
    fn include_yields(&mut self, program: &Program, defined: &Definitions<'_>) {
        while let Some(value) = self.pending.pop() {
            if !self.tested.insert(value) {
                continue;
            }
            if let Some((op, at)) = defined.result(value)
                && let Some((_, arms)) = op.branch()
            {
                for arm in arms {
                    if let Some(values) = program.yielded(arm) {
                        self.pending.push(values[at]);
                    }
                }
            }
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
    let Some((Relation::Less, [left, right])) = defined.op(condition).and_then(Op::comparison)
    else {
        return false;
    };
    let reads_both = |arm| {
        matches!(*program.ops(arm), [Op::Binary { left: one, right: other, .. }]
            if [one, other] == [left, right] || [one, other] == [right, left])
    };
    arms.into_iter().all(reads_both)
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
fn is_loaded(
    program: &Program,
    defined: &Definitions<'_>,
    value: ValueId,
    read: &mut Vec<ValueId>,
) -> bool {
    read.clear();
    read.push(value);
    let mut at = 0;
    while let Some(&value) = read.get(at).filter(|_| at < MOST_READ) {
        at += 1;
        let Some((op, result)) = defined.result(value) else {
            continue;
        };
        let mut add = |input| {
            if !read.contains(&input) {
                read.push(input);
            }
        };
        match op {
            Op::Load { .. } => return true,
            Op::Float { .. }
            | Op::Binary { .. }
            | Op::Compare { .. }
            | Op::Convert { .. }
            | Op::Select { .. }
            | Op::Shift { .. } => program.operands(&op).for_each(add),
            branch @ Op::If { .. } => {
                for arm in branch.regions() {
                    if let Some(values) = program.yielded(arm) {
                        add(values[result]);
                    }
                }
            }
            _ => {}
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
        let Some((condition, [then_region, else_region])) = op.branch() else {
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
                rebuild.stand(results, &chosen);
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

/// Returns what stands for `value` fitted to `class` in an arm that runs regardless.
/// That's the whole number, except that a choice in the arm can only test a bit.
/// The low bit is the right one if the arm is taken.
fn unfitted(b: &mut Builder, class: Class, value: ValueId) -> ValueId {
    if class == Class::fixed(1) {
        b.convert(class, value)
    } else {
        value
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
        let class = rebuild.source().class(results[0]);
        let kept = unfitted(b, class, rebuild.value(value));
        rebuild.stands_for(results[0], kept);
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
