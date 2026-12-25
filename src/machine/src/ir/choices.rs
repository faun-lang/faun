//! Branches written as choices: an `If` whose arms differ only in values
//! becomes a [`Op::Select`] of them, for a target that chooses without a
//! branch. Enter through [`choose`].
//!
//! Choosing runs both arms, so it moves work onto a path that would not have
//! run it, which `docs/language/computation.md` allows only for work that cannot fail to
//! finish. So an arm is chosen only where it computes nothing but a few
//! cheap operations that are total: no load, call, store, division or loop.
//! The test may have narrowed a number the arm it would now run without
//! computes, so each is computed in a word, which wraps where it does not
//! fit. Only the number chosen has to be right, and that one fits.
//!
//! Work that both arms do is not speculated: see [`shared`].

mod shared;

use std::cell::RefCell;

use barb::Bounds;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use shared::Sharing;

use super::definitions::Definitions;
use super::ownership::callees;
use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Exit, Op, Program, RegionId, Relation, ValueId, WordWidth};

/// The most operations an arm may compute, besides constants and
/// conversions, and still be run on a path that would not have run it.
const CHEAP: usize = 4;

/// `program` with each `If` whose arms compute only cheap total operations
/// and leave alike written as a choice of the values they leave with.
#[must_use]
pub fn choose(program: &Program) -> Program {
    choose_if_needed(program).unwrap_or_else(|| program.clone())
}

/// An arm holding a branch may be chosen once that branch is.
pub(crate) fn choose_if_needed(program: &Program) -> Option<Program> {
    let recursive = recursive(program);
    let mut chosen = choose_innermost(program, &recursive)?;
    while let Some(outer) = choose_innermost(&chosen, &recursive) {
        chosen = outer;
    }
    Some(chosen)
}

/// Which functions are in a cycle of calls.
fn recursive(program: &Program) -> Vec<bool> {
    let functions = program.functions().iter();
    let calls: Vec<_> = functions
        .map(|function| callees(program, function))
        .collect();
    let mut recursive = vec![false; calls.len()];
    for round in barb::rounds(&calls) {
        if round.len() > 1 || calls[round[0].index()].contains(&round[0]) {
            for function in round {
                recursive[function.index()] = true;
            }
        }
    }
    recursive
}

fn choose_innermost(program: &Program, recursive: &[bool]) -> Option<Program> {
    let defined = program.definitions();
    let tested = tested(program, &defined);
    let looped = looped(program, recursive);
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

/// The conditions of the `If`s to choose: in what repeats, testing what was
/// loaded, and yielding nothing a later branch tests, or a distance, which
/// says nothing to a branch that tests it.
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
            } if (!results.iter().any(|result| tested.contains(result))
                && is_loaded(program, defined, condition))
                || is_distance(program, defined, condition, [then_region, else_region]) =>
            {
                Leaving::of(program, [then_region, else_region], results).map(|_| condition)
            }
            _ => None,
        })
        .collect()
}

/// The regions that run once each time round a loop, or each time a function
/// calls itself: a branch outside one runs too seldom for a misprediction to
/// cost what both arms do.
fn looped(program: &Program, recursive: &[bool]) -> Vec<RegionId> {
    let mut looped = Vec::new();
    let mut pending: Vec<(RegionId, bool)> = (program.functions().iter().zip(recursive))
        .filter_map(|(function, &recursive)| Some((function.body()?, recursive)))
        .collect();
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

fn picks_operands(program: &Program, arms: [RegionId; 2], left: ValueId, right: ValueId) -> bool {
    let yields = arms.map(|arm| {
        let &[value] = program.yielded(arm)? else {
            return None;
        };
        program.ops(arm).is_empty().then_some(value)
    });
    yields == [Some(left), Some(right)] || yields == [Some(right), Some(left)]
}

/// Whether each arm is one operation of the two loaded numbers the test
/// compared, as where they are the distance between them. Both arms wait for
/// both numbers, so what a branch would be spared is the operation alone.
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

/// The most values [`is_loaded`] looks at before it gives up.
const MOST_READ: usize = 64;

/// Whether `value` is computed from what a load just read, which a
/// processor cannot predict as it can a count or an index: choosing pays
/// only where a branch would often be mispredicted, as on the flags a sieve
/// counts. The check around a load may be predictable and what it loads not,
/// so what a branch yields is followed into its arms.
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
        if !self.chosen.contains(&condition) {
            return false;
        }
        self.choose(rebuild, b, condition, [then_region, else_region], results)
    }
}

impl Choices<'_> {
    /// The arms' operations, and a choice of what they leave with.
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
        let condition = self.condition(rebuild, b, condition);
        if leaving.shared != [0, 0] {
            let sharing = Sharing {
                rebuild,
                condition,
                made: RefCell::default(),
            };
            let shared = |at: usize| source.walk(arms[at]).take(leaving.shared[at]).collect();
            sharing.ops(b, [shared(0), shared(1)], self);
        }
        for (arm, shared) in arms.into_iter().zip(leaving.shared) {
            for (&op, results) in source.walk(arm).skip(shared) {
                speculate(rebuild, b, (op, results), &leaving.widened, self);
            }
        }
        let chosen = choices(rebuild, b, condition, &leaving);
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

    /// What choosing tests, written here where only choosing reads it.
    fn condition(&self, rebuild: &Rebuild<'_>, b: &mut Builder, condition: ValueId) -> Condition {
        if let Some(&Op::Compare {
            relation,
            left,
            right,
        }) = self.moved.get(&condition)
        {
            return Condition::Compare {
                relation,
                left: rebuild.value(left),
                right: rebuild.value(right),
                holds: true,
            };
        }
        let class = Class::fixed(1);
        let bit = rebuild.value(condition);
        if b.class(bit).fits(class, rebuild.source().word()) {
            Condition::Bit(bit)
        } else if matches!(self.defined.op(condition), Some(Op::Compare { .. })) {
            Condition::Bit(b.convert(class, bit))
        } else {
            let zero = b.constant(b.class(bit), 0);
            Condition::Compare {
                relation: Relation::Equal,
                left: bit,
                right: zero,
                holds: false,
            }
        }
    }
}

/// A choice of each pair of values the arms leave with.
fn choices(
    rebuild: &Rebuild<'_>,
    b: &mut Builder,
    condition: Condition,
    leaving: &Leaving,
) -> Vec<ValueId> {
    let [then, otherwise] = &leaving.values;
    (then.iter().zip(otherwise))
        .zip(&leaving.classes)
        .map(|((&then, &otherwise), &class)| {
            let values = [then, otherwise].map(|old| rebuild.value(old));
            condition.choice(b, class, values)
        })
        .collect()
}

/// What an `If` tested.
#[derive(Clone, Copy)]
enum Condition {
    Bit(ValueId),
    /// Written again for each choice, which then reads the flags it sets.
    Compare {
        relation: Relation,
        left: ValueId,
        right: ValueId,
        /// Whether the condition holds where the comparison does.
        holds: bool,
    },
}

impl Condition {
    /// The first of `values` where the condition holds and the second where it
    /// does not, at `class`.
    fn choice(self, b: &mut Builder, class: Class, values: [ValueId; 2]) -> ValueId {
        let [then, otherwise] = values;
        if then == otherwise {
            return then;
        }
        let (bit, values) = match self {
            Self::Bit(bit) => (bit, values),
            Self::Compare {
                relation,
                left,
                right,
                holds,
            } => {
                let compared = b.compare(relation, left, right);
                let values = if holds { values } else { [otherwise, then] };
                (b.convert(Class::fixed(1), compared), values)
            }
        };
        let word = b.word();
        if values.iter().all(|&value| b.class(value).fits(class, word)) {
            return choice(b, class, bit, values);
        }
        let chosen = choice(b, Class::Word, bit, values);
        b.fit_word(class, chosen)
    }
}

/// `then` where `bit` is one and `otherwise` where it is zero, at `class`.
/// A choice of one and zero is the bit itself, or the bit flipped.
fn choice(b: &mut Builder, class: Class, bit: ValueId, values: [ValueId; 2]) -> ValueId {
    let [then, otherwise] = values;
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
    // A number known to fit a narrower class fits it only where its arm is
    // taken, so it is chosen as it is and the choice is what fits.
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
            // A difference that is never zero did not stop there.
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

/// How both arms of an `If` leave: their values and the classes a choice
/// of them is held at, and the exit they take, or none where they yield
/// the `If`'s results.
struct Leaving {
    values: [Vec<ValueId>; 2],
    classes: Vec<Class>,
    exit: Option<Exit>,
    /// How many operations at the start of each arm the two share.
    shared: [usize; 2],
    /// The arms' numbers computed at a class wider than their own.
    widened: HashMap<ValueId, Class>,
}

impl Leaving {
    fn of(source: &Program, arms: [RegionId; 2], results: &[ValueId]) -> Option<Self> {
        let [then, otherwise] = arms.map(|arm| source.region(arm));
        if !source.values(then.params).is_empty() || !source.values(otherwise.params).is_empty() {
            return None;
        }
        let shared = shared::shared(source, arms)?;
        let widened = speculated(source, arms, shared)?;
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
            shared,
            widened,
        })
    }
}

/// The class of `left` and `right` that holds every number the other can
/// be, if one does.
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

/// Whether a value of `class` is held in one register.
fn is_register(class: Class, word: WordWidth) -> bool {
    matches!(class, Class::Address | Class::Frame(_)) || class.fits(Class::Word, word)
}

/// The class each number the arms compute, after what they share, is computed
/// at where that is not its own, or `None` where an arm computes more than a
/// few operations, or one that may not run on a path that would not have run
/// it.
fn speculated(
    source: &Program,
    arms: [RegionId; 2],
    shared: [usize; 2],
) -> Option<HashMap<ValueId, Class>> {
    let mut widened = HashMap::default();
    for (arm, shared) in arms.into_iter().zip(shared) {
        let mut counted = 0;
        for (op, results) in source.walk(arm).skip(shared) {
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

/// The class `op`, whose result is of `class`, is computed at so that it
/// finishes whatever its operands are, if it may run on any path.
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
        // A conversion keeps the low bits, which may be any its width holds.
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
