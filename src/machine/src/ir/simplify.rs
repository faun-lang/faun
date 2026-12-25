//! Simplifies code left by lowering and by the passes that call this one again.

mod bits;
mod division;
mod float_order;
mod guarded;
mod interval;
mod lookup;
mod prepend;
mod spans;

mod arithmetic;

use division::Divided;
use prepend::{Pieces, Pushed, temporary_pushes};

use rustc_hash::FxHashMap as HashMap;

use num_bigint::BigUint;

use barb::Bounds;
use barb::float::{Float, Format, Operation};

use super::definitions::Definitions;
use super::{
    Binary, Builder, Class, Direction, Exit, Offset, Op, Optimization, Program, Range, RegionId,
    Relation, ShapeId, ValueId, digits, model::wrap, rewrite,
};

const WORD_FLOOR: u16 = 16;

/// The depth limit for simplifying the arithmetic under a modulo. It is larger
/// than real expressions need.
const LOW_DEPTH: u8 = 32;

#[must_use]
pub(crate) fn simplify(source: &Program, optimization: Optimization) -> Program {
    simplified(source, optimization).0
}

/// Simplifies the program if it still compares two floats by rank, and returns
/// `None` otherwise.
///
/// A second round runs if this rewrote an order as thresholds on the float's
/// bit pattern. A clamp between two thresholds bounds the values that later
/// tests read, and only a pass that starts from the thresholds can use that.
#[must_use]
pub(super) fn simplify_orders(source: &Program, optimization: Optimization) -> Option<Program> {
    let wrote = Wrote::of(source);
    let mut ops = source.regions.ids().flat_map(|region| source.walk(region));
    let ordered = ops.any(|(op, _)| match *op {
        Op::Compare {
            relation,
            left,
            right,
        } => wrote.orders(source, relation, [left, right]),
        _ => false,
    });
    if !ordered {
        return None;
    }
    let (program, rewritten) = simplified(source, optimization);
    Some(if rewritten {
        simplify(&super::prune(program), optimization)
    } else {
        program
    })
}

/// Returns the simplified program, and whether a float's order was rewritten.
fn simplified(source: &Program, optimization: Optimization) -> (Program, bool) {
    let lowered_for = match optimization {
        Optimization::Lowered { word_bits } => Some(word_bits),
        _ => None,
    };
    let word_bits = source.layout.map(|layout| layout.word_bits);
    let (constant_division_bits, software_division) = match optimization {
        Optimization::Legalized {
            constant_division_bits,
            software_division,
        } => (constant_division_bits, software_division),
        _ => (0, false),
    };
    let wrote = Wrote::of(source);
    let implied = guarded::implied(source, &wrote);
    let uses = source.use_counts();
    let spare = spare_differences(source, &wrote, &uses);
    let mut pass = Simplify {
        immediate_bits: lowered_for.or(word_bits),
        comparisons: HashMap::default(),
        pushes: temporary_pushes(source, &uses),
        pieces: Pieces::of(source, &wrote, &uses),
        wrote,
        steps: vec![None; source.values_count()],
        folded: vec![None; source.values_count()],
        word_bits,
        constant_division_bits,
        software_division,
        legalized: matches!(optimization, Optimization::Legalized { .. }),
        word: lowered_for.map_or_else(|| source.word(), super::WordWidth::new),
        uses,
        spare,
        implied,
        small: vec![None; source.values_count()],
        sums: vec![None; source.values_count()],
        ordered: false,
    };
    let program = rewrite::rebuild(source, &mut pass);
    (program, pass.ordered)
}

struct Simplify<'a> {
    wrote: Wrote<'a>,
    /// Maps each tag that this pass wrote to the word comparison it came from.
    /// Both are values of the output program, including those in regions that
    /// were copied.
    comparisons: HashMap<ValueId, ValueId>,
    pushes: HashMap<ValueId, Pushed>,
    pieces: Pieces,
    steps: Vec<Option<Step>>,
    folded: Vec<Option<u64>>,
    word_bits: Option<u16>,
    constant_division_bits: u16,
    /// See [`crate::targets::Tuning::software_division`].
    software_division: bool,
    /// Whether all passes that find a value's bounds from the comparisons
    /// around it have already run.
    legalized: bool,
    /// The program's word: see [`Program::word`].
    word: super::WordWidth,
    /// The width of the target's word. It is known from lowering onwards,
    /// before the program has a layout.
    immediate_bits: Option<u16>,
    uses: Vec<usize>,
    /// Whether each value is only needed for tests against constants. See
    /// [`spare_differences`].
    spare: Vec<bool>,
    /// The result of each comparison that an enclosing branch already decides.
    /// See [`guarded`].
    implied: Vec<Option<u64>>,
    /// The bounded number behind each natural that this pass narrowed. The
    /// natural is written as a conversion of it.
    small: Vec<Option<ValueId>>,
    sums: Vec<Option<arithmetic::NaturalSum>>,
    ordered: bool,
}

#[derive(Clone, Copy)]
struct Step {
    from: ValueId,
    by: u64,
    width: Option<u16>,
}

impl rewrite::Pass for Simplify<'_> {
    fn exit(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        end: super::Terminator,
    ) -> bool {
        self.pieces.start_piece(rebuild, b, end)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "one arm per shape the pass recognises"
    )]
    fn op(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Op,
        results: &[ValueId],
    ) -> bool {
        // A number of zero bits is always zero, and no target has an
        // instruction of that width.
        if matches!(op, Op::Binary { .. } | Op::Shift { .. })
            && rebuild.source().class(results[0]).width() == Some(0)
        {
            let zero = b.constant(rebuild.source().class(results[0]), 0);
            self.folded[results[0].index()] = Some(0);
            rebuild.stands_for(results[0], zero);
            return true;
        }
        if let Op::Binary { op, left, right } = op
            && self.folding(rebuild, b, op, [left, right], results[0])
        {
            return true;
        }
        // If one sequence is empty, there is no pair of elements to compare.
        if let Op::BufferDifference { operands, .. } = op
            && [2, 5].into_iter().any(|at| {
                let len = rebuild.source().values(operands)[at];
                b.constant_value(rebuild.value(len)) == Some(0)
            })
        {
            self.folded[results[0].index()] = Some(0);
            rebuild.stands_for(results[0], b.constant(Class::Word, 0));
            return true;
        }
        if let Op::Select {
            condition,
            then,
            otherwise,
        } = op
            && let Some(chosen) = self.chosen(rebuild, condition, [then, otherwise])
        {
            rebuild.stands_for(results[0], rebuild.value(chosen));
            return true;
        }
        if self.immediate_bits.is_some_and(|bits| bits >= 32)
            && let Op::Compare {
                relation,
                left,
                right,
            } = op
            && let Some(replacement) = self.wrote.float_order(rebuild, b, relation, [left, right])
        {
            self.ordered = true;
            rebuild.stands_for(results[0], replacement);
            return true;
        }
        if self.legalized
            && let Op::Compare {
                relation: Relation::Less,
                left,
                right,
            } = op
            && let Some(format) = self.wrote.clamped(rebuild.source(), left, right)
        {
            let [value, limit] = [left, right].map(|value| rebuild.value(value));
            let reached = b.float_not_above(format, limit, value);
            let zero = b.constant(Class::Word, 0);
            rebuild.stands_for(results[0], b.compare(Relation::Equal, reached, zero));
            return true;
        }
        if let Op::Compare {
            relation,
            left,
            right,
        } = op
            && let Some(result) = self.decided(rebuild.source(), relation, left, right)
        {
            self.folded[results[0].index()] = Some(result);
            rebuild.stands_for(results[0], b.constant(Class::Word, result));
            return true;
        }
        if let Op::Compare { .. } = op
            && let Some(result) = self.implied[results[0].index()]
        {
            self.folded[results[0].index()] = Some(result);
            rebuild.stands_for(results[0], b.constant(Class::Word, result));
            return true;
        }
        match op {
            Op::Float { float, operands } if float.operation == Operation::Mul => {
                let two = match float.format {
                    Format::Binary32 => u64::from(2.0f32.to_bits()),
                    Format::Binary64 => 2.0f64.to_bits(),
                };
                let args = rebuild.source().values(operands);
                let value = if self.number(args[0]) == Some(two) {
                    args[1]
                } else if self.number(args[1]) == Some(two) {
                    args[0]
                } else {
                    return false;
                };
                // Doubling preserves signed zero and needs only one input
                // register.
                let add = Float {
                    operation: Operation::Add,
                    ..float
                };
                let value = rebuild.value(value);
                rebuild.stands_for(results[0], b.float(add, &[value, value]));
                true
            }
            Op::Float { float, operands } if float.operation == Operation::Div => {
                let args = rebuild.source().values(operands);
                let (dividend, divisor) = (args[0], args[1]);
                let Some(reciprocal) = self
                    .number(divisor)
                    .and_then(|divisor| float.format.reciprocal(divisor))
                else {
                    return false;
                };
                // A division costs as much as several products. Multiplying by
                // an exact reciprocal rounds to the same number.
                let multiply = Float {
                    operation: Operation::Mul,
                    ..float
                };
                let dividend = rebuild.value(dividend);
                // The reciprocal may not fit in the divisor's class.
                let reciprocal = b.constant(Class::fixed(float.format.bits()), reciprocal);
                rebuild.stands_for(results[0], b.float(multiply, &[dividend, reciprocal]));
                true
            }
            Op::BufferPrepend { .. } => self.join_elements(rebuild, b, op, results),
            Op::BufferExtend { operands, shape } => {
                self.append_piece(rebuild, b, operands, shape, results)
                    || self.join_elements(rebuild, b, op, results)
            }
            Op::CellField { cell, index, shape } => {
                let Some(Op::Cell {
                    fields,
                    shape: created,
                    ..
                }) = self.wrote.op(cell)
                else {
                    return false;
                };
                if shape != created {
                    return false;
                }
                let index = usize::try_from(index).expect("a validated field index");
                let field = rebuild.source().values(fields)[index];
                let bounded = rebuild.value(field);
                if !b
                    .class(bounded)
                    .fits(rebuild.source().class(results[0]), self.word)
                {
                    return false;
                }
                // The cell itself stays until pruning, so any effect of
                // evaluating its fields is kept.
                rebuild.stands_for(results[0], bounded);
                true
            }
            Op::CellTag { cell } => {
                let Some(Op::Cell { tag, .. }) = self.wrote.op(cell) else {
                    return false;
                };
                let bounded = b.constant(Class::Word, u64::from(tag));
                rebuild.stands_for(results[0], bounded);
                true
            }
            Op::Load {
                width,
                address,
                offset,
            } => self.effective(rebuild, b, address, offset).is_some_and(
                |arithmetic::EffectiveAddress { address, offset }| {
                    let class = rebuild.source().class(results[0]);
                    rebuild.stands_for(results[0], b.load_as(width, address, offset, class));
                    true
                },
            ),
            Op::Store {
                width,
                address,
                offset,
                value,
            } => self.effective(rebuild, b, address, offset).is_some_and(
                |arithmetic::EffectiveAddress { address, offset }| {
                    b.store(width, address, offset, rebuild.value(value));
                    true
                },
            ),
            Op::Convert { value } => {
                if rebuild.source().fitted.contains(&results[0]) {
                    return false;
                }
                let class = rebuild.source().class(results[0]);
                self.converted(rebuild, b, class, value, results[0])
                    || self.cleared(rebuild, class, value, results[0])
                    || self.wrapping(rebuild, b, class, value, results[0])
                    || self.widened(rebuild, b, class, value, results[0])
            }
            Op::Shift {
                direction,
                value,
                by,
            } => {
                self.shifted(rebuild, b, direction, value, by, results[0])
                    || (direction == Direction::Down
                        && self.unshifted(rebuild, b, value, by, results[0]))
            }
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            } => {
                (left == right && shifting(rebuild, b, Direction::Up, left, 1, results[0]))
                    || self.stepping(rebuild, b, left, right, results[0])
                    || self.regrouped(rebuild, b, left, right, results[0])
                    || self.regrouped(rebuild, b, right, left, results[0])
            }
            Op::Binary {
                op: Binary::Sub,
                left,
                right,
            } => self.taken_at_once(rebuild, b, left, right, results[0]),
            Op::Binary {
                op: Binary::Mul,
                left,
                right,
            } => {
                let shifted = [(left, right), (right, left)]
                    .into_iter()
                    .find_map(|(value, by)| Some((value, self.places(by)?)));
                shifted.is_some_and(|(value, by)| {
                    shifting(rebuild, b, Direction::Up, value, by, results[0])
                }) || self.moved(rebuild, b, Binary::ShiftUp, left, right, results[0])
                    || self.moved(rebuild, b, Binary::ShiftUp, right, left, results[0])
                    || self.narrowed_product(rebuild, b, left, right, results[0])
            }
            Op::Binary {
                op: Binary::Div,
                left,
                right,
            } => {
                self.places(right)
                    .is_some_and(|by| shifting(rebuild, b, Direction::Down, left, by, results[0]))
                    || self.moved(rebuild, b, Binary::ShiftDown, left, right, results[0])
                    || self.divided(rebuild, b, left, right, results[0], Divided::Quotient)
                    || self.high_half(rebuild, b, left, right, results[0])
                    || self.divided_by_natural(
                        rebuild,
                        b,
                        left,
                        right,
                        results[0],
                        Divided::Quotient,
                    )
            }
            Op::Binary {
                op: Binary::Mod,
                left,
                right,
            } => {
                self.kept(rebuild.source(), right)
                    .is_some_and(|bits| Self::remainder(rebuild, b, left, bits, results[0]))
                    || self.below_moved(rebuild, b, left, right, results[0])
                    || self.divided(rebuild, b, left, right, results[0], Divided::Remainder)
                    || self.divided_by_natural(
                        rebuild,
                        b,
                        left,
                        right,
                        results[0],
                        Divided::Remainder,
                    )
            }
            Op::Binary {
                op: Binary::And,
                left,
                right,
            } => {
                self.masked(rebuild.source(), right)
                    .is_some_and(|bits| Self::remainder(rebuild, b, left, bits, results[0]))
                    || self
                        .masked(rebuild.source(), left)
                        .is_some_and(|bits| Self::remainder(rebuild, b, right, bits, results[0]))
                    || self.clear_together(rebuild, b, [left, right], results[0])
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.taken(rebuild, b, condition, [then_region, else_region], results)
                    || self.interval(rebuild, b, condition, [then_region, else_region], results)
                    || self.bits(rebuild, b, condition, [then_region, else_region], results)
                    || self.counts(rebuild, b, condition, [then_region, else_region], results)
                    || self.lookup(rebuild, b, condition, [then_region, else_region], results)
                    || self.branching(rebuild, b, condition, [then_region, else_region], results)
            }
            Op::Compare {
                relation: relation @ (Relation::Equal | Relation::Less),
                left,
                right,
            } if self.number(left).is_some() && self.number(right).is_some() => {
                let (Some(x), Some(y)) = (self.number(left), self.number(right)) else {
                    return false;
                };
                let result = u64::from(if relation == Relation::Equal {
                    x == y
                } else {
                    x < y
                });
                self.folded[results[0].index()] = Some(result);
                rebuild.stands_for(results[0], b.constant(Class::Word, result));
                true
            }
            Op::Compare {
                relation: Relation::Less,
                left,
                right,
            } => {
                if let Some((a, k)) = self.offset_sum(left)
                    && let Some((c, j)) = self.offset_sum(right)
                    && k == j
                {
                    let less = b.compare(Relation::Less, rebuild.value(a), rebuild.value(c));
                    rebuild.stands_for(results[0], less);
                    return true;
                }
                false
            }
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } => {
                self.divisible(rebuild, b, left, right, results[0])
                    || self.equal_before_difference(rebuild, b, left, right, results[0])
            }
            _ => false,
        }
    }
}

/// Returns which values are only tested against constants, directly or after
/// subtracting constants from them.
///
/// In `y = x - 2` and then `y == 3`, the test can become `x == 5`. If every
/// reader of `y` is of this kind, the subtraction isn't needed.
fn spare_differences(source: &Program, wrote: &Wrote<'_>, uses: &[usize]) -> Vec<bool> {
    let constant = |value: ValueId| matches!(wrote.op(value), Some(Op::Constant { .. }));
    let mut asked = vec![0; source.values_count()];
    let mut taken: Vec<Vec<ValueId>> = vec![Vec::new(); source.values_count()];
    for (op, results) in source.regions.ids().flat_map(|region| source.walk(region)) {
        match *op {
            Op::Binary {
                op: Binary::Sub,
                left,
                right,
            } if constant(right) => taken[left.index()].push(results[0]),
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } => {
                if constant(right) {
                    asked[left.index()] += 1;
                } else if constant(left) {
                    asked[right.index()] += 1;
                }
            }
            _ => {}
        }
    }
    let mut spare = vec![None; source.values_count()];
    (0..source.values_count())
        .map(|at| is_spare(ValueId::at(at), uses, &asked, &taken, &mut spare))
        .collect()
}

fn is_spare(
    value: ValueId,
    uses: &[usize],
    asked: &[usize],
    taken: &[Vec<ValueId>],
    spare: &mut [Option<bool>],
) -> bool {
    if let Some(known) = spare[value.index()] {
        return known;
    }
    let readers = &taken[value.index()];
    let known = uses[value.index()] == asked[value.index()] + readers.len()
        && readers
            .iter()
            .all(|&reader| is_spare(reader, uses, asked, taken, spare));
    spare[value.index()] = Some(known);
    known
}

/// Replaces a multiply, a divide or a sum of a value with itself by one shift.
fn shifting(
    rebuild: &rewrite::Rebuild<'_>,
    b: &mut Builder,
    direction: Direction,
    value: ValueId,
    by: u32,
    result: ValueId,
) -> bool {
    let class = rebuild.source().class(result);
    if !matches!(class, Class::Bounded(_) | Class::Word) {
        return false;
    }
    let Ok(by) = u16::try_from(by) else {
        return false;
    };
    if by == 0 || by >= class.width().unwrap_or(WORD_FLOOR) {
        return false;
    }
    let bounded = b.shift(class, direction, rebuild.value(value), by);
    rebuild.stands_for(result, bounded);
    true
}

impl Simplify<'_> {
    /// Returns the value that a select chooses, if its condition is known or
    /// both values are the same.
    fn chosen(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        condition: ValueId,
        [then, otherwise]: [ValueId; 2],
    ) -> Option<ValueId> {
        match self.number(condition) {
            Some(0) => Some(otherwise),
            Some(_) => Some(then),
            None => (rebuild.value(then) == rebuild.value(otherwise)).then_some(then),
        }
    }

    fn stepping(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        let class = rebuild.source().class(result);
        let Some(step) = self.stepped(left, right, class) else {
            return false;
        };
        self.steps[result.index()] = Some(step);
        // The step is a constant of its own class. The sum is computed at the
        // width of the original additions.
        let by = b.constant(Class::Bounded(Bounds::at(step.by)), step.by);
        let from = rebuild.value(step.from);
        rebuild.stands_for(result, b.binary_at(class, Binary::Add, from, by));
        true
    }

    fn branching(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        if let Some(arithmetic::BoundTest { value, bound }) =
            self.left_nothing(rebuild.source(), condition)
        {
            let below = b.compare(Relation::Less, rebuild.value(bound), rebuild.value(value));
            let fresh = rebuild.if_(b, below, results, arms[1], arms[0], self);
            for (&was, now) in results.iter().zip(fresh) {
                rebuild.stands_for(was, now);
            }
            return true;
        }
        let tag = self.wrote.tested_tag(condition);
        let emitted = tag.as_ref().and_then(|test| {
            self.comparisons
                .get(&rebuild.value(test.condition))
                .map(|&value| (value, test.order.arms(arms)))
        });
        let (test, [then_region, else_region]) = if let Some(pair) = emitted {
            pair
        } else {
            let decided = self.wrote.asks(rebuild.source(), condition, tag);
            let is_unchanged = decided.is_none();
            let test = decided.unwrap_or(BranchTest {
                condition,
                order: ArmOrder::Same,
            });
            let arms = test.order.arms(arms);
            if self.threading(rebuild, b, test.condition, arms, results) {
                return true;
            }
            match self.extracted_bit(test.condition) {
                Some(bit) => (rebuild.value(bit.condition), bit.order.arms(arms)),
                None if is_unchanged => return false,
                None => (rebuild.value(test.condition), arms),
            }
        };
        let fresh = rebuild.if_(b, test, results, then_region, else_region, self);
        for (&was, now) in results.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
        true
    }

    /// If `condition` compares the lowest bit of a wider value with zero or
    /// one, returns a test of the bit itself. Targets can branch on the bit
    /// without an instruction that compares it.
    ///
    /// The passes before legalization look for the comparison. One finds the
    /// order of two floats by the comparison of a sign bit, for example.
    fn extracted_bit(&self, condition: ValueId) -> Option<BranchTest> {
        let bit = self
            .wrote
            .tested_tag(condition)
            .filter(|_| self.legalized)?;
        let Some(Op::Convert { value }) = self.wrote.op(bit.condition) else {
            return None;
        };
        // Branching on a comparison is better than branching on its result.
        (!matches!(self.wrote.op(value), Some(Op::Compare { .. }))).then_some(bit)
    }

    /// Rebuilds a branch whose condition an earlier branch has already tested.
    /// Its arms can use the value that the earlier arm yielded, if that is a
    /// constant or was defined before the earlier branch.
    fn threading(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let sides = self.wrote.sides(rebuild, condition);
        if sides.iter().all(Vec::is_empty) {
            return false;
        }
        let pass = std::cell::RefCell::new(&mut *self);
        let arm = |b: &mut Builder, side: usize| {
            let bounded: Vec<_> = sides[side]
                .iter()
                .map(|&(was, returned)| {
                    let before = rebuild.standing(was);
                    let now = match returned {
                        BranchValue::Number(number, class) => b.constant(class, number),
                        BranchValue::Before(value) => rebuild.value(value),
                    };
                    rebuild.stands_for(was, now);
                    (was, before)
                })
                .collect();
            let mut pass = pass.borrow_mut();
            rebuild.region(b, arms[side], &[], &mut **pass);
            for (was, before) in bounded {
                rebuild.restand(was, before);
            }
        };
        let fresh = b.if_(
            rebuild.value(condition),
            &rebuild.classes(results),
            |b| arm(b, 0),
            |b| arm(b, 1),
        );
        for (&was, now) in results.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
        true
    }

    fn stepped(&self, left: ValueId, right: ValueId, class: Class) -> Option<Step> {
        if !matches!(class, Class::Word | Class::Bounded(_)) {
            return None;
        }
        let by = self.number(right)?;
        let width = class.width();
        let bounded = match self.steps[left.index()] {
            Some(bounded) if bounded.width == width => Step {
                from: bounded.from,
                by: bounded.by.checked_add(by)?,
                width,
            },
            _ => Step {
                from: left,
                by,
                width,
            },
        };
        // Steps can be combined only if their sum fits in the width that the
        // additions were computed at. For a word, that is the target's word,
        // which is at least 16 bits.
        let bits = match class {
            Class::Word => self.immediate_bits.unwrap_or(16),
            _ => class.width().unwrap_or(64),
        };
        (bits >= 64 || bounded.by >> bits == 0).then_some(bounded)
    }
}

#[derive(Clone, Copy)]
enum BranchValue {
    Number(u64, Class),
    Before(ValueId),
}

struct Branch {
    regions: [RegionId; 2],
    results: Range,
}

#[derive(Clone, Copy)]
enum ArmOrder {
    Same,
    Reversed,
}

impl ArmOrder {
    const fn arms(self, arms: [RegionId; 2]) -> [RegionId; 2] {
        match self {
            Self::Same => arms,
            Self::Reversed => [arms[1], arms[0]],
        }
    }
}

struct BranchTest {
    condition: ValueId,
    order: ArmOrder,
}

struct Wrote<'a> {
    source: &'a Program,
    definitions: Definitions<'a>,
    branches: HashMap<ValueId, Vec<Branch>>,
}

struct Choice {
    test: ValueId,
    yes: ValueId,
    no: ValueId,
}

impl<'a> Wrote<'a> {
    fn scalar_choice(&self, source: &Program, value: ValueId) -> Option<Choice> {
        let Op::If {
            condition: test,
            then_region,
            else_region,
        } = self.op(value)?
        else {
            return None;
        };
        let (&[yes], &[no]) = (source.yielded(then_region)?, source.yielded(else_region)?) else {
            return None;
        };
        Some(Choice { test, yes, no })
    }

    fn of(source: &'a Program) -> Self {
        let mut definitions = Definitions::empty(source);
        let mut branches: HashMap<ValueId, Vec<Branch>> = HashMap::default();
        let mut stack = Vec::new();
        for body in source.bodies() {
            stack.push(body);
            while let Some(region) = stack.pop() {
                for id in source.instructions(region) {
                    let (op, results) = definitions.record(id);
                    match op {
                        Op::If {
                            condition,
                            then_region,
                            else_region,
                        } => {
                            let regions = [then_region, else_region];
                            stack.extend(regions);
                            if !results.is_empty() {
                                branches
                                    .entry(condition)
                                    .or_default()
                                    .push(Branch { regions, results });
                            }
                        }
                        Op::Loop { body, .. } => stack.push(body),
                        _ => {}
                    }
                }
            }
        }
        Self {
            source,
            definitions,
            branches,
        }
    }

    fn op(&self, value: ValueId) -> Option<Op> {
        self.definitions.op(value)
    }

    fn typed(&self, value: ValueId) -> Option<(Op, Class)> {
        Some((self.op(value)?, self.source.class(value)))
    }

    /// Returns, for each arm of a branch on `condition`, the values that
    /// earlier branches on it yielded in the same arm.
    fn sides(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        condition: ValueId,
    ) -> [Vec<(ValueId, BranchValue)>; 2] {
        let source = rebuild.source();
        let mut sides: [Vec<(ValueId, BranchValue)>; 2] = [Vec::new(), Vec::new()];
        let Some(branches) = self.branches.get(&condition) else {
            return sides;
        };
        for &Branch { regions, results } in branches {
            let results = source.values(results);
            if results.iter().all(|&was| rebuild.standing(was).is_none()) {
                continue;
            }
            let inside = within(source, regions);
            for (side, bounded) in sides.iter_mut().enumerate() {
                let yielded = source.outgoing(regions[side]);
                for (&was, &value) in results.iter().zip(yielded) {
                    // An arm that is never reached can yield a value that
                    // doesn't fit the join.
                    let class = source.class(was);
                    if !source.class(value).fits(class, source.word()) {
                        continue;
                    }
                    let returned = match self.number(value) {
                        Some(number) => BranchValue::Number(number, class),
                        None if !inside.contains(&value) => BranchValue::Before(value),
                        None => continue,
                    };
                    bounded.push((was, returned));
                }
            }
        }
        sides
    }

    fn number(&self, value: ValueId) -> Option<u64> {
        let (op, class) = self.typed(value)?;
        match op {
            Op::Constant { value } if matches!(class, Class::Word | Class::Bounded(_)) => {
                Some(value)
            }
            _ => None,
        }
    }

    fn equals_constant(&self, condition: ValueId) -> Option<(ValueId, u64)> {
        let Op::Compare {
            relation: Relation::Equal,
            left,
            right,
        } = self.op(condition)?
        else {
            return None;
        };
        Some((left, self.number(right)?))
    }

    fn tested_tag(&self, condition: ValueId) -> Option<BranchTest> {
        let (left, expected) = self.equals_constant(condition)?;
        if self.source.class(left) != Class::fixed(1) {
            return None;
        }
        let order = match expected {
            0 => ArmOrder::Reversed,
            1 => ArmOrder::Same,
            _ => return None,
        };
        Some(BranchTest {
            condition: left,
            order,
        })
    }

    /// Returns a test that decides `condition`, if there is one. For example,
    /// if the arms of a branch yield different constants, then its result shows
    /// which arm was taken.
    fn asks(
        &self,
        source: &Program,
        condition: ValueId,
        tag: Option<BranchTest>,
    ) -> Option<BranchTest> {
        if let Some(tag) = tag
            && let Some(Op::Convert { value }) = self.op(tag.condition)
            && matches!(self.op(value), Some(Op::Compare { .. }))
        {
            return Some(BranchTest {
                condition: value,
                order: tag.order,
            });
        }
        let (left, expected) = self.equals_constant(condition)?;
        if expected == 0
            && let Some(test) = self.rest_test(source, left)
        {
            return Some(test);
        }
        let (
            Op::If {
                condition: test,
                then_region,
                else_region,
            },
            at,
        ) = self.definitions.result(left)?
        else {
            return None;
        };
        let taken = self.branch_returns(source, then_region, at, expected)?;
        let otherwise = self.branch_returns(source, else_region, at, expected)?;
        match (taken, otherwise) {
            (true, false) => Some(BranchTest {
                condition: test,
                order: ArmOrder::Same,
            }),
            (false, true) => Some(BranchTest {
                condition: test,
                order: ArmOrder::Reversed,
            }),
            _ => None,
        }
    }

    /// Returns the test behind `rest == 0`, where `rest` is
    /// `length - min(index, length)`. The comparison that chose the minimum
    /// gives the answer.
    fn rest_test(&self, source: &Program, rest: ValueId) -> Option<BranchTest> {
        let Op::Binary {
            op: Binary::Sub | Binary::Monus,
            left: len,
            right: smaller,
        } = self.op(rest)?
        else {
            return None;
        };
        let Choice { test, yes, no } = self.scalar_choice(source, smaller)?;
        let Op::Compare {
            relation: Relation::Less,
            left: index,
            right: bound,
        } = self.op(test)?
        else {
            return None;
        };
        // Taking low bits never makes a number larger. So the chosen value is
        // at most the index, and the bound is at most the length.
        let answers_smaller = self.is_part(source, yes, index)
            && self.kept_from(source, no) == self.kept_from(source, len);
        (answers_smaller && self.is_part(source, bound, len)).then_some(BranchTest {
            condition: test,
            order: ArmOrder::Reversed,
        })
    }

    /// Returns whether `part` is `whole` or was converted from it. The
    /// conversions may have kept only the low bits.
    fn is_part(&self, source: &Program, mut part: ValueId, whole: ValueId) -> bool {
        let whole = self.kept_from(source, whole);
        loop {
            part = self.kept_from(source, part);
            if part == whole {
                return true;
            }
            let Some(Op::Convert { value }) = self.op(part) else {
                return false;
            };
            part = value;
        }
    }

    /// Follows conversions back from `value` for as long as they keep the
    /// number.
    fn kept_from(&self, source: &Program, mut value: ValueId) -> ValueId {
        while let Some(Op::Convert { value: from }) = self.op(value)
            && self.keeps(source, value)
        {
            value = from;
        }
        value
    }

    /// Returns whether the conversion that wrote `result` keeps the number.
    fn keeps(&self, source: &Program, result: ValueId) -> bool {
        source.fitted.contains(&result)
            || source.class(result) == Class::Natural
            || matches!(self.op(result), Some(Op::Convert { value })
                if source.class(value).fits(source.class(result), source.word()))
    }

    /// Returns whether an arm's result `at` is `expected`, or `None` if that
    /// isn't known. It is known for a constant, and for a value whose class
    /// excludes `expected`.
    fn branch_returns(
        &self,
        source: &Program,
        region: RegionId,
        at: usize,
        expected: u64,
    ) -> Option<bool> {
        let &value = source.yielded(region)?.get(at)?;
        if let Some(number) = self.number(value) {
            return Some(number == expected);
        }
        let facts = source.class(value).facts()?;
        let outside = expected < facts.low || facts.high.is_some_and(|high| expected > high);
        outside.then_some(false)
    }
}

fn within(source: &Program, regions: [RegionId; 2]) -> Vec<ValueId> {
    let mut inside = Vec::new();
    for region in regions {
        inside.extend_from_slice(source.values(source.region(region).params));
        for (_, results) in source.walk_within(region) {
            inside.extend_from_slice(results);
        }
    }
    inside
}

fn high_word(x: u64, y: u64, bits: u16) -> Option<u64> {
    u64::try_from((u128::from(x) * u128::from(y)) >> bits).ok()
}
