//! Recognising what lowering had no way to avoid writing.
//!
//! Lowering answers one question per place. A comparison is asked what value
//! it is, and answers with the tag of a constructor; a match is asked which
//! constructor it has, and asks for the tag. Neither knows it is standing
//! next to the other, so between them a condition becomes a number and the
//! number becomes a condition again. Reading both at once is what this is
//! for, and it is the tier below's last chance before three targets each
//! find the same thing out separately.
//!
//! The same for a constant. A constant is written as narrow as its value
//! needs, since that is what the tier above proved about it, and then read
//! at whatever width the thing reading it holds. Writing it at that width to
//! begin with says the same and asks a target for nothing.
//!
//! And the same for a run of them. Barb combines calls it recognizes as
//! arithmetic, but lowering can still introduce constructor steps and callers
//! can build machine IR directly. Here four steps of one become a step of
//! four regardless of where they came from.
//!
//! And the same for a condition asked twice. Lowering a match on what a
//! branch answered asks the branch's own condition again, and in each arm of
//! the second asking, what the first answered is what its arm on the same
//! side did: a number, or something worked out before either. Read that way,
//! the first branch answers nothing anybody reads.
//!
//! And the same for a difference that stops at nought, asked whether it is
//! nought: that is asking whether one number is no more than another, which
//! is one comparison rather than a subtraction and a test.
//!
//! And the same for a word's arithmetic worked out as a natural. A sum or a
//! product of two sixty-four-bit words taken modulo 2^64, which is what a
//! `U64`'s is, has nowhere narrower than a natural to be worked out before
//! the remainder, as a `U32`'s is worked out at sixty-four bits. But the
//! low bits of a sum or a product are the sum or product of the low bits,
//! so read at sixty-four bits it is worked out there, at a class that
//! wraps, and the natural and its remainder go.
//!
//! And the same for arithmetic on numbers known before the program runs,
//! which legalization writes a great deal of: an offset is a count of words
//! times a word's bytes, plus a header, plus which leaf. Two known numbers
//! are one, and adding nought or multiplying by one is what was there. At a
//! machine word's width that is worked out modulo the word, which only a
//! program whose layout is bound says how wide it is; a class that is a fit
//! requirement is worked out exactly, and left alone where the answer would
//! not fit it.

mod float_sign;
mod guarded;
mod prepend;

mod arithmetic;

use prepend::{Pushed, temporary_pushes};

use rustc_hash::FxHashMap as HashMap;

use num_bigint::BigUint;

use barb::Bounds;
use barb::float::{Float, Format, Operation};

use super::{
    Binary, Builder, Class, Direction, Exit, Offset, Op, Program, Range, RegionId, Relation,
    ShapeId, ValueId, model::wrap, rewrite,
};

/// The fewest bits a machine word has on any target this compiles for.
///
/// A shift by fewer places than that is one every target takes as written. A
/// machine asked to move a value further than it is wide does not answer
/// nought: it takes the distance modulo its own width and answers something
/// else entirely, so a distance this tier cannot vouch for is left as the
/// product or quotient it was.
const WORD_FLOOR: u16 = 16;

/// How deep [`Simplify::low`] looks under a conversion: deeper than any
/// expression a program writes on one line, and shallow enough that a long
/// chain of sums does not recurse without end.
const LOW_DEPTH: u8 = 32;

/// Rebuild `source` with those shapes read as what they mean.
///
/// What stops being read is left where it stands; [`super::prune`] is what
/// takes it away.
#[must_use]
pub(super) fn simplify(source: &Program) -> Program {
    let mut pass = Simplify {
        wrote: Wrote::of(source),
        pushes: temporary_pushes(source),
        steps: vec![None; source.values_count()],
        folded: vec![None; source.values_count()],
        word_bits: source.layout.map(|layout| layout.word_bits),
        uses: source.use_counts(),
        implied: guarded::implied(source),
    };
    rewrite::rebuild(source, &mut pass)
}

struct Simplify {
    wrote: Wrote,
    pushes: HashMap<ValueId, Pushed>,
    /// What each old value is a fixed step past, once anything has been
    /// found to be a step past anything. Written as the walk goes, since
    /// what a step is past is whatever the walk has already written.
    steps: Vec<Option<Step>>,
    /// What each old value comes to where it was worked out here from
    /// numbers known before the program runs.
    folded: Vec<Option<u64>>,
    /// How wide a machine word is, where the program says.
    word_bits: Option<u16>,
    /// How many instructions and exits read each old value.
    uses: Vec<usize>,
    /// What each comparison comes to, and which differences stopping at
    /// nought never stop, where a branch above them says: see [`guarded`].
    implied: guarded::Guarded,
}

/// A value reached by adding a known number to another value, all at one
/// width. The width is part of it: a step taken wider than the one before
/// asserts something the narrower one did not.
///
/// The width and not the class. Two steps of a run are held at what each
/// can be, which differs along the run even where the room they need does
/// not, and what a step asserts is the room.
#[derive(Clone, Copy)]
struct Step {
    from: ValueId,
    by: u64,
    width: Option<u16>,
}

impl rewrite::Pass for Simplify {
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
        if let Op::Binary { op, left, right } = op
            && self.folding(rebuild, b, op, [left, right], results[0])
        {
            return true;
        }
        if let Op::Binary {
            op: Binary::Monus,
            left,
            right,
        } = op
            && self.implied.never_stops[results[0].index()]
        {
            // Worked out as wide as what it reads, then held as the
            // difference was: the two are the same number.
            let class = rebuild.source().class(results[0]);
            let (left, right) = (rebuild.value(left), rebuild.value(right));
            let bounded = if b.class(left).fits(class) && b.class(right).fits(class) {
                b.binary_at(class, Binary::Sub, left, right)
            } else {
                let wide = super::arithmetic::widest(b.class(left), b.class(right));
                let bounded = b.binary_at(wide, Binary::Sub, left, right);
                b.convert(class, bounded)
            };
            rebuild.stands_for(results[0], bounded);
            return true;
        }
        if let Op::Compare { .. } = op
            && let Some(result) = self.implied.branch_returns[results[0].index()]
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
                // Doubling has the same exact result before rounding, including
                // the sign of zero. The scalar add needs only one input register.
                let add = Float {
                    operation: Operation::Add,
                    ..float
                };
                let value = rebuild.value(value);
                rebuild.stands_for(results[0], b.float(add, &[value, value]));
                true
            }
            Op::BufferPrepend { operands, shape } => {
                self.prepend_elements(rebuild, b, operands, shape, results)
            }
            Op::CellField { cell, index, shape } => {
                let Some((
                    Op::Cell {
                        fields,
                        shape: created,
                        ..
                    },
                    _,
                    _,
                )) = self.wrote.0[cell.index()]
                else {
                    return false;
                };
                if shape != created {
                    return false;
                }
                let index = usize::try_from(index).expect("a validated field index");
                let field = rebuild.source().values(fields)[index];
                let bounded = rebuild.value(field);
                if !b.class(bounded).fits(rebuild.source().class(results[0])) {
                    return false;
                }
                // The field is already evaluated, even if constructing the
                // temporary cell was its only other use. Pruning the cell
                // must not prune an effect that produced one of its fields.
                rebuild.stands_for(results[0], bounded);
                true
            }
            Op::CellTag { cell } => {
                let Some((Op::Cell { tag, .. }, _, _)) = self.wrote.0[cell.index()] else {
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
            } => self
                .displaced(rebuild, b, address, offset)
                .is_some_and(|(address, offset)| {
                    let class = rebuild.source().class(results[0]);
                    rebuild.stands_for(results[0], b.load_as(width, address, offset, class));
                    true
                }),
            Op::Store {
                width,
                address,
                offset,
                value,
            } => self
                .displaced(rebuild, b, address, offset)
                .is_some_and(|(address, offset)| {
                    b.store(width, address, offset, rebuild.value(value));
                    true
                }),
            Op::Convert { value } => {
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
                // A value added to itself is that value moved up one place,
                // whatever it is. Anything else may be a step, and a run of
                // steps folds into one where a shift would end it.
                (left == right && shifting(rebuild, b, Direction::Up, left, 1, results[0]))
                    || self.folded_past(rebuild, b, (left, right), results[0])
                    || self.folded_past(rebuild, b, (right, left), results[0])
                    || self.stepping(rebuild, b, left, right, results[0])
                    || self.regrouped(rebuild, b, (left, right), results[0])
                    || self.regrouped(rebuild, b, (right, left), results[0])
            }
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } => self.complemented(rebuild, b, left, right, results[0]),
            Op::Binary {
                op: Binary::Mul,
                left,
                right,
            } => {
                self.places(right)
                    .is_some_and(|by| shifting(rebuild, b, Direction::Up, left, by, results[0]))
                    || self.moved(rebuild, b, (Binary::ShiftUp, left, right), results[0])
                    || self.moved(rebuild, b, (Binary::ShiftUp, right, left), results[0])
            }
            Op::Binary {
                op: Binary::Div,
                left,
                right,
            } => {
                self.places(right)
                    .is_some_and(|by| shifting(rebuild, b, Direction::Down, left, by, results[0]))
                    || self.moved(rebuild, b, (Binary::ShiftDown, left, right), results[0])
            }
            Op::Binary {
                op: Binary::Mod,
                left,
                right,
            } => {
                self.kept(rebuild.source(), right)
                    .is_some_and(|bits| Self::remainder(rebuild, b, left, bits, results[0]))
                    || self.below_moved(rebuild, b, left, right, results[0])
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
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.taken(rebuild, b, condition, [then_region, else_region], results)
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
                let Some(float_sign::Difference {
                    format,
                    left: a,
                    right: c,
                }) = self
                    .wrote
                    .nonnegative_difference(rebuild.source(), left, right)
                else {
                    return false;
                };
                let bounded = b.compare(
                    Relation::FloatNotAbove(format),
                    rebuild.value(c),
                    rebuild.value(a),
                );
                rebuild.stands_for(results[0], bounded);
                true
            }
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } => {
                self.natural_at_most(rebuild, b, (left, right), results[0])
                    || self.at_most(rebuild, b, left, right, results[0])
            }
            _ => false,
        }
    }
}

/// A product or quotient by a power of two, and a value added to itself,
/// written as the shift each of them is.
///
/// Every target has an instruction for this and none has one for the
/// product, so leaving it a product is asking three backends for a loop
/// where one instruction does. The answer is the same and so is the
/// class: a shift neither widens nor narrows, and what it may come to is
/// the fit requirement the product already carried.
///
/// Only over a value the machine holds. An arbitrary-precision natural
/// has no width to move within, and its products go to the helpers.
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

impl Simplify {
    /// A step past a step is one step.
    ///
    /// Every one of them is still written, since something may read a value
    /// part way along the run. What nothing reads goes when the leftovers
    /// do.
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
        // The number it steps by can be nothing else, and saying so is what
        // keeps a constant from taking the range of whatever it stands
        // beside. Anything reading it has room, the run having been checked
        // to fit the width the step is taken at.
        let by = b.constant(Class::Bounded(Bounds::at(step.by)), step.by);
        let from = rebuild.value(step.from);
        rebuild.stands_for(result, b.binary_at(class, Binary::Add, from, by));
        true
    }

    /// A branch asking which constructor a comparison answered is the
    /// comparison, with its arms in whichever order the tags say; and one
    /// on a condition an earlier branch took reads what that one answered.
    fn branching(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        // Whether nothing is left of a difference read only here is
        // whether the one taken away is not below the other: the branch
        // asks that, the arms the other way round, and the comparison is
        // all its condition is.
        if let Some((value, bound)) = self.left_nothing(rebuild.source(), condition) {
            let below = b.compare(Relation::Less, rebuild.value(bound), rebuild.value(value));
            let fresh = rebuild.if_(b, below, results, arms[1], arms[0], self);
            for (&was, now) in results.iter().zip(fresh) {
                rebuild.stands_for(was, now);
            }
            return true;
        }
        let Some(BranchTest {
            condition: test,
            order,
        }) = self.wrote.asks(rebuild.source(), condition)
        else {
            return self.threading(rebuild, b, condition, arms, results);
        };
        let [then_region, else_region] = match order {
            ArmOrder::Same => arms,
            ArmOrder::Reversed => [arms[1], arms[0]],
        };
        if self.threading(rebuild, b, test, [then_region, else_region], results) {
            return true;
        }
        let test = rebuild.value(test);
        let fresh = rebuild.if_(b, test, results, then_region, else_region, self);
        for (&was, now) in results.iter().zip(fresh) {
            rebuild.stands_for(was, now);
        }
        true
    }

    /// A branch on a condition an earlier branch took: in each arm, what the
    /// earlier one answered is what its arm on the same side answered,
    /// where that is a number or something worked out before it, so the
    /// earlier one need not be asked.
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

    /// Where an addition of a known number leaves off, counting the run it
    /// continues. Nothing is answered for an addition of something worked
    /// out, or for one whose run would not fit the width it is taken at.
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
            // The first step of a run, which is written as it stands and is
            // only worth knowing because of what may come after it.
            _ => Step {
                from: left,
                by,
                width,
            },
        };
        // A run wider than the width it is taken at is not the same run.
        (wrap(class, bounded.by) == bounded.by).then_some(bounded)
    }
}

/// What an earlier branch's arm answered, as a later one on the same
/// condition can name it: a number, or a value worked out before it.
#[derive(Clone, Copy)]
enum BranchValue {
    Number(u64, Class),
    Before(ValueId),
}

/// A branch's arms, then and else, and its results.
#[derive(Clone)]
struct Branch<T> {
    regions: [RegionId; 2],
    results: T,
}

enum ArmOrder {
    Same,
    Reversed,
}

struct BranchTest {
    condition: ValueId,
    order: ArmOrder,
}

/// What wrote each value, and which of its results the value is, which is
/// what lets one instruction be read together with the ones it reads.
struct Wrote(
    Vec<Option<(Op, Class, usize)>>,
    Vec<Vec<Branch<Vec<ValueId>>>>,
);

impl Wrote {
    fn of(source: &Program) -> Self {
        let mut bounded = vec![None; source.values_count()];
        let mut branches = vec![Vec::new(); source.values_count()];
        for function in source.functions() {
            let Some(body) = function.body() else {
                continue;
            };
            for (op, results) in every(source, body) {
                if let Op::If {
                    condition,
                    then_region,
                    else_region,
                } = op
                    && !results.is_empty()
                {
                    branches[condition.index()].push(Branch {
                        regions: [then_region, else_region],
                        results: results.clone(),
                    });
                }
                for (at, value) in results.into_iter().enumerate() {
                    bounded[value.index()] = Some((op, source.class(value), at));
                }
            }
        }
        Self(bounded, branches)
    }

    /// Every branch answering something on `condition`.
    fn branches_for(&self, condition: ValueId) -> Vec<Branch<&[ValueId]>> {
        self.1[condition.index()]
            .iter()
            .map(|branch| Branch {
                regions: branch.regions,
                results: branch.results.as_slice(),
            })
            .collect()
    }

    /// For each arm of a branch on `condition`, which results of an earlier
    /// branch on it stand for what there.
    fn sides(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        condition: ValueId,
    ) -> [Vec<(ValueId, BranchValue)>; 2] {
        let source = rebuild.source();
        let mut sides: [Vec<(ValueId, BranchValue)>; 2] = [Vec::new(), Vec::new()];
        for Branch { regions, results } in self.branches_for(condition) {
            // One not yet written is not before this one.
            if results.iter().all(|&was| rebuild.standing(was).is_none()) {
                continue;
            }
            let inside = within(source, regions);
            for (side, bounded) in sides.iter_mut().enumerate() {
                let yielded = source.outgoing(regions[side]);
                for (&was, &value) in results.iter().zip(yielded) {
                    // What stands for the result must be something the
                    // result could be: an arm the tier above found is never
                    // taken may answer anything.
                    let class = source.class(was);
                    if !source.class(value).fits(class) {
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

    /// The number a value is, where a constant wrote it. A natural is held
    /// in the data pool rather than as a number here, and says nothing.
    fn number(&self, value: ValueId) -> Option<u64> {
        let (op, class, _) = self.0[value.index()]?;
        match op {
            Op::Constant { value } if matches!(class, Class::Word | Class::Bounded(_)) => {
                Some(value)
            }
            _ => None,
        }
    }

    /// Whether a condition only asks which arm an earlier branch took, by
    /// asking whether one of its results is a number one arm answers and
    /// the other cannot: if so, that branch's own condition and whether the
    /// answer runs the arms the other way round.
    fn asks(&self, source: &Program, condition: ValueId) -> Option<BranchTest> {
        let Op::Compare {
            relation: Relation::Equal,
            left,
            right,
        } = self.0[condition.index()]?.0
        else {
            return None;
        };
        let expected = self.number(right)?;
        let (
            Op::If {
                condition: test,
                then_region,
                else_region,
            },
            _,
            at,
        ) = self.0[left.index()]?
        else {
            return None;
        };
        let taken = self.branch_returns(source, then_region, at, expected)?;
        let otherwise = self.branch_returns(source, else_region, at, expected)?;
        // Nothing is decided where both arms answer alike.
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

    /// Whether an arm's result `at` is `expected`, where that is known: a
    /// constant says, and so does a value that cannot be it.
    fn branch_returns(
        &self,
        source: &Program,
        region: RegionId,
        at: usize,
        expected: u64,
    ) -> Option<bool> {
        let terminator = source.region(region).terminator?;
        if terminator.exit != Exit::Yield {
            return None;
        }
        let &value = source.values(terminator.values).get(at)?;
        if let Some(number) = self.number(value) {
            return Some(number == expected);
        }
        let facts = source.class(value).facts()?;
        let outside = expected < facts.low || facts.high.is_some_and(|high| expected > high);
        outside.then_some(false)
    }
}

/// Every value written within a branch's arms.
fn within(source: &Program, regions: [RegionId; 2]) -> Vec<ValueId> {
    regions
        .iter()
        .flat_map(|&region| {
            let params = source.values(source.region(region).params).to_vec();
            every(source, region)
                .into_iter()
                .flat_map(|(_, results)| results)
                .chain(params)
        })
        .collect()
}

/// Every instruction under a region, each with what it writes.
fn every(source: &Program, region: RegionId) -> Vec<(Op, Vec<ValueId>)> {
    let mut bounded = Vec::new();
    let mut stack = vec![region];
    while let Some(region) = stack.pop() {
        for (op, results) in source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => stack.extend([then_region, else_region]),
                Op::Loop { body, .. } => stack.push(body),
                _ => {}
            }
            bounded.push((*op, results.to_vec()));
        }
    }
    bounded
}

/// The high word of `x * y` on a word of `bits`.
fn high_word(x: u64, y: u64, bits: u16) -> Option<u64> {
    u64::try_from((u128::from(x) * u128::from(y)) >> bits).ok()
}
