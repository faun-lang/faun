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
                let Some((format, a, c)) =
                    self.wrote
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
    /// A number known before the program runs, converted: the number the
    /// conversion keeps, known for whatever reads it, and written as a
    /// constant where it is read as a word.
    ///
    /// A handle is converted to an address and back as legalization takes
    /// a natural apart, so a small natural written as a constant is known
    /// through both, and asking whether it names an object is answered.
    fn converted(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        let Some(number) = self.number(value) else {
            return false;
        };
        // A number is followed to a word only from an address: the handle
        // a natural constant is, read back as the word it is to ask what
        // it holds. Any other number read as a word stays the conversion
        // it was, as it was before this was written.
        if class == Class::Word && rebuild.source().class(value) != Class::Address {
            return false;
        }
        let kept = match class {
            Class::Bounded(_) => wrap(class, number),
            Class::Word | Class::Address => match self.word_bits {
                Some(bits) if bits < 64 => number & ((1 << bits) - 1),
                Some(_) => number,
                None => return false,
            },
            Class::Cell | Class::Buffer | Class::Natural => return false,
        };
        if let Some(facts) = class.facts()
            && (kept < facts.low || facts.high.is_some_and(|high| kept > high))
        {
            return false;
        }
        self.folded[result.index()] = Some(kept);
        if class != Class::Word {
            return false;
        }
        rebuild.stands_for(result, b.constant(class, kept));
        true
    }

    /// A number known before the program runs, moved some places: the
    /// number it comes to, where it is one the class holds.
    fn shifted(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        direction: Direction,
        value: ValueId,
        by: u16,
        result: ValueId,
    ) -> bool {
        let class = rebuild.source().class(result);
        let Some(number) = self.number(value) else {
            return false;
        };
        // At a word, or a class as wide, the bits moved past its top are
        // gone; anything narrower has to hold what it comes to.
        let moved = match direction {
            Direction::Up => number.checked_shl(u32::from(by)).unwrap_or(0),
            Direction::Down => number.checked_shr(u32::from(by)).unwrap_or(0),
        };
        let shifted = match class {
            Class::Word => match self.word_bits {
                Some(bits) if bits < 64 => moved & ((1 << bits) - 1),
                Some(_) => moved,
                None => return false,
            },
            Class::Bounded(_) if class.wraps() => moved,
            Class::Bounded(_) => {
                let op = match direction {
                    Direction::Up => Binary::ShiftUp,
                    Direction::Down => Binary::ShiftDown,
                };
                let Some(result) = self.calculated(op, number, u64::from(by), class) else {
                    return false;
                };
                result
            }
            _ => return false,
        };
        if let Some(facts) = class.facts()
            && (shifted < facts.low || facts.high.is_some_and(|high| shifted > high))
        {
            return false;
        }
        self.folded[result.index()] = Some(shifted);
        rebuild.stands_for(result, b.constant(class, shifted));
        true
    }

    /// What `value` was moved up from, and by how many places, where it
    /// was moved up at a word and read back, as a word or the address an
    /// immediate natural is, with nothing else done to it.
    fn moved_up(&self, source: &Program, mut value: ValueId) -> Option<(ValueId, u16)> {
        let word = |class: Class| matches!(class, Class::Word | Class::Address);
        loop {
            match self.wrote.0[value.index()]? {
                (Op::Convert { value: from }, class, _)
                    if word(class) && word(source.class(from)) =>
                {
                    value = from;
                }
                (
                    Op::Shift {
                        direction: Direction::Up,
                        value: from,
                        by,
                    },
                    Class::Word,
                    _,
                ) => return Some((from, by)),
                _ => return None,
            }
        }
    }

    /// The low bits of a value moved up some places are nought: kept to no
    /// more bits than it was moved, it is nought, as an immediate natural's
    /// tag is. Said of the conversion, which is left where it stands, so
    /// that what asks of it is answered.
    fn cleared(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        let Some(bits) = class.width() else {
            return false;
        };
        if class.wraps() || class.facts().is_none_or(|facts| facts.low > 0) {
            return false;
        }
        let Some((_, by)) = self.moved_up(rebuild.source(), value) else {
            return false;
        };
        if bits <= by {
            self.folded[result.index()] = Some(0);
        }
        false
    }

    /// A value moved up some places at a word and down as many is what it
    /// was, where it had room at the top for them: an immediate natural's
    /// number, made one and read back.
    fn unshifted(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        by: u16,
        result: ValueId,
    ) -> bool {
        let (Some(word_bits), class) = (self.word_bits, rebuild.source().class(result)) else {
            return false;
        };
        let Some((from, moved)) = self.moved_up(rebuild.source(), value) else {
            return false;
        };
        let bounded = rebuild.value(from);
        let room = b
            .class(bounded)
            .width()
            .is_some_and(|bits| bits + by <= word_bits);
        if moved != by || !room || !b.class(bounded).fits(class) {
            return false;
        }
        rebuild.stands_for(result, bounded);
        true
    }

    /// A branch on a condition known before the program runs is the arm it
    /// takes, written where the branch was, where that arm yields: what it
    /// yields is what the branch answered.
    fn taken(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> bool {
        let Some(number) = self.number(condition) else {
            return false;
        };
        let source = rebuild.source();
        let arm = arms[usize::from(number == 0)];
        let region = source.region(arm);
        let Some(terminator) = region.terminator else {
            return false;
        };
        if terminator.exit != Exit::Yield || !source.values(region.params).is_empty() {
            return false;
        }
        let yielded = source.values(terminator.values);
        if yielded.len() != results.len()
            || yielded
                .iter()
                .zip(results)
                .any(|(&value, &result)| !source.class(value).fits(source.class(result)))
        {
            return false;
        }
        for (op, written) in source.walk(arm) {
            if !rewrite::Pass::op(self, rebuild, b, *op, written) {
                rebuild.copy(b, *op, written, self);
            }
        }
        for (&result, &value) in results.iter().zip(yielded) {
            rebuild.stands_for(result, rebuild.value(value));
            self.folded[result.index()] = self.number(value);
        }
        true
    }

    /// A conversion that takes nothing off, and a constant read at another
    /// width.
    ///
    /// A value already narrow enough is read where it stands. One that is
    /// not, and is a number known before the program runs, is written at the
    /// width it is read at -- where that width is one this tier knows, which
    /// a machine word's is not.
    fn widened(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        // A value already narrow enough is read as it stands: what it can
        // be, the wider class admits, so nothing happens in between. What it
        // is held at is asked of the program being written, since a rule
        // before this one may have made it narrower than it was.
        let bounded = rebuild.value(value);
        if b.class(bounded).fits(class) {
            rebuild.stands_for(result, bounded);
            return true;
        }
        let Some(number) = self.number(value) else {
            return false;
        };
        if !matches!(class, Class::Bounded(_)) {
            return false;
        }
        rebuild.stands_for(result, b.constant(class, wrap(class, number)));
        true
    }

    /// Every bit of a sixty-four-bit word less `x`, where `x` is held in the
    /// word, is `x` with every bit flipped: an exclusive or, which takes no
    /// borrow from one digit to the next where a target holds the word in
    /// several, as a 16-bit or 32-bit one does. The ones go first, so a
    /// machine flipping in place flips them rather than `x`, which may
    /// still be read.
    fn complemented(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let in_word = class.facts().and_then(|facts| facts.high) == Some(u64::MAX);
        if !in_word || self.number(left) != Some(u64::MAX) || !self.no_less(source, left, right) {
            return false;
        }
        let flipped = b.binary_at(
            class,
            Binary::Xor,
            rebuild.value(left),
            rebuild.value(right),
        );
        rebuild.stands_for(result, flipped);
        true
    }

    /// A number added to a difference from a number, in a sixty-four-bit
    /// word, is the difference from their sum: `(c - x) + k` is
    /// `(c + k) - x`, the sum taken in the word. The difference is one that
    /// never borrows: a word's, a monus whose left is at least the most its
    /// right can be, or every bit flipped, which is every bit less it. So `!x + 1`, every bit less `x` and one more, is
    /// `0 - x`, the negation the word holds, with nothing written for it.
    fn folded_past(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (difference, added): (ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        let class = source.class(result);
        let in_word = |class: Class| class.facts().and_then(|facts| facts.high) == Some(u64::MAX);
        let Some(k) = self.number(added) else {
            return false;
        };
        let Some((Op::Binary { op, left, right }, bounded, _)) = self.wrote.0[difference.index()]
        else {
            return false;
        };
        let (left, right) = match op {
            // Every bit flipped is every bit less the word.
            Binary::Xor if self.number(right) == Some(u64::MAX) => (right, left),
            _ => (left, right),
        };
        let never_borrows = match op {
            Binary::Sub => in_word(bounded),
            Binary::Monus => self.no_less(source, left, right),
            Binary::Xor => in_word(bounded) && self.number(left) == Some(u64::MAX),
            _ => false,
        };
        let Some(c) = self.number(left) else {
            return false;
        };
        if !in_word(class) || !never_borrows {
            return false;
        }
        let from = b.constant(class, c.wrapping_add(k));
        let folded = b.binary_at(class, Binary::Sub, from, rebuild.value(right));
        rebuild.stands_for(result, folded);
        true
    }

    /// `value ∸ bound == 0`, for a bound known before the program runs, as
    /// `value < bound + 1`: where the value could be that next number, so
    /// that it is held at least as wide as the number it is compared with.
    /// For a bound worked out as the program runs, see [`Self::not_below`].
    fn at_most(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        right: ValueId,
        result: ValueId,
    ) -> bool {
        if self.number(right) != Some(0) {
            return false;
        }
        let Some((
            Op::Binary {
                op: Binary::Monus,
                left: value,
                right: bound,
            },
            _,
            _,
        )) = self.wrote.0[left.index()]
        else {
            return false;
        };
        let Some(next) = self.number(bound).and_then(|bound| bound.checked_add(1)) else {
            return self.not_below(rebuild, b, (value, bound), (left, result));
        };
        let reaches = match rebuild.source().class(value) {
            Class::Word => self
                .word_bits
                .is_some_and(|bits| bits >= 64 || next >> bits == 0),
            class => class
                .facts()
                .and_then(|facts| facts.high)
                .is_some_and(|high| next <= high),
        };
        if !reaches {
            return false;
        }
        let next = b.constant(
            Class::Bounded(Bounds {
                low: next,
                high: Some(next),
            }),
            next,
        );
        let less = b.compare(Relation::Less, rebuild.value(value), next);
        rebuild.stands_for(result, less);
        true
    }

    /// The value and bound of `value ∸ bound == 0`, where that is
    /// `condition`, nothing else reads it or the difference, and both are
    /// words.
    fn left_nothing(&self, source: &Program, condition: ValueId) -> Option<(ValueId, ValueId)> {
        let (
            Op::Compare {
                relation: Relation::Equal,
                left: difference,
                right,
            },
            _,
            _,
        ) = self.wrote.0[condition.index()]?
        else {
            return None;
        };
        let (
            Op::Binary {
                op: Binary::Monus,
                left: value,
                right: bound,
            },
            _,
            _,
        ) = self.wrote.0[difference.index()]?
        else {
            return None;
        };
        let in_a_word = |at: ValueId| match source.class(at) {
            Class::Word => true,
            class => class.facts().is_some_and(|facts| facts.high.is_some()),
        };
        (self.number(right) == Some(0)
            && self.uses[condition.index()] == 1
            && self.uses[difference.index()] == 1
            && in_a_word(value)
            && in_a_word(bound))
        .then_some((value, bound))
    }

    /// `value ∸ bound == 0` for a bound worked out as the program runs, both
    /// words: `bound < value` not holding. Only where nothing else reads the
    /// difference, which then goes, so that one comparison stands for a
    /// subtraction and a test rather than beside them.
    fn not_below(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (value, bound): (ValueId, ValueId),
        (difference, result): (ValueId, ValueId),
    ) -> bool {
        let in_a_word = |at: ValueId| match rebuild.source().class(at) {
            Class::Word => true,
            class => class.facts().is_some_and(|facts| facts.high.is_some()),
        };
        if self.uses[difference.index()] != 1 || !in_a_word(value) || !in_a_word(bound) {
            return false;
        }
        let below = b.compare(Relation::Less, rebuild.value(bound), rebuild.value(value));
        let zero = b.constant(Class::Bounded(Bounds::at(0)), 0);
        let no_more = b.compare(Relation::Equal, below, zero);
        rebuild.stands_for(result, no_more);
        true
    }

    /// How many places a value multiplies or divides by, where it is a power
    /// of two known before the program runs.
    fn places(&self, value: ValueId) -> Option<u32> {
        let number = self.number(value)?;
        number.is_power_of_two().then(|| number.trailing_zeros())
    }

    /// The number an old value is, where a constant wrote it, it was
    /// worked out here from ones, or it is one of those held wider: a
    /// number is the same number at any class it fits.
    fn number(&self, value: ValueId) -> Option<u64> {
        self.wrote
            .number(value)
            .or_else(|| self.folded[value.index()])
            .or_else(|| {
                let (Op::Convert { value: from }, class, _) = self.wrote.0[value.index()]? else {
                    return None;
                };
                let number = self
                    .wrote
                    .number(from)
                    .or_else(|| self.folded[from.index()])?;
                let fits = match class {
                    Class::Word => true,
                    Class::Bounded(facts) => {
                        number >= facts.low && facts.high.is_none_or(|high| number <= high)
                    }
                    _ => false,
                };
                fits.then_some(number)
            })
    }

    /// `value - bound == 0` for a natural and a bound known before the
    /// program runs: a natural's difference stops at nought too, and a
    /// natural reaches every number, so it is nought exactly where the value
    /// is below the bound and one. A pattern `Succ(Succ(_))` asks this of
    /// what the first `Succ` took apart.
    fn natural_at_most(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (left, right): (ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let Some((
            Op::Binary {
                op: Binary::Sub,
                left: value,
                right: bound,
            },
            Class::Natural,
            _,
        )) = self.wrote.0[left.index()]
        else {
            return false;
        };
        let next = self
            .natural_number(bound)
            .and_then(|bound| bound.checked_add(1));
        let (Some(next), Some(0)) = (next, self.natural_number(right)) else {
            return false;
        };
        let next = b.constant(Class::Natural, next);
        let less = b.compare(Relation::Less, rebuild.value(value), next);
        rebuild.stands_for(result, less);
        true
    }

    /// The number a natural known before the program runs is: one written
    /// as a natural, or a word's number made one.
    fn natural_number(&self, value: ValueId) -> Option<u64> {
        match self.wrote.0[value.index()]? {
            (Op::Constant { value }, Class::Natural, _) => Some(value),
            (Op::Convert { value: from }, Class::Natural, _) => self.number(from),
            _ => None,
        }
    }

    /// An address a known number past another, as that other and an offset
    /// the number further on: `x + (c + y)` read at `k` is `x + y` read at
    /// `k + c`, and `c + y` is `y` read there. A machine reads the number
    /// as part of the address rather than adding it first. Only a sum
    /// nothing else reads is taken apart, so nothing is worked out twice,
    /// only once the word's width is known, since an address wraps at it,
    /// and only for a small number forward.
    fn displaced(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        address: ValueId,
        offset: Offset,
    ) -> Option<(ValueId, Offset)> {
        let Offset::Bytes(at) = offset else {
            return None;
        };
        self.word_bits?;
        let (Op::Convert { value: sum }, Class::Address, _) = self.wrote.0[address.index()]? else {
            return None;
        };
        if self.uses[address.index()] != 1 || self.uses[sum.index()] != 1 {
            return None;
        }
        let (rest, index, by) = self.known_term(sum)?;
        // A small number forward, so it is the same number on every word
        // and no target reads an offset back from where it starts.
        if at < 0 || by >= 1 << 14 {
            return None;
        }
        let at = at.checked_add(i32::try_from(by).ok()?)?;
        let index = rebuild.value(index);
        let base = rest.map_or(index, |rest| {
            b.binary(Binary::Add, rebuild.value(rest), index)
        });
        let base = if b.class(base) == Class::Address {
            base
        } else {
            b.convert(Class::Address, base)
        };
        Some((base, Offset::Bytes(at)))
    }

    /// A word sum as what else it adds, the rest of an inner sum, and the
    /// known number in that: `c + y` is nothing else, `y` and `c`, and
    /// `x + (c + y)`, with an inner sum nothing else reads, is `x`, `y`
    /// and `c`.
    fn known_term(&self, sum: ValueId) -> Option<(Option<ValueId>, ValueId, u64)> {
        let (left, right) = self.word_sum(sum)?;
        if let Some(by) = self.number(left) {
            return Some((None, right, by));
        }
        if let Some(by) = self.number(right) {
            return Some((None, left, by));
        }
        let (rest, inner) = [(left, right), (right, left)]
            .into_iter()
            .find(|&(_, inner)| self.word_sum(inner).is_some() && self.uses[inner.index()] == 1)?;
        let (first, second) = self.word_sum(inner)?;
        match (self.number(first), self.number(second)) {
            (Some(by), _) => Some((Some(rest), second, by)),
            (_, Some(by)) => Some((Some(rest), first, by)),
            _ => None,
        }
    }

    /// The operands of a word sum, which wraps at the word.
    fn word_sum(&self, value: ValueId) -> Option<(ValueId, ValueId)> {
        match self.wrote.0[value.index()]? {
            (
                Op::Binary {
                    op: Binary::Add,
                    left,
                    right,
                },
                Class::Word,
                _,
            ) => Some((left, right)),
            _ => None,
        }
    }

    /// Arithmetic whose answer is known, or is one of its operands.
    fn folding(
        &mut self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        op: Binary,
        [left, right]: [ValueId; 2],
        result: ValueId,
    ) -> bool {
        let class = rebuild.source().class(result);
        if !matches!(class, Class::Word | Class::Bounded(_)) {
            return false;
        }
        let (x, y) = (self.number(left), self.number(right));
        if let (Some(x), Some(y)) = (x, y)
            && let Some(value) = self.calculated(op, x, y, class)
        {
            self.folded[result.index()] = Some(value);
            rebuild.stands_for(result, b.constant(class, value));
            return true;
        }
        // What was there already, where it fits where it is read.
        let same = match (op, x, y) {
            (Binary::Add | Binary::Sub | Binary::Monus | Binary::Or | Binary::Xor, _, Some(0))
            | (Binary::Mul | Binary::Div, _, Some(1)) => Some(left),
            (Binary::Add | Binary::Or | Binary::Xor, Some(0), _) | (Binary::Mul, Some(1), _) => {
                Some(right)
            }
            _ => None,
        };
        if let Some(same) = same {
            let bounded = rebuild.value(same);
            if b.class(bounded).fits(class) {
                rebuild.stands_for(result, bounded);
                return true;
            }
        }
        if matches!(op, Binary::Mul | Binary::And) && (x == Some(0) || y == Some(0)) {
            self.folded[result.index()] = Some(0);
            rebuild.stands_for(result, b.constant(class, 0));
            return true;
        }
        false
    }

    /// What `op` answers for two known numbers at `class`: modulo a word
    /// where the class is one and the program says how wide, and exactly
    /// where the class is a fit requirement the answer meets.
    fn calculated(&self, op: Binary, x: u64, y: u64, class: Class) -> Option<u64> {
        let result = match class {
            Class::Word => {
                let bits = self.word_bits?;
                let result = match op {
                    Binary::Add => x.wrapping_add(y),
                    Binary::Sub => x.wrapping_sub(y),
                    Binary::Monus => x.saturating_sub(y),
                    Binary::Mul => x.wrapping_mul(y),
                    Binary::MulHigh => high_word(x, y, bits)?,
                    Binary::Div => x.checked_div(y).unwrap_or(0),
                    Binary::Mod => x.checked_rem(y).unwrap_or(x),
                    Binary::And => x & y,
                    Binary::Or => x | y,
                    Binary::Xor => x ^ y,
                    Binary::ShiftUp | Binary::ShiftDown => return None,
                };
                return Some(if bits >= 64 {
                    result
                } else {
                    result & ((1 << bits) - 1)
                });
            }
            _ => match op {
                Binary::Add => x.checked_add(y)?,
                Binary::Sub => x.checked_sub(y)?,
                Binary::Monus => x.saturating_sub(y),
                Binary::Mul => x.checked_mul(y)?,
                Binary::MulHigh => return None,
                Binary::Div => x.checked_div(y).unwrap_or(0),
                Binary::Mod => x.checked_rem(y).unwrap_or(x),
                Binary::And => x & y,
                Binary::Or => x | y,
                Binary::Xor => x ^ y,
                Binary::ShiftUp => x
                    .checked_shl(u32::try_from(y).ok()?)
                    .filter(|m| m >> y == x)?,
                Binary::ShiftDown => x.checked_shr(u32::try_from(y).ok()?).unwrap_or(0),
            },
        };
        (wrap(class, result) == result).then_some(result)
    }

    /// A product or quotient by one moved up some places, which is its
    /// value moved that many places: where `power` was written as one
    /// moved up, `value` moved up or down by as many.
    fn moved(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (op, value, power): (Binary, ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let Some((
            Op::Binary {
                op: Binary::ShiftUp,
                left,
                right,
            },
            ..,
        )) = self.wrote.0[power.index()]
        else {
            return false;
        };
        let class = rebuild.source().class(result);
        let by = rebuild.value(right);
        // A distance is a count of places, of whatever class: shifting
        // reads it at a width a target moves by.
        if !self.one(left) {
            return false;
        }
        // A product at a class that wraps may lose its top bits, which a
        // shift by a worked-out distance may not.
        if op == Binary::ShiftUp && class.wraps() {
            return false;
        }
        let moved = if op == Binary::ShiftDown {
            let (x, work) = self.dividend(rebuild, value, class);
            let moved = b.binary_at(work, op, x, by);
            if work == class {
                moved
            } else {
                b.convert(class, moved)
            }
        } else {
            b.binary_at(class, op, rebuild.value(value), by)
        };
        rebuild.stands_for(result, moved);
        true
    }

    /// A natural sum `(x + p) + q` where `p` and `q` are numbers a word
    /// holds, widened, and nothing else reads `x + p`: `x + (p + q)`, the two
    /// small ones added in the word and widened once, so one natural sum is
    /// worked out rather than two, and what is added in is held in its word.
    fn regrouped(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        (sum, q): (ValueId, ValueId),
        result: ValueId,
    ) -> bool {
        let source = rebuild.source();
        if source.class(result) != Class::Natural || self.uses[sum.index()] != 1 {
            return false;
        }
        let Some(((x, p), q)) = self
            .natural_and_small(source, sum)
            .zip(self.widened_word(source, q))
        else {
            return false;
        };
        let high = |value: ValueId| source.class(value).facts().and_then(|facts| facts.high);
        let Some(most) = high(p).zip(high(q)).and_then(|(p, q)| p.checked_add(q)) else {
            return false;
        };
        if most >= 1 << 62 {
            return false;
        }
        let bounded = Class::Bounded(Bounds {
            low: 0,
            high: Some(most),
        });
        let (p, q) = (rebuild.value(p), rebuild.value(q));
        let p = if b.class(p) == bounded {
            p
        } else {
            b.convert(bounded, p)
        };
        let q = if b.class(q) == bounded {
            q
        } else {
            b.convert(bounded, q)
        };
        let small = b.binary_at(bounded, Binary::Add, p, q);
        let small = b.convert(Class::Natural, small);
        let total = b.binary_at(Class::Natural, Binary::Add, rebuild.value(x), small);
        rebuild.stands_for(result, total);
        true
    }

    /// Of a natural sum, the natural added and the number a word holds
    /// that was widened to add to it, where it is one such.
    fn natural_and_small(&self, source: &Program, sum: ValueId) -> Option<(ValueId, ValueId)> {
        let (
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            Class::Natural,
            _,
        ) = self.wrote.0[sum.index()]?
        else {
            return None;
        };
        match (
            self.widened_word(source, left),
            self.widened_word(source, right),
        ) {
            (Some(p), None) => Some((right, p)),
            (None, Some(p)) => Some((left, p)),
            _ => None,
        }
    }

    /// The number a natural was widened from, where it is one a word holds.
    fn widened_word(&self, source: &Program, value: ValueId) -> Option<ValueId> {
        let (Op::Convert { value: from }, Class::Natural, _) = self.wrote.0[value.index()]? else {
            return None;
        };
        matches!(source.class(from), Class::Bounded(_))
            .then_some(from)
            .filter(|&from| {
                source
                    .class(from)
                    .facts()
                    .and_then(|facts| facts.high)
                    .is_some()
            })
    }

    /// Whether an old value is one, written as a constant or widened from
    /// one, as a natural one is.
    fn one(&self, value: ValueId) -> bool {
        match self.wrote.0[value.index()] {
            Some((
                Op::Convert { value: from },
                Class::Natural | Class::Word | Class::Bounded(_),
                _,
            )) => self.number(from) == Some(1),
            _ => self.number(value) == Some(1),
        }
    }

    /// The dividend a quotient or remainder is worked out on, and its class:
    /// what `value` was before it was only widened, since neither is more
    /// than the dividend, and a word is cheaper to work on than a natural.
    fn dividend(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        mut value: ValueId,
        class: Class,
    ) -> (ValueId, Class) {
        let source = rebuild.source();
        let widened = |from: Class, to: Class| {
            matches!(from, Class::Bounded(_) | Class::Word)
                && (to == Class::Natural || from.fits(to))
        };
        while let Some((Op::Convert { value: from }, to, _)) = self.wrote.0[value.index()] {
            if !widened(source.class(from), to) {
                break;
            }
            value = from;
        }
        let narrowest = source.class(value);
        let work = if widened(narrowest, class) {
            narrowest
        } else {
            class
        };
        (rebuild.value(value), work)
    }

    /// A remainder by one moved up some places is what is left of `value`
    /// once it is moved down and back up as many: `x - ((x >> k) << k)`.
    /// What goes back up is no more than `value`, so it fits wherever
    /// `value` does, and once `k` moves every bit out it is nought.
    fn below_moved(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        power: ValueId,
        result: ValueId,
    ) -> bool {
        let Some((
            Op::Binary {
                op: Binary::ShiftUp,
                left,
                right,
            },
            ..,
        )) = self.wrote.0[power.index()]
        else {
            return false;
        };
        if !self.one(left) {
            return false;
        }
        let class = rebuild.source().class(result);
        let (x, work) = self.dividend(rebuild, value, class);
        let by = rebuild.value(right);
        let down = b.binary_at(work, Binary::ShiftDown, x, by);
        let back = b.binary_at(work, Binary::ShiftUp, down, by);
        let left_over = b.binary_at(work, Binary::Sub, x, back);
        let left_over = if work == class {
            left_over
        } else {
            b.convert(class, left_over)
        };
        rebuild.stands_for(result, left_over);
        true
    }

    /// A remainder by a power of two is the bits below it, which is what
    /// reading a value at that width already means; and so is the value
    /// masked by one less than the power, `x & 7` being `x % 8`, since a
    /// value here is never negative.
    ///
    /// This is how a language whose only number counts without a last step
    /// says a machine word. Left as a remainder it is a division: on a
    /// machine with no divide instruction, a loop over every bit of it.
    ///
    /// The power may be a natural, as a narrower word's `of_nat` divides
    /// by one, so long as it is no more than 2^64: what is kept of a
    /// natural is then a machine number, read as a natural again for
    /// whatever reads the remainder as one.
    fn remainder(
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        left: ValueId,
        bits: u64,
        result: ValueId,
    ) -> bool {
        let Some(bits) = u16::try_from(bits).ok().filter(|&bits| bits <= 64) else {
            return false;
        };
        // Narrower than what the remainder was worked out at, which is what
        // taking a remainder does and what anything reading it allows.
        let class = Class::fixed(bits);
        let low = b.convert(class, rebuild.value(left));
        let narrowed = if rebuild.source().class(result) == Class::Natural {
            b.convert(Class::Natural, low)
        } else {
            low
        };
        rebuild.stands_for(result, narrowed);
        true
    }

    /// A natural sum, difference or product read as a machine number,
    /// worked out at sixty-four bits instead.
    ///
    /// What a conversion to sixty-four bits keeps of a sum is the sum of
    /// what it keeps of each side, modulo 2^64, and the same for a product,
    /// and for a difference whose right side is never the larger. So the
    /// arithmetic under one goes to a class that [wraps](Class::wraps),
    /// down to what is already held as a machine number, what a natural
    /// conversion widened, a remainder by a power of two, which keeps the
    /// bits below it and so every bit read here where it is at least 2^64,
    /// or a natural known before the program runs. Anything else is read
    /// at sixty-four bits where it stands, which is what the conversion did
    /// to all of it.
    ///
    /// Read narrower, it is the same at sixty-four bits narrowed after. A
    /// `U32`'s arithmetic is a machine's already, worked out wide enough and
    /// narrowed after; it is only that nothing is held wider than sixty-four
    /// bits that leaves a natural, and only a natural is read this way.
    fn wrapping(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        result: ValueId,
    ) -> bool {
        if !matches!(class, Class::Bounded(_)) || !self.computed(rebuild.source(), value) {
            return false;
        }
        let Some(low) = self.low(rebuild, b, value, LOW_DEPTH) else {
            return false;
        };
        // Narrower, what the conversion keeps of that is what it kept of
        // the whole.
        let low = if b.class(low).fits(class) {
            low
        } else {
            b.convert(class, low)
        };
        rebuild.stands_for(result, low);
        true
    }

    /// Whether a natural was worked out by arithmetic this carries to
    /// sixty-four bits. A natural that was not is read where it stands.
    fn computed(&self, source: &Program, value: ValueId) -> bool {
        let Some((Op::Binary { op, left, right }, Class::Natural, _)) = self.wrote.0[value.index()]
        else {
            return false;
        };
        op == Binary::Mod && self.kept(source, right).is_some()
            || self.carried(source, op, left, right).is_some()
    }

    /// What a natural `op` of `left` and `right` is at a class that wraps,
    /// where it is the same there: a sum or a product, and a difference
    /// that never stops at nought.
    fn carried(
        &self,
        source: &Program,
        op: Binary,
        left: ValueId,
        right: ValueId,
    ) -> Option<Binary> {
        match op {
            Binary::Add | Binary::Mul => Some(op),
            Binary::Monus if self.no_less(source, left, right) => Some(Binary::Sub),
            _ => None,
        }
    }

    /// What `value` is modulo 2^64, as something written here: see
    /// [`Self::wrapping`]. Nothing where it is not a number. `depth` bounds
    /// how far down it looks, past which a value is read where it stands.
    fn low(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        depth: u8,
    ) -> Option<ValueId> {
        let source = rebuild.source();
        let class = source.class(value);
        let wide = Class::fixed(64);
        match class {
            Class::Bounded(_) => return Some(rebuild.value(value)),
            Class::Word => return Some(b.convert(wide, rebuild.value(value))),
            Class::Natural => {}
            Class::Cell | Class::Buffer | Class::Address => return None,
        }
        let stands = |b: &mut Builder| Some(b.convert(wide, rebuild.value(value)));
        let Some(depth) = depth.checked_sub(1) else {
            return stands(b);
        };
        let Some((op, ..)) = self.wrote.0[value.index()] else {
            return stands(b);
        };
        match op {
            // A machine number widened: what it was is every bit kept here.
            Op::Convert { value: from } if source.class(from) != Class::Natural => {
                self.low(rebuild, b, from, depth)
            }
            Op::NaturalConstant(_) | Op::Constant { .. } => {
                let digits = self.known(source, value)?.to_u64_digits();
                let number = digits.first().copied().unwrap_or(0);
                Some(b.constant(Class::Bounded(Bounds::at(number)), number))
            }
            Op::Binary { op, left, right } => {
                if op == Binary::Mod
                    && let Some(bits) = self.kept(source, right)
                {
                    return self.low_kept(rebuild, b, left, bits, depth);
                }
                let Some(op) = self.carried(source, op, left, right) else {
                    return stands(b);
                };
                let left = self.low(rebuild, b, left, depth)?;
                let right = self.low(rebuild, b, right, depth)?;
                Some(b.binary_at(wide, op, left, right))
            }
            _ => stands(b),
        }
    }

    /// What a remainder of `value` by 2^`bits` is modulo 2^64: that many
    /// of the low bits of `value`, or every one of them where the power is
    /// at least 2^64.
    fn low_kept(
        &self,
        rebuild: &rewrite::Rebuild<'_>,
        b: &mut Builder,
        value: ValueId,
        bits: u64,
        depth: u8,
    ) -> Option<ValueId> {
        let low = self.low(rebuild, b, value, depth)?;
        let Some(bits) = u16::try_from(bits).ok().filter(|&bits| bits < 64) else {
            return Some(low);
        };
        let kept = Class::fixed(bits);
        if b.class(low).fits(kept) {
            return Some(low);
        }
        Some(b.convert(kept, low))
    }

    /// Whether `left` is never less than `right`, so that a monus of them
    /// never stops at nought: where `left` is a number known before the
    /// program runs, or was written as something plus one, that is at
    /// least the most `right` can be. A word's difference from nought is
    /// the first: `0 - w` is written `(0 + 2^64) - w`, whose sum is
    /// worked out before this reads it.
    fn no_less(&self, source: &Program, left: ValueId, right: ValueId) -> bool {
        let Some(most) = self.most(source, right) else {
            return false;
        };
        if self.known(source, left).is_some_and(|known| known >= most) {
            return true;
        }
        let Some((
            Op::Binary {
                op: Binary::Add,
                left: one,
                right: other,
            },
            ..,
        )) = self.wrote.0[left.index()]
        else {
            return false;
        };
        [one, other]
            .into_iter()
            .filter_map(|side| self.known(source, side))
            .any(|added| added >= most)
    }

    /// The most a value can be, where its class or the machine number a
    /// natural widened says.
    fn most(&self, source: &Program, value: ValueId) -> Option<BigUint> {
        let bounded = match self.wrote.0[value.index()] {
            Some((Op::Convert { value: from }, Class::Natural, _)) => source.class(from),
            _ => source.class(value),
        };
        bounded.facts()?.high.map(BigUint::from)
    }

    /// The number a value is, natural or not, where it is known before the
    /// program runs.
    fn known(&self, source: &Program, value: ValueId) -> Option<BigUint> {
        match self.wrote.0[value.index()]? {
            (Op::NaturalConstant(data), ..) => {
                Some(BigUint::from_bytes_le(source.datum_bytes(data)))
            }
            (Op::Constant { value }, ..) => Some(BigUint::from(value)),
            (Op::Convert { value: from }, Class::Natural, _) => {
                self.number(from).map(BigUint::from)
            }
            _ => self.number(value).map(BigUint::from),
        }
    }

    /// How many bits a remainder by `modulus` keeps, where it is a power of
    /// two known before the program runs: the power.
    fn kept(&self, source: &Program, modulus: ValueId) -> Option<u64> {
        let number = self.known(source, modulus)?;
        (number.count_ones() == 1).then(|| number.bits() - 1)
    }

    /// How many bits a mask keeps, where it is one less than a power of
    /// two known before the program runs, every bit below that power set.
    fn masked(&self, source: &Program, mask: ValueId) -> Option<u64> {
        let number = self.known(source, mask)? + 1u32;
        (number.count_ones() == 1).then(|| number.bits() - 1)
    }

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
        let Some((test, swapped)) = self.wrote.asks(rebuild.source(), condition) else {
            return self.threading(rebuild, b, condition, arms, results);
        };
        let [then_region, else_region] = if swapped { [arms[1], arms[0]] } else { arms };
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
type Branch<'a> = ([RegionId; 2], &'a [ValueId]);

/// What wrote each value, and which of its results the value is, which is
/// what lets one instruction be read together with the ones it reads.
struct Wrote(
    Vec<Option<(Op, Class, usize)>>,
    Vec<Vec<([RegionId; 2], Vec<ValueId>)>>,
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
                    branches[condition.index()].push(([then_region, else_region], results.clone()));
                }
                for (at, value) in results.into_iter().enumerate() {
                    bounded[value.index()] = Some((op, source.class(value), at));
                }
            }
        }
        Self(bounded, branches)
    }

    /// Every branch answering something on `condition`.
    fn branches_for(&self, condition: ValueId) -> Vec<Branch<'_>> {
        self.1[condition.index()]
            .iter()
            .map(|(regions, results)| (*regions, results.as_slice()))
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
        for (regions, results) in self.branches_for(condition) {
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
    fn asks(&self, source: &Program, condition: ValueId) -> Option<(ValueId, bool)> {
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
            (true, false) => Some((test, false)),
            (false, true) => Some((test, true)),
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
