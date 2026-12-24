//! Shifts by a distance evaluated while the program runs, written as a
//! loop of shifts by one place where a target has no instruction for them,
//! where the value is wider than its word and splitting will hold it as
//! several -- a shift by one is what splitting knows how to carry across --
//! or where a shift down may be by the word or more, which an instruction
//! takes modulo the word. A target that shifts by a register is passed
//! only shifts it can do in one instruction.

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Direction, Op, Program, Relation, ValueId};

/// Whether the target can shift by a runtime distance in one instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegisterShifts {
    Supported,
    Unavailable,
}

/// `program` with every shift by a worked-out distance a target on words of
/// `word_bits`, holding numbers of up to `widest_bits` whole, cannot do in
/// one instruction -- all of them, where the target has no register shifts
/// -- written as a loop.
#[must_use]
pub(crate) fn expand_shifts(
    program: Program,
    word_bits: u16,
    widest_bits: u16,
    register_shifts: RegisterShifts,
) -> Program {
    let shifts = |op: &Op| {
        matches!(
            op,
            Op::Binary {
                op: Binary::ShiftUp | Binary::ShiftDown,
                ..
            }
        )
    };
    if !program.ops.iter().any(shifts) {
        return program;
    }
    rewrite::rebuild(
        &program,
        &mut Expand {
            word_bits,
            widest_bits,
            register_shifts,
        },
    )
}

struct Expand {
    word_bits: u16,
    widest_bits: u16,
    register_shifts: RegisterShifts,
}

#[derive(Clone, Copy)]
struct Shift {
    op: Binary,
    class: Class,
}

#[derive(Clone, Copy)]
struct Operands {
    value: ValueId,
    count: ValueId,
}

impl Operands {
    const fn new(value: ValueId, count: ValueId) -> Self {
        Self { value, count }
    }
}

impl Pass for Expand {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Binary {
            op: op @ (Binary::ShiftUp | Binary::ShiftDown),
            left,
            right,
        } = op
        else {
            return false;
        };
        let class = rebuild.source().class(results[0]);
        if class.width() == Some(0) {
            let zero = b.constant(class, 0);
            rebuild.stands_for(results[0], zero);
            return true;
        }
        let operands = Operands::new(left, right);
        if class == Class::Natural {
            return self.natural(rebuild, b, op, operands, results[0]);
        }
        let shift = Shift { op, class };
        let bits = class.width().unwrap_or(self.word_bits);
        let wide = bits > self.widest_bits;
        let most = rebuild
            .source()
            .class(right)
            .facts()
            .and_then(|facts| facts.high);
        // An instruction moves by the distance modulo the word, which is the
        // distance itself where it is below the word. Up, a value moved a
        // word or more fits only where it is zero, which that answers too,
        // once the distance is read at a word.
        let below = most.is_some_and(|most| most < u64::from(self.instruction_bits(bits)));
        if self.register_shifts == RegisterShifts::Supported
            && !wide
            && (op == Binary::ShiftUp || below)
        {
            return self.in_one(rebuild, b, shift, operands, results[0]);
        }
        let operands = Operands::new(rebuild.value(left), rebuild.value(right));
        let result = self.in_steps(b, shift, operands, most);
        rebuild.stands_for(results[0], result);
        true
    }
}

impl Expand {
    /// A shift by a count of at most `most`, which a target cannot make in
    /// one instruction, or which may be by the width or more.
    fn in_steps(
        &self,
        b: &mut Builder,
        Shift { op, class }: Shift,
        Operands { value, count }: Operands,
        most: Option<u64>,
    ) -> ValueId {
        let bits = class.width().unwrap_or(self.word_bits);
        // A value moved a place at a time passes every step from what it
        // was to what it becomes, and what it was may be below the least of
        // the result.
        let shift = Shift {
            op,
            class: class.down_to_zero(),
        };
        let value = at_class(b, value, shift.class);
        let result = if most.is_some_and(|most| most < u64::from(bits)) {
            self.moved(b, direction(op), shift, value, count)
        } else {
            self.clamped(b, direction(op), shift, value, count)
        };
        b.convert(class, result)
    }

    /// The width of the instruction shifting a number of `bits`, which
    /// takes a distance modulo that width.
    const fn instruction_bits(&self, bits: u16) -> u16 {
        if bits > self.word_bits {
            self.widest_bits
        } else {
            self.word_bits
        }
    }

    /// A natural's shift, which is the natural runtime's and legalization
    /// writes, passed a distance a word holds or a natural: one wider than
    /// the target's word is read as a natural, which it is exactly.
    /// Whether it was rewritten.
    fn natural(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        op: Binary,
        Operands {
            value: left,
            count: right,
        }: Operands,
        result: ValueId,
    ) -> bool {
        let by = rebuild.value(right);
        let wider = b
            .class(by)
            .width()
            .is_some_and(|width| width > self.word_bits);
        if !wider {
            return false;
        }
        let by = b.convert(Class::Natural, by);
        let moved = b.binary_at(Class::Natural, op, rebuild.value(left), by);
        rebuild.stands_for(result, moved);
        true
    }

    /// A shift a target makes in one instruction, its distance read at a
    /// word where it is wider than the target's: whether it was rewritten.
    fn in_one(
        &self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        Shift { op, class }: Shift,
        Operands {
            value: left,
            count: right,
        }: Operands,
        result: ValueId,
    ) -> bool {
        let distance_class = b.class(rebuild.value(right));
        let in_word = distance_class == Class::Word
            || distance_class
                .width()
                .is_some_and(|width| width <= self.word_bits);
        if in_word {
            return false;
        }
        let by = b.convert(Class::Word, rebuild.value(right));
        let moved = b.binary_at(class, op, rebuild.value(left), by);
        rebuild.stands_for(result, moved);
        true
    }

    /// `value` moved `count` places, which may be its width or more: that
    /// moves every bit out, down; up, it fits only a zero. Below it, the
    /// count is read in as few bits as hold it, so a loop of places goes
    /// round fewer times than the width.
    fn clamped(
        &self,
        b: &mut Builder,
        direction: Direction,
        shift: Shift,
        value: ValueId,
        count: ValueId,
    ) -> ValueId {
        let class = shift.class;
        let bits = class.width().unwrap_or(self.word_bits);
        let width = b.constant(Class::fixed(16), u64::from(bits));
        let near = super::WordWidth::new(self.word_bits).compare(b, Relation::Less, count, width);
        b.if_(
            near,
            &[class],
            |b| {
                let needed = (bits - 1).bit_width().max(1);
                let narrow = Class::fixed(u16::try_from(needed).expect("a width's bits"));
                let count = b.convert(narrow, count);
                let moved = self.moved(b, direction, shift, value, count);
                b.yield_(&[moved]);
            },
            |b| {
                let zero = b.constant(class, 0);
                b.yield_(&[zero]);
            },
        )[0]
    }

    /// `value` moved `count` places, which is below its width: one
    /// instruction where the target has it, and a loop of places otherwise.
    fn moved(
        &self,
        b: &mut Builder,
        direction: Direction,
        Shift { op, class }: Shift,
        value: ValueId,
        count: ValueId,
    ) -> ValueId {
        let bits = class.width().unwrap_or(self.word_bits);
        if self.register_shifts == RegisterShifts::Supported
            && bits <= self.widest_bits
            && b.class(count)
                .facts()
                .and_then(|facts| facts.high)
                .is_some_and(|most| most < u64::from(self.instruction_bits(bits)))
        {
            b.binary_at(class, op, value, count)
        } else {
            looped(b, direction, value, count)
        }
    }
}

/// Which way `op` moves bits.
fn direction(op: Binary) -> Direction {
    if op == Binary::ShiftUp {
        Direction::Up
    } else {
        Direction::Down
    }
}

/// `value` read at `class`.
fn at_class(b: &mut Builder, value: ValueId, class: Class) -> ValueId {
    if b.class(value) == class {
        value
    } else {
        b.convert(class, value)
    }
}

/// `value` moved `count` places, a place at a time.
fn looped(b: &mut Builder, direction: Direction, value: ValueId, count: ValueId) -> ValueId {
    // The count goes down to zero, whatever its least.
    let (class, counted) = (b.class(value), b.class(count).down_to_zero());
    let count = b.convert(counted, count);
    b.loop_(&[value, count], &[class], |b, state| {
        let (value, count) = (state[0], state[1]);
        let zero = b.constant(counted, 0);
        let done = b.compare(Relation::Equal, count, zero);
        b.exit_if(done, |b| b.break_(&[value]));
        let moved = b.shift(class, direction, value, 1);
        let one = b.constant(counted, 1);
        let rest = b.binary_at(counted, Binary::Sub, count, one);
        b.continue_(&[moved, rest]);
    })[0]
}

#[cfg(test)]
#[path = "shifts_tests.rs"]
mod tests;
