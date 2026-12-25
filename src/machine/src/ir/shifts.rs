//! Expands shifts by a distance that is only known at run time, where the
//! target can't do them in one instruction. Each becomes a loop of shifts by
//! one.
//!
//! This is needed if the target has no such instruction, or if the value is
//! wider than any register. Such a value is later split into words, and
//! splitting can carry a shift by one between them. It is also needed if a
//! right shift may be by a whole word or more, because an instruction takes the
//! distance modulo the word.

use super::rewrite::{self, Pass, Rebuild};
use super::{Binary, Builder, Class, Direction, Op, Program, Relation, ValueId};

/// Whether the target can shift by a runtime distance in one instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegisterShifts {
    Supported,
    Unavailable,
}

/// Expands each shift by a run-time distance that the target can't do in one
/// instruction. `widest_bits` is the widest number that the target holds in one
/// register.
///
/// If the target has no register shifts, all of them are expanded.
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
        // An instruction takes the distance modulo the word, so a right shift
        // must be known to be below that. A left shift by a word or more only
        // fits its class if the value is zero, and then any distance gives
        // zero.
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
    /// Emits a shift that needs a loop or may be by the full width or more.
    /// `most` is the greatest distance, if known.
    fn in_steps(
        &self,
        b: &mut Builder,
        Shift { op, class }: Shift,
        Operands { value, count }: Operands,
        most: Option<u64>,
    ) -> ValueId {
        let bits = class.width().unwrap_or(self.word_bits);
        // A loop passes through every value between the first and the last. The
        // first may be below the lower bound of the result's class.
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

    /// Returns the width of the instruction that shifts a number of `bits`. The
    /// instruction takes its distance modulo that width.
    const fn instruction_bits(&self, bits: u16) -> u16 {
        if bits > self.word_bits {
            self.widest_bits
        } else {
            self.word_bits
        }
    }

    /// Leaves the shift of a natural to legalization, which calls the natural
    /// runtime. That takes a word or a natural as the distance, so a distance
    /// wider than a word is converted to a natural.
    ///
    /// Returns whether it was rewritten.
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

    /// Keeps a shift that the target does in one instruction. A distance wider
    /// than a word is converted to a word. Returns whether it was rewritten.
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

    /// Shifts `value` by a `count` that may be the full width or more, which
    /// gives zero. A right shift then drops every bit, and a left shift only
    /// fits its class if the value is zero.
    ///
    /// Below the full width, `count` is narrowed to the bits it needs, which
    /// bounds the number of rounds if this becomes a loop.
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

    /// Shifts `value` by a `count` below its width, in one instruction if the
    /// target has it, and in a loop otherwise.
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

fn direction(op: Binary) -> Direction {
    if op == Binary::ShiftUp {
        Direction::Up
    } else {
        Direction::Down
    }
}

fn at_class(b: &mut Builder, value: ValueId, class: Class) -> ValueId {
    if b.class(value) == class {
        value
    } else {
        b.convert(class, value)
    }
}

/// Shifts `value` one place at a time.
fn looped(b: &mut Builder, direction: Direction, value: ValueId, count: ValueId) -> ValueId {
    // The count reaches zero, whatever its lower bound was.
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
