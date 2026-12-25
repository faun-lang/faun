//! The loops over digits in which arithmetic on naturals spends most of its
//! time: adding or subtracting two runs of digits, and multiplying a run by
//! one digit.
//!
//! Each loop takes the addresses and the length of its runs, and returns the
//! carry out of the last digit. A target can provide the loops as routines
//! (see [`super::Config::digit_runs`]). If it can keep the carry in its flags,
//! such a loop takes a few instructions per digit. For other targets, the loop
//! is written at each call, using the word arithmetic of the `digits` module.

use super::super::digits::{CarriedDigit, WideProduct, add_carry, mul_wide, sub_borrow};
use super::{A, W, add, address, eq, lt, number, size64};
use crate::ir::{Builder, FunctionId, Offset, Program, Returns, ValueId, Width};

/// The names of the routines that a target provides, in the order of [`Run`].
pub const DIGIT_RUNS: [&str; 5] = [
    "digits_add",
    "digits_sub",
    "digits_mul",
    "digits_mul_add",
    "digits_mul_sub",
];

/// A loop over a run of digits. It writes the run `out` and reads the run `a`,
/// starting at the first digit, and returns the carry out of the last one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Run {
    /// `out = a + c`, with `n` digits in each run: `(out, a, c, n)`.
    Add,
    /// `out = a - c`, with `n` digits in each run. Returns the borrow:
    /// `(out, a, c, n)`.
    Sub,
    /// `out = a * x`: `(out, a, n, x)`.
    Mul,
    /// `out += a * x`: `(out, a, n, x)`.
    MulAdd,
    /// `out -= a * x`. Returns the amount still to subtract from the next
    /// digit: `(out, a, n, x)`.
    MulSub,
}

impl Run {
    pub const ALL: [Self; 5] = [Self::Add, Self::Sub, Self::Mul, Self::MulAdd, Self::MulSub];

    /// Returns the name of the routine that a target provides for the loop.
    #[must_use]
    pub const fn name(self) -> &'static str {
        DIGIT_RUNS[self.index()]
    }

    const fn index(self) -> usize {
        match self {
            Self::Add => 0,
            Self::Sub => 1,
            Self::Mul => 2,
            Self::MulAdd => 3,
            Self::MulSub => 4,
        }
    }

    /// Returns whether the loop reads two runs. The others multiply a run by
    /// one digit.
    #[must_use]
    pub const fn pairs(self) -> bool {
        matches!(self, Self::Add | Self::Sub)
    }

    /// Returns the classes of the arguments, in order.
    #[must_use]
    pub const fn params(self) -> [crate::ir::Class; 4] {
        if self.pairs() {
            [A, A, A, W]
        } else {
            [A, A, W, W]
        }
    }
}

/// The routines that the target provides, out of those the program needs. Each
/// missing loop is written at its calls, since there are only one or two.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Runs {
    runs: [Option<FunctionId>; 5],
    word: usize,
}

impl Runs {
    pub(super) fn append(p: &mut Program, required: &[Run], word: usize) -> Self {
        let mut runs = Self {
            word,
            ..Self::default()
        };
        for &run in required {
            let slot = &mut runs.runs[run.index()];
            if slot.is_none() {
                *slot = Some(p.external(run.name(), &run.params(), Returns::Values(&[W])));
            }
        }
        runs
    }

    pub(super) const fn provided(self, run: Run) -> Option<FunctionId> {
        self.runs[run.index()]
    }

    /// Runs the loop over `args`, in the order that [`Run`] lists, and returns
    /// the carry.
    pub(super) fn call(self, b: &mut Builder<'_>, run: Run, args: [ValueId; 4]) -> ValueId {
        match self.provided(run) {
            Some(routine) => b.call_one(routine, &args),
            None => written(b, run, args, self.word),
        }
    }
}

/// Writes the loop at the call, with one digit per iteration.
fn written(b: &mut Builder<'_>, run: Run, args: [ValueId; 4], word: usize) -> ValueId {
    let (out, a) = (args[0], args[1]);
    let (n, other) = if run.pairs() {
        (args[3], args[2])
    } else {
        (args[2], args[3])
    };
    let zero = number(b, 0);
    let one = number(b, 1);
    let bytes = number(b, size64(word));
    b.loop_(&[zero, zero], &[W], |b, state| {
        let (i, carry) = (state[0], state[1]);
        let done = eq(b, i, n);
        b.exit_if(done, |b| b.break_(&[carry]));
        let offset = b.binary(crate::ir::Binary::Mul, i, bytes);
        let from = address(b, a, offset);
        let x = b.load(Width::Word, from, Offset::Bytes(0));
        let to = address(b, out, offset);
        let CarriedDigit { digit, carry } = step(
            b,
            run,
            DigitStep {
                input: x,
                other,
                carry,
                output: to,
                offset,
            },
        );
        b.store(Width::Word, to, Offset::Bytes(0), digit);
        let next = add(b, i, one);
        b.continue_(&[next, carry]);
    })[0]
}

struct DigitStep {
    input: ValueId,
    other: ValueId,
    carry: ValueId,
    output: ValueId,
    offset: ValueId,
}

/// Computes one digit of `run` and the carry to the next. `input` is the digit
/// of `a`, and `other` is either the address of the second run or the digit to
/// multiply by.
///
/// The carry of a product can be any digit. The high word still can't
/// overflow. With digits below `B`, a product plus two more digits is at most
/// `(B - 1)^2 + 2 * (B - 1)`, which is `B^2 - 1`.
fn step(
    b: &mut Builder<'_>,
    run: Run,
    DigitStep {
        input: x,
        other,
        carry,
        output: to,
        offset,
    }: DigitStep,
) -> CarriedDigit {
    let second = |b: &mut Builder<'_>| {
        let at = address(b, other, offset);
        b.load(Width::Word, at, Offset::Bytes(0))
    };
    let there = |b: &mut Builder<'_>| b.load(Width::Word, to, Offset::Bytes(0));
    match run {
        Run::Add => {
            let y = second(b);
            add_carry(b, x, y, carry)
        }
        Run::Sub => {
            let y = second(b);
            sub_borrow(b, x, y, carry)
        }
        Run::Mul => {
            let WideProduct { low, high } = mul_wide(b, x, other);
            let digit = add(b, low, carry);
            let carried = lt(b, digit, low);
            CarriedDigit::new(digit, add(b, high, carried))
        }
        Run::MulAdd => {
            let WideProduct { low, high } = mul_wide(b, x, other);
            let acc = there(b);
            let next = add_carry(b, low, acc, carry);
            CarriedDigit::new(next.digit, add(b, high, next.carry))
        }
        Run::MulSub => {
            let WideProduct { low, high } = mul_wide(b, x, other);
            let acc = there(b);
            let next = sub_borrow(b, acc, low, carry);
            CarriedDigit::new(next.digit, add(b, high, next.carry))
        }
    }
}
