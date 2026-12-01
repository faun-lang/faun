//! The loops over a natural's digits that its arithmetic spends its time
//! in: a run of digits added to or taken from another, and a run times one
//! digit, written, or added to or taken from the run already there.
//!
//! Each is a routine taking where its runs start and how long they are, and
//! answering what carries out of the last digit, so a target keeping a
//! carry in its flags runs one loop of a few instructions to a digit; a
//! target saying so provides them itself (see
//! [`super::Config::digit_runs`]), and for any other they are written here
//! a word at a time, as the `digits` module adds and multiplies.

use super::super::digits::{add_carry, mul_wide, sub_borrow};
use super::{A, W, add, address, declare, eq, lt, number, size64};
use crate::ir::{Builder, FunctionId, Offset, Program, Returns, ValueId, Width};

/// The names of the routines, as a target providing them knows them, in the
/// order of [`Run`].
pub const DIGIT_RUNS: [&str; 5] = [
    "digits_add",
    "digits_sub",
    "digits_mul",
    "digits_mul_add",
    "digits_mul_sub",
];

/// One loop over a run of digits, `out` the run it writes and `a` the run
/// it reads, both from their first digit; what it answers is what carries
/// out of the last.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Run {
    /// `out = a + c`, both runs `n` digits: `(out, a, c, n)`.
    Add,
    /// `out = a - c`, both runs `n` digits, answering the borrow:
    /// `(out, a, c, n)`.
    Sub,
    /// `out = a * x`: `(out, a, n, x)`.
    Mul,
    /// `out += a * x`: `(out, a, n, x)`.
    MulAdd,
    /// `out -= a * x`, answering what is still to be taken from the digit
    /// after: `(out, a, n, x)`.
    MulSub,
}

impl Run {
    pub const ALL: [Self; 5] = [Self::Add, Self::Sub, Self::Mul, Self::MulAdd, Self::MulSub];

    /// The name a target providing it knows it by.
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

    /// Whether it reads a second run rather than multiplying by a digit.
    #[must_use]
    pub const fn pairs(self) -> bool {
        matches!(self, Self::Add | Self::Sub)
    }

    /// What it takes, in order.
    #[must_use]
    pub const fn params(self) -> [crate::ir::Class; 4] {
        if self.pairs() {
            [A, A, A, W]
        } else {
            [A, A, W, W]
        }
    }
}

/// Each routine, declared as what the target provides or defined here, as
/// many as are asked for.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Runs {
    runs: [Option<FunctionId>; 5],
}

impl Runs {
    pub(super) fn append(p: &mut Program, wanted: &[Run], provided: bool, word: usize) -> Self {
        let mut runs = Self::default();
        for &run in wanted {
            let slot = &mut runs.runs[run.index()];
            if slot.is_none() {
                *slot = Some(if provided {
                    p.external(run.name(), &run.params(), Returns::Values(&[W]))
                } else {
                    defined(p, run, word)
                });
            }
        }
        runs
    }

    /// The routine, where it was asked for.
    pub(super) const fn provided(self, run: Run) -> Option<FunctionId> {
        self.runs[run.index()]
    }

    pub(super) const fn get(self, run: Run) -> FunctionId {
        self.runs[run.index()].expect("a digit run asked for is appended")
    }
}

/// The routine written a word at a time: one digit a step, the loop
/// carrying where it is and what carries.
fn defined(p: &mut Program, run: Run, word: usize) -> FunctionId {
    let name = format!("nat.{}", run.name());
    let f = declare(p, &name, &run.params(), &[W]);
    p.define(f, |b, args| {
        let (out, a) = (args[0], args[1]);
        let (n, other) = if run.pairs() {
            (args[3], args[2])
        } else {
            (args[2], args[3])
        };
        let zero = number(b, 0);
        let one = number(b, 1);
        let bytes = number(b, size64(word));
        let carry = b.loop_(&[zero, zero], &[W], |b, state| {
            let (i, carry) = (state[0], state[1]);
            let done = eq(b, i, n);
            b.leave_if(done, |b| b.break_(&[carry]));
            let offset = b.binary(crate::ir::Binary::Mul, i, bytes);
            let from = address(b, a, offset);
            let x = b.load(Width::Word, from, Offset::Bytes(0));
            let to = address(b, out, offset);
            let (digit, carry) = step(b, run, (x, other, carry), (to, offset));
            b.store(Width::Word, to, Offset::Bytes(0), digit);
            let next = add(b, i, one);
            b.continue_(&[next, carry]);
        })[0];
        b.ret(&[carry]);
    });
    f
}

/// One digit of `run`: from `x`, the digit of `a`, and `other`, the start
/// of the second run or the digit multiplying, what is written to `to` and
/// what carries. A carry into a product's digit may be most of a digit,
/// and adding it and the digit already there to the product's low word
/// carries at most two, which the high word, at most two short of a whole
/// digit, holds.
fn step(
    b: &mut Builder<'_>,
    run: Run,
    (x, other, carry): (ValueId, ValueId, ValueId),
    (to, offset): (ValueId, ValueId),
) -> (ValueId, ValueId) {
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
            let (low, high) = mul_wide(b, x, other);
            let digit = add(b, low, carry);
            let carried = lt(b, digit, low);
            (digit, add(b, high, carried))
        }
        Run::MulAdd => {
            let (low, high) = mul_wide(b, x, other);
            let acc = there(b);
            let (digit, carried) = add_carry(b, low, acc, carry);
            (digit, add(b, high, carried))
        }
        Run::MulSub => {
            let (low, high) = mul_wide(b, x, other);
            let acc = there(b);
            let (digit, borrowed) = sub_borrow(b, acc, low, carry);
            (digit, add(b, high, borrowed))
        }
    }
}
