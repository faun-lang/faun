//! Shared machine IR for natural arithmetic.
//!
//! The low bit distinguishes a doubled immediate from a tagged object.
//! The tag lets immediate sums and remainders avoid correction.
//! Results are owned. Inputs are borrowed.
//! An object header stores block size, refcount, and normalized digit count.
//! Digits are target words in order of increasing significance.
//! Static objects have an all-ones reference count.
//! Division uses Knuth's algorithm D.
//! Retain requires a live object. Release requires ownership.

#![allow(
    clippy::many_single_char_names,
    reason = "the runtime follows the letters of the algorithms it is written from"
)]

mod runs;

mod heap;
mod kept;
mod large;
#[cfg(any(test, feature = "test-support"))]
pub use heap::live_objects;
use heap::{Arena, CountRoutines, SizeClasses, cell_blocks, counting, give, marked_cell_blocks};
pub(super) use heap::{
    CellBlocks, KeptHeap, KeptRuns, RunsHeap, SizeWord, block_bytes, most_block_bytes,
};
pub(super) use large::{LARGE_BYTES, PAGE};
mod owned;
mod requested;
use owned::allocator;
use requested::{Requested, requested};
mod operations;
use operations::addition;
use operations::bitwise_digits;
use operations::boxing;
use operations::comparison;
use operations::digit_reader;
use operations::digits_allocation;
use operations::finishing;
use operations::first_digit;
use operations::monus;
use operations::multiplication;
use operations::shifting_digits;
use operations::trimming;
use operations::{Carry, DigitTail, carried_on};
mod division;
use division::DivisionResult;
use division::Divisions;
use division::division;

use num_bigint::BigUint;

use super::digits::mul_wide;
use super::{
    Binary, Builder, Class, DataId, Direction, FunctionId, Offset, Program, Relation, ValueId,
    Width,
};
use large::Mapped;
use runs::Runs;
pub use runs::{DIGIT_RUNS, Run};

/// Where the memory the runtime allocates from comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Heap {
    /// Whatever runs the program gives it more through `grow`, at least
    /// `first_bytes` the first time.
    Requested { first_bytes: usize },
    /// As [`Self::Requested`], and a block too large for the heap is a
    /// mapping of its own, through the target's `map`, `unmap` and `remap`.
    Mapped { first_bytes: usize },
    /// Nothing else uses the memory the image leaves, so the target knows
    /// where it is: `heap_start` and `heap_bytes` say.
    Owned,
    /// A test can read a heap in the globals.
    Globals { bytes: usize },
}

impl Heap {
    pub(super) const fn is_requested(self) -> bool {
        matches!(self, Self::Requested { .. } | Self::Mapped { .. })
    }

    /// The heap without mappings, for a program that never asks for a block
    /// as large as one.
    #[must_use]
    pub const fn unmapped(self) -> Self {
        match self {
            Self::Mapped { first_bytes } => Self::Requested { first_bytes },
            other => other,
        }
    }
}

/// Where in memory the processor can load or store a word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordAccess {
    Anywhere,
    /// An address that is no multiple of the word's size faults.
    Aligned,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReferenceCounts {
    Calls,
    Inline,
}

#[derive(Clone, Copy, Debug)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "independent switches, one per choice between speed and size"
)]
pub struct Config {
    pub word_bits: u16,
    pub heap: Heap,
    /// Inlining speeds up loop counters at the cost of code size.
    pub inline_small: bool,
    /// Inlining speeds up ownership changes at the cost of code size.
    pub reference_counts: ReferenceCounts,
    /// Growing the second sequence at its front gives repeated prepends bounded
    /// copying.
    /// The join routine requires six arguments and two results.
    pub join_routines: bool,
    /// Target routines can keep carry in machine flags between digits.
    /// See [`DIGIT_RUNS`].
    pub digit_runs: bool,
    /// Size lists avoid scanning live blocks and return free blocks before heap
    /// growth. A heap that grows always has them.
    pub size_classes: bool,
    pub word_access: WordAccess,
    /// Whether the runtime copies runs as block operations or calls
    /// `seq.move`.
    pub blocks: super::block::Native,
}

/// One inventory for helper requests, generated handles and omission tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Helper {
    Allocate,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    DivWord,
    ModWord,
    Compare,
    FromWord,
    ToWord,
    And,
    Or,
    Xor,
    ShiftUp,
    ShiftDown,
}

impl Helper {
    pub(super) const ALL: [Self; 16] = [
        Self::Allocate,
        Self::Add,
        Self::Sub,
        Self::Mul,
        Self::Div,
        Self::Mod,
        Self::DivWord,
        Self::ModWord,
        Self::Compare,
        Self::FromWord,
        Self::ToWord,
        Self::And,
        Self::Or,
        Self::Xor,
        Self::ShiftUp,
        Self::ShiftDown,
    ];

    #[expect(
        clippy::as_conversions,
        reason = "fieldless discriminants index the helper inventory"
    )]
    const fn index(self) -> usize {
        self as usize
    }

    pub(super) const fn arithmetic(op: Binary) -> Self {
        match op {
            Binary::Add => Self::Add,
            Binary::Sub | Binary::Monus => Self::Sub,
            Binary::Mul => Self::Mul,
            Binary::Div => Self::Div,
            Binary::Mod => Self::Mod,
            Binary::And => Self::And,
            Binary::Or => Self::Or,
            Binary::Xor => Self::Xor,
            Binary::ShiftUp => Self::ShiftUp,
            Binary::ShiftDown => Self::ShiftDown,
            Binary::MulHigh => panic!("a high product is of words, not naturals"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(super) struct Needs([bool; Helper::ALL.len()]);

impl Needs {
    pub(super) const fn insert(&mut self, helper: Helper) {
        self.0[helper.index()] = true;
    }

    pub(super) const fn contains(self, helper: Helper) -> bool {
        self.0[helper.index()]
    }
}

impl<const N: usize> From<[Helper; N]> for Needs {
    fn from(helpers: [Helper; N]) -> Self {
        let mut needs = Self::default();
        for helper in helpers {
            needs.insert(helper);
        }
        needs
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Inline {
    Add,
    Monus,
}

/// Counting a claim where it is taken or given up. An object laid out
/// before the program runs holds the immortal count, all ones, which
/// neither changes: each tests for it there, so such an object costs no
/// call. Only a freed object's count of zero and the last claim given up
/// leave for a routine.
#[derive(Clone, Copy, Debug)]
pub(super) struct Counting {
    immortal: u64,
    /// What a claim taken to a freed object calls, which never returns.
    fail: FunctionId,
}

/// An object whose claims are counted: the address its count is read
/// from, how far past that the count lies, and what a routine handling the
/// rare cases is passed.
#[derive(Clone, Copy)]
pub(super) struct Counted {
    pub at: ValueId,
    pub count: Offset,
    pub passed: ValueId,
}

impl Counted {
    /// A block whose address is its value, its count in word 1.
    pub(super) const fn block(at: ValueId) -> Self {
        Self {
            at,
            count: Offset::Words(1),
            passed: at,
        }
    }
}

impl Counting {
    /// Take a claim to `object`: its count goes up by one, unless it is
    /// immortal. One more than the immortal count wraps to zero, and one
    /// more than a freed object's zero is one, so one unsigned comparison
    /// sets both apart from a count to write, and the freed object fails.
    /// A count one short of immortal becomes it, as the retain routine
    /// makes it. That routine, which a caller still names, is not called.
    pub(super) fn take(self, b: &mut Builder<'_>, object: Counted, _retain: FunctionId) {
        let refs = b.load(Width::Word, object.at, object.count);
        let one = number(b, 1);
        let next = add(b, refs, one);
        let two = number(b, 2);
        let uncounted = lt(b, next, two);
        b.if_(
            uncounted,
            &[],
            |b| {
                let freed = eq(b, next, one);
                b.fail_if(freed, self.fail);
                b.yield_(&[]);
            },
            |b| {
                b.store(Width::Word, object.at, object.count, next);
                b.yield_(&[]);
            },
        );
    }

    /// Give up a claim to `object`. The last claim is tested for first,
    /// being the most often given up, and `last` is called for it, as for
    /// a freed object's count of zero, which it fails on. Any other count
    /// goes down by one, unless it is immortal.
    pub(super) fn give(self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        let refs = b.load(Width::Word, object.at, object.count);
        let ended = Self::is_ended(b, refs);
        b.if_(
            ended,
            &[],
            |b| {
                b.call(last, &[object.passed]);
                b.yield_(&[]);
            },
            |b| {
                self.count_down(b, object, refs);
                b.yield_(&[]);
            },
        );
    }

    /// [`Self::give`], under the name a list gives up a replaced element
    /// by, from when only that left an immortal count alone without a call.
    pub(super) fn give_held(self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        self.give(b, object, last);
    }

    /// [`Self::give`] as the last thing a routine does. Each path returns,
    /// so the call is the routine's last, made as a tail call: a release
    /// recursing into its last child holds no frame for it, on a target
    /// that jumps to a call it is told is last as on one that finds it so.
    pub(super) fn give_and_return(self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        let refs = b.load(Width::Word, object.at, object.count);
        let ended = Self::is_ended(b, refs);
        b.exit_if(ended, |b| b.tail_call(last, &[object.passed]));
        self.count_down(b, object, refs);
        b.ret(&[]);
    }

    /// Whether a count is the last claim's one or a freed object's zero.
    fn is_ended(b: &mut Builder<'_>, refs: ValueId) -> ValueId {
        let two = number(b, 2);
        lt(b, refs, two)
    }

    /// Write the count `refs` of `object`, two or more, one lower, unless
    /// it is the immortal count.
    fn count_down(self, b: &mut Builder<'_>, object: Counted, refs: ValueId) {
        let one = number(b, 1);
        let next = sub(b, refs, one);
        let most = number(b, self.immortal - 1);
        let counted = lt(b, next, most);
        b.when(counted, |b| {
            b.store(Width::Word, object.at, object.count, next);
        });
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum SmallPaths {
    Inline,
    Call,
}

impl SmallPaths {
    pub(super) const fn from_config(config: Config) -> Self {
        if config.inline_small {
            Self::Inline
        } else {
            Self::Call
        }
    }
}

/// Use [`Library::retain_value`] and [`Library::release_value`] for tagged
/// naturals.
#[derive(Clone, Debug)]
pub(super) struct Library {
    /// Arithmetic can reach the allocator even without a direct Allocate request.
    pub(super) heap_entry: Option<FunctionId>,
    pub retain: FunctionId,
    pub release: FunctionId,
    pub fail: FunctionId,
    /// Sharing one call reduces code size at sites that retain naturals.
    keep: FunctionId,
    drop: FunctionId,
    small_paths: SmallPaths,
    pub counting: Option<Counting>,
    pub half: u64,
    /// The allocator of cells that share word 0, where the program's do.
    pub shared_cell: Option<CellBlocks>,
    /// The routine giving back a block, where the heap grows.
    pub free: Option<FunctionId>,
    requested: Option<Requested>,
    helpers: [Option<FunctionId>; Helper::ALL.len()],
}

impl Library {
    /// Define `nat.extend(block, cap)`, which makes a block in use larger
    /// where it lies, where the heap grows.
    pub(super) fn define_extend(&self, program: &mut Program) -> Option<FunctionId> {
        self.requested.map(|heap| heap.extending(program))
    }

    /// Give back the block at `block`, whose word 0 is its size alone.
    pub(super) fn give(&self, b: &mut Builder<'_>, block: ValueId) {
        give(b, self.free, block);
    }

    pub(super) fn small(&self, b: &mut Builder<'_>, n: u64) -> Option<ValueId> {
        (n < self.half).then(|| small(b, n))
    }

    /// Requires `n` to be below half a word.
    pub(super) fn small_word(b: &mut Builder<'_>, n: ValueId) -> ValueId {
        small_word(b, n)
    }

    /// Most converted words fit without allocation.
    pub(super) fn promoted(
        &self,
        b: &mut Builder<'_>,
        from_word: FunctionId,
        n: ValueId,
    ) -> ValueId {
        if self.small_paths == SmallPaths::Call {
            return b.call_one(from_word, &[n]);
        }
        let top = number(b, self.half);
        let fits = lt(b, n, top);
        b.if_(
            fits,
            &[A],
            |b| {
                let encoded = small_word(b, n);
                b.yield_(&[encoded]);
            },
            |b| {
                let out = b.call_one(from_word, &[n]);
                b.yield_(&[out]);
            },
        )[0]
    }

    pub(super) fn constant_handle(b: &mut Builder<'_>, data: DataId) -> ValueId {
        let at = b.address_of(data);
        handle(b, at)
    }

    pub(super) fn retain_value(&self, b: &mut Builder<'_>, value: ValueId) -> ValueId {
        match self.counting {
            // Inlining retain checks accounted for most code in programs
            // retaining many naturals.
            Some(_) => where_named(b, value, |b| {
                let at = object(b, value);
                b.call(self.retain, &[at]);
            }),
            None => {
                b.call(self.keep, &[value]);
            }
        }
        value
    }

    /// Boxed naturals are rare, so inlining release counts costs more than it
    /// saves.
    pub(super) fn release_value(&self, b: &mut Builder<'_>, value: ValueId) {
        match self.counting {
            Some(_) => {
                where_named(b, value, |b| {
                    let at = object(b, value);
                    b.call(self.release, &[at]);
                });
            }
            None => {
                b.call(self.drop, &[value]);
            }
        }
    }

    pub(super) fn retain_object(&self, b: &mut Builder<'_>, object: Counted) {
        match self.counting {
            Some(counting) => counting.take(b, object, self.retain),
            None => {
                b.call(self.retain, &[object.passed]);
            }
        }
    }

    /// The last reference must also release ownership of any fields or
    /// elements.
    pub(super) fn release_object(&self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        match self.counting {
            Some(counting) => counting.give(b, object, last),
            None => {
                b.call(last, &[object.passed]);
            }
        }
    }

    pub(super) fn consuming_sum(&self, p: &mut Program) -> Option<FunctionId> {
        let add = self.get(Helper::Add)?;
        if self.small_paths == SmallPaths::Call {
            return None;
        }
        let f = declare(p, "nat.take_sum", &[A, A], &[A]);
        p.define(f, |b, args| {
            let sum = b.call_one(add, args);
            self.release_value(b, args[1]);
            self.release_value(b, args[0]);
            b.ret(&[sum]);
        });
        Some(f)
    }

    /// Two immediates below a quarter of the words sum to an immediate, so
    /// only larger or named operands call the helper. On the other path
    /// neither operand has a claim to release.
    pub(super) fn take_sum(
        &self,
        b: &mut Builder<'_>,
        helper: FunctionId,
        a: ValueId,
        c: ValueId,
    ) -> ValueId {
        let x = b.convert(W, a);
        let y = b.convert(W, c);
        let sum = add(b, x, y);
        let both = self.together(b, x, y);
        let both = self.rotated(b, both);
        let slow = b.shift(W, Direction::Down, both, self.top_bit() - 1);
        b.if_(
            slow,
            &[A],
            |b| {
                let result = b.call_one(helper, &[a, c]);
                b.yield_(&[result]);
            },
            |b| {
                let result = b.convert(A, sum);
                b.yield_(&[result]);
            },
        )[0]
    }

    /// Inlining saves a call, which is most of the work for a loop counter.
    pub(super) fn inline(
        &self,
        b: &mut Builder<'_>,
        op: Inline,
        a: ValueId,
        c: ValueId,
    ) -> ValueId {
        let helper = match op {
            Inline::Add => self.require(Helper::Add),
            Inline::Monus => self.require(Helper::Sub),
        };
        if self.small_paths == SmallPaths::Call {
            return b.call_one(helper, &[a, c]);
        }
        let result = A;
        let objects = either_object(b, a, c);
        let called = |b: &mut Builder<'_>| {
            let out = b.call_one(helper, &[a, c]);
            b.yield_(&[out]);
        };
        b.if_(objects, &[result], called, |b| {
            let x = b.convert(W, a);
            let y = b.convert(W, c);
            match op {
                Inline::Add => {
                    let sum = add(b, x, y);
                    let outside = lt(b, sum, x);
                    // Taking `c` back from the sum frees its register at the
                    // sum, where a target can then add in place.
                    let carried = |b: &mut Builder<'_>| {
                        let c = sub(b, sum, x);
                        let c = b.convert(A, c);
                        let out = b.call_one(helper, &[a, c]);
                        b.yield_(&[out]);
                    };
                    let out = b.if_(outside, &[A], carried, |b| {
                        let encoded = b.convert(A, sum);
                        b.yield_(&[encoded]);
                    })[0];
                    b.yield_(&[out]);
                }
                Inline::Monus => {
                    let rest = b.binary(Binary::Monus, x, y);
                    let encoded = b.convert(A, rest);
                    b.yield_(&[encoded]);
                }
            }
        })[0]
    }

    /// An immediate fits after multiplication exactly when, doubled, it is at
    /// most the maximum word divided by the factor.
    pub(super) fn scaled(
        &self,
        b: &mut Builder<'_>,
        a: ValueId,
        c: ValueId,
        other: ValueId,
        factor: u64,
    ) -> ValueId {
        let helper = self.require(Helper::Mul);
        if self.small_paths == SmallPaths::Call || factor == 0 {
            return b.call_one(helper, &[a, c]);
        }
        let top = (self.half - 1) * 2 + 1;
        let x = b.convert(W, other);
        let most = b.constant(W, top / factor / 2);
        let number = self.rotated(b, other);
        let slow = lt(b, most, number);
        b.if_(
            slow,
            &[A],
            |b| {
                let out = b.call_one(helper, &[a, c]);
                b.yield_(&[out]);
            },
            |b| {
                let by = b.constant(W, factor);
                let product = b.binary(Binary::Mul, x, by);
                let encoded = b.convert(A, product);
                b.yield_(&[encoded]);
            },
        )[0]
    }

    /// Two immediates below the square root of half a word multiply to an
    /// immediate, so only larger or named operands call the helper.
    pub(super) fn product(&self, b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
        let helper = self.require(Helper::Mul);
        if self.small_paths == SmallPaths::Call {
            return b.call_one(helper, &[a, c]);
        }
        let root = 1u64 << (self.half.trailing_zeros() / 2);
        let x = b.convert(W, a);
        let y = b.convert(W, c);
        // A named operand sets the low bit of both together, and a large one
        // puts them past twice the root.
        let both = b.binary(Binary::Or, x, y);
        let most = number(b, root - 1);
        let both = self.rotated(b, both);
        let slow = lt(b, most, both);
        b.if_(
            slow,
            &[A],
            |b| {
                let out = b.call_one(helper, &[a, c]);
                b.yield_(&[out]);
            },
            |b| {
                let half_x = b.shift(W, Direction::Down, x, 1);
                let product = b.binary(Binary::Mul, half_x, y);
                let encoded = b.convert(A, product);
                b.yield_(&[encoded]);
            },
        )[0]
    }

    /// Comparing immediates directly leaves a single comparison for a target
    /// branch.
    pub(super) fn compare(
        &self,
        b: &mut Builder<'_>,
        relation: Relation,
        a: ValueId,
        c: ValueId,
    ) -> ValueId {
        if self.small_paths == SmallPaths::Call {
            return self.ordered(b, relation, a, c);
        }
        let objects = either_object(b, a, c);
        b.if_(
            objects,
            &[W],
            |b| {
                let result = self.ordered(b, relation, a, c);
                b.yield_(&[result]);
            },
            |b| {
                let x = b.convert(W, a);
                let y = b.convert(W, c);
                let result = b.compare(relation, x, y);
                b.yield_(&[result]);
            },
        )[0]
    }

    /// `relation` of `a` and `c`, by a call.
    fn ordered(&self, b: &mut Builder<'_>, relation: Relation, a: ValueId, c: ValueId) -> ValueId {
        let order = b.call_one(self.require(Helper::Compare), &[a, c]);
        let expected_order = b.constant(W, u64::from(relation == Relation::Equal));
        b.compare(Relation::Equal, order, expected_order)
    }

    /// `relation` of `a` and `c`, of which the one at `object` is known to be
    /// an object. An immediate is less than it, so only two objects are read.
    pub(super) fn compare_with_object(
        &self,
        b: &mut Builder<'_>,
        relation: Relation,
        a: ValueId,
        c: ValueId,
        object: Side,
    ) -> ValueId {
        if self.small_paths == SmallPaths::Call {
            return self.ordered(b, relation, a, c);
        }
        let (other, below) = match object {
            Side::Left => (c, false),
            Side::Right => (a, relation == Relation::Less),
        };
        let small = is_small(b, other);
        b.if_(
            small,
            &[W],
            |b| {
                let answer = b.constant(W, u64::from(below));
                b.yield_(&[answer]);
            },
            |b| {
                let result = self.ordered(b, relation, a, c);
                b.yield_(&[result]);
            },
        )[0]
    }

    /// `relation` of `a` and `c`, of which those `immediate` names are never
    /// objects. An object is more than every immediate and equal to none,
    /// so nothing is called.
    pub(super) fn compare_with_immediate(
        &self,
        b: &mut Builder<'_>,
        relation: Relation,
        a: ValueId,
        c: ValueId,
        immediate: Immediate,
    ) -> ValueId {
        if relation == Relation::Equal || matches!(immediate, Immediate::Both) {
            let x = b.convert(W, a);
            let y = b.convert(W, c);
            return b.compare(relation, x, y);
        }
        if self.small_paths == SmallPaths::Call {
            return self.compare(b, relation, a, c);
        }
        match immediate {
            Immediate::Left => {
                let (x, y) = (unwrapped(b, a), self.rotated(b, c));
                b.compare(relation, x, y)
            }
            Immediate::Right | Immediate::Both => {
                let limit = b.converted_from(c).and_then(|c| b.constant_value(c));
                if let Some(limit) = limit.filter(|limit| limit.is_power_of_two()) {
                    return self.fits_below(b, a, limit);
                }
                let (x, y) = (self.rotated(b, a), unwrapped(b, c));
                b.compare(relation, x, y)
            }
        }
    }

    /// Whether `value` is less than the immediate whose bits are `limit`, a
    /// power of two: it has none of the bits from that one up, and no tag.
    fn fits_below(&self, b: &mut Builder<'_>, value: ValueId, limit: u64) -> ValueId {
        let word = self.half | (self.half - 1);
        let rest = number(b, !(limit - 2) & word);
        let encoded = b.convert(W, value);
        let rest = b.binary(Binary::And, encoded, rest);
        let none = number(b, 0);
        eq(b, rest, none)
    }

    /// The bits of two encoded numbers together. One known to be an immediate
    /// below a quarter of the words sets neither the tag nor the top bit, so
    /// it is left out.
    fn together(&self, b: &mut Builder<'_>, x: ValueId, y: ValueId) -> ValueId {
        let sets_neither = |value: ValueId| {
            b.constant_value(value)
                .is_some_and(|number| number < self.half && number % 2 == 0)
        };
        match [x, y].map(sets_neither) {
            [_, true] => x,
            [true, false] => y,
            [false, false] => b.binary(Binary::Or, x, y),
        }
    }

    fn top_bit(&self) -> u16 {
        u16::try_from(self.half.ilog2()).expect("a word's bits fit u16")
    }

    /// `value` with its tag moved to the top bit: an immediate's number, and
    /// more than any immediate's for an object.
    fn rotated(&self, b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let encoded = b.convert(W, value);
        let number = b.shift(W, Direction::Down, encoded, 1);
        let tag = b.shift(W, Direction::Up, encoded, self.top_bit());
        b.binary(Binary::Or, number, tag)
    }

    /// Whether a long natural is divided by a power of two with a shift. A
    /// target that calls for a small one too would need both routines.
    pub(super) fn divides_by_shifting(&self) -> bool {
        self.small_paths == SmallPaths::Inline
    }

    /// Division by zero gives a zero quotient and the original dividend as
    /// remainder.
    /// A remainder below half a word can rejoin as an immediate.
    pub(super) fn by_word(
        &self,
        b: &mut Builder<'_>,
        op: Binary,
        CalledDivision { helper, by }: CalledDivision,
        a: ValueId,
        divisor: ValueId,
        remainder: Option<Class>,
    ) -> ValueId {
        if self.small_paths == SmallPaths::Call {
            return b.call_one(helper, &[a, by]);
        }
        let small_a = is_small(b, a);
        if let Some(class) = remainder {
            let remainder = b.if_(
                small_a,
                &[class],
                |b| {
                    let n = unwrapped(b, a);
                    let out = b.binary(op, n, divisor);
                    let kept = b.convert(class, out);
                    b.yield_(&[kept]);
                },
                |b| {
                    let out = b.call_one(helper, &[a, by]);
                    let n = unwrapped(b, out);
                    let kept = b.convert(class, n);
                    b.yield_(&[kept]);
                },
            )[0];
            let number = b.convert(W, remainder);
            return small_word(b, number);
        }
        b.if_(
            small_a,
            &[A],
            |b| {
                let n = unwrapped(b, a);
                let out = b.binary(op, n, divisor);
                let encoded = small_word(b, out);
                b.yield_(&[encoded]);
            },
            |b| {
                let out = b.call_one(helper, &[a, by]);
                b.yield_(&[out]);
            },
        )[0]
    }

    pub(super) fn narrowed(&self, b: &mut Builder<'_>, helper: FunctionId, a: ValueId) -> ValueId {
        if self.small_paths == SmallPaths::Call {
            return b.call_one(helper, &[a]);
        }
        let small_a = is_small(b, a);
        b.if_(
            small_a,
            &[W],
            |b| {
                let n = unwrapped(b, a);
                b.yield_(&[n]);
            },
            |b| {
                let out = b.call_one(helper, &[a]);
                b.yield_(&[out]);
            },
        )[0]
    }

    pub(super) const fn get(&self, helper: Helper) -> Option<FunctionId> {
        self.helpers[helper.index()]
    }

    pub(super) const fn require(&self, helper: Helper) -> FunctionId {
        self.get(helper)
            .expect("requested natural helper was generated")
    }

    const fn insert(&mut self, helper: Helper, function: FunctionId) {
        self.helpers[helper.index()] = Some(function);
    }
}

/// The routine that divides a long natural, and what it is passed as the
/// divisor.
#[derive(Clone, Copy)]
pub(super) struct CalledDivision {
    pub helper: FunctionId,
    pub by: ValueId,
}

/// Which operands of a comparison are known never to be objects.
#[derive(Clone, Copy)]
pub(super) enum Immediate {
    Left,
    Right,
    Both,
}

/// Which operand of a comparison is known to be an object.
#[derive(Clone, Copy)]
pub(super) enum Side {
    Left,
    Right,
}

const A: Class = Class::Address;
const W: Class = Class::Word;

impl Config {
    pub(super) const fn layout(self) -> super::Layout {
        super::Layout {
            word_bits: self.word_bits,
        }
    }

    fn checked(self) -> Result<(usize, u64), String> {
        if !matches!(self.word_bits, 16 | 32 | 64) {
            return Err("natural runtime needs a 16, 32, or 64 bit word".to_owned());
        }
        let bytes = usize::from(self.word_bits / 8);
        let max = u64::MAX >> (64 - self.word_bits);
        let heap_bytes = match self.heap {
            Heap::Requested { first_bytes } | Heap::Mapped { first_bytes } => first_bytes,
            Heap::Globals { bytes } => bytes,
            Heap::Owned => return Ok((bytes, max)),
        };
        if heap_bytes < 4 * bytes
            || !heap_bytes.is_multiple_of(bytes)
            || !u64::try_from(heap_bytes).is_ok_and(|n| n <= max)
            || u32::try_from(heap_bytes).is_err()
        {
            return Err(
                "natural heap must fit a word, be word-aligned, and hold a header and digit"
                    .to_owned(),
            );
        }
        Ok((bytes, max))
    }
}

fn header(bytes: &mut [u8], at: usize, value: u64, word: usize) {
    bytes[at * word..(at + 1) * word].copy_from_slice(&value.to_le_bytes()[..word]);
}

/// Append an immortal natural in the runtime representation.
///
/// # Errors
/// If the configuration or object size does not fit the target.
pub(super) fn constant(
    program: &mut Program,
    config: Config,
    magnitude: &BigUint,
) -> Result<DataId, String> {
    let (word, max) = config.checked()?;
    let mut digits = magnitude.to_bytes_le();
    while digits.last() == Some(&0) {
        digits.pop();
    }
    let count = digits.len().div_ceil(word);
    digits.resize(count * word, 0);
    let size = count
        .checked_add(3)
        .and_then(|n| n.checked_mul(word))
        .ok_or_else(|| "natural constant is too large".to_owned())?;
    if !u64::try_from(size).is_ok_and(|n| n <= max) || u32::try_from(size).is_err() {
        return Err("natural constant does not fit the target address space".to_owned());
    }
    let padding = (word - program.data().len() % word) % word;
    if program
        .data()
        .len()
        .checked_add(padding)
        .and_then(|n| n.checked_add(size))
        .is_none_or(|n| u32::try_from(n).is_err())
    {
        return Err("natural constants exceed the data pool".to_owned());
    }
    program.bind_layout(config.layout())?;
    if padding != 0 {
        program.intern(&vec![0; padding]);
    }
    let mut bytes = vec![0; size];
    header(&mut bytes, 0, size64(size), word);
    header(&mut bytes, 1, max, word);
    header(&mut bytes, 2, size64(count), word);
    bytes[3 * word..3 * word + digits.len()].copy_from_slice(&digits);
    Ok(program.intern(&bytes))
}

fn size64(n: usize) -> u64 {
    u64::try_from(n).expect("a checked pool size fits u64")
}

fn number(b: &mut Builder<'_>, n: u64) -> ValueId {
    b.constant(W, n)
}

fn add(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.binary(Binary::Add, a, c)
}

fn sub(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.binary(Binary::Sub, a, c)
}

fn eq(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.compare(Relation::Equal, a, c)
}

fn lt(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    b.compare(Relation::Less, a, c)
}

fn address(b: &mut Builder<'_>, base: ValueId, offset: ValueId) -> ValueId {
    let base = b.convert(W, base);
    let at = add(b, base, offset);
    b.convert(A, at)
}

fn length(b: &mut Builder<'_>, a: ValueId) -> ValueId {
    b.load(Width::Word, a, Offset::Words(2))
}

fn set_length(b: &mut Builder<'_>, a: ValueId, n: ValueId) {
    b.store(Width::Word, a, Offset::Words(2), n);
}

fn digit_address(b: &mut Builder<'_>, a: ValueId, i: ValueId, word: usize) -> ValueId {
    let bytes = number(b, size64(word));
    let offset = b.binary(Binary::Mul, i, bytes);
    let header = number(b, size64(3 * word));
    let offset = add(b, offset, header);
    address(b, a, offset)
}

fn read_digit(b: &mut Builder<'_>, a: ValueId, i: ValueId, word: usize) -> ValueId {
    let at = digit_address(b, a, i, word);
    b.load(Width::Word, at, Offset::Bytes(0))
}

fn write_digit(b: &mut Builder<'_>, a: ValueId, i: ValueId, v: ValueId, word: usize) {
    let at = digit_address(b, a, i, word);
    b.store(Width::Word, at, Offset::Bytes(0), v);
}

fn word_bits(word: usize) -> u16 {
    u16::try_from(word * 8).expect("a word's bits fit u16")
}

fn declare(p: &mut Program, name: &str, params: &[Class], result: &[Class]) -> FunctionId {
    let f = p.declare(name, params, result);
    p.mark_cold(f);
    f
}

/// Append the requested arithmetic routines within the narrowest target's ABI.
///
/// # Errors
/// If the heap configuration is invalid. The target must provide nonreturning
/// `exit(word)`.
#[expect(
    clippy::too_many_lines,
    reason = "the library is generated in the order its routines depend on one another"
)]
/// `cells` is what word 0 of a counted cell holds, where a program builds
/// any that the allocator gives a block of its own. `sweep` gives back
/// the runs of cells found empty, where cells are kept in runs.
pub(super) fn append(
    program: &mut Program,
    config: Config,
    needs: Needs,
    cells: Option<SizeWord>,
    sweep: Option<FunctionId>,
) -> Result<Library, String> {
    let sizes = cells.unwrap_or_default();
    let (word, max) = config.checked()?;
    let half = half(config.word_bits);
    let empty = constant(program, config, &BigUint::default())?;
    let arithmetic = Helper::ALL.into_iter().any(|helper| {
        needs.contains(helper) && !matches!(helper, Helper::Compare | Helper::ToWord)
    });
    // Without an allocator, no block is ever given back.
    let classes = (arithmetic && (config.size_classes || config.heap.is_requested()))
        .then(|| SizeClasses::append(program, word, max, sizes, config.heap));
    let (
        CountRoutines {
            retain,
            release,
            fail,
        },
        mapped,
    ) = claims(program, config, classes, sizes);
    let mut library = Library {
        heap_entry: None,
        retain,
        release,
        fail,
        keep: unless_small(program, "nat.keep", retain),
        drop: unless_small(program, "nat.drop", release),
        small_paths: SmallPaths::from_config(config),
        counting: (config.reference_counts == ReferenceCounts::Inline).then_some(Counting {
            immortal: max,
            fail,
        }),
        half,
        shared_cell: None,
        free: classes.and_then(|classes| classes.free),
        requested: None,
        helpers: [None; Helper::ALL.len()],
    };
    let narrow = (arithmetic || needs.contains(Helper::ToWord)).then(|| narrowing(program, word));
    let compare = (needs.contains(Helper::Compare)
        || [Helper::Sub, Helper::Div, Helper::Mod]
            .into_iter()
            .any(|h| needs.contains(h)))
    .then(|| comparison(program, word));
    if let Some(compare) = compare
        && needs.contains(Helper::Compare)
    {
        library.insert(Helper::Compare, comparing(program, compare));
    }
    if let Some(narrow) = narrow
        && needs.contains(Helper::ToWord)
    {
        library.insert(Helper::ToWord, lowering(program, narrow));
    }
    if arithmetic {
        let arena = Arena {
            word,
            max,
            empty,
            fail,
            cells,
        };
        let allocator = match (config.heap, classes) {
            (Heap::Requested { first_bytes } | Heap::Mapped { first_bytes }, Some(classes)) => {
                requested(program, first_bytes, arena, classes, sweep, mapped)
            }
            _ => allocator(program, config.heap, arena, classes, sweep)?,
        };
        library.requested = allocator.requested;
        let alloc = allocator.allocate;
        library.heap_entry = Some(alloc);
        if needs.contains(Helper::Allocate) {
            library.insert(Helper::Allocate, alloc);
        }
        let listed = classes.filter(|_| allocator.search.is_some());
        library.shared_cell = match (cells, listed) {
            (Some(SizeWord::Shared { size }), Some(classes)) => Some(CellBlocks::Listed(
                cell_blocks(program, allocator, classes, arena, size),
            )),
            (Some(SizeWord::Shared { .. }), None) if config.word_bits == 16 => {
                Some(CellBlocks::InPlace(alloc))
            }
            (Some(SizeWord::Shared { .. }), None) => {
                Some(CellBlocks::Marked(marked_cell_blocks(program, alloc)))
            }
            // A cell's block is as large as its size's list's: asked for by
            // its size, one from the list is taken with nothing to check.
            (Some(SizeWord::Whole), Some(classes)) => Some(CellBlocks::Listed(cell_blocks(
                program, allocator, classes, arena, max,
            ))),
            (Some(SizeWord::Whole) | None, _) => None,
        };
        // This limit is the heap less its header, or a quarter of the address
        // space
        // when the heap grows.
        let most = match config.heap {
            Heap::Requested { .. } | Heap::Mapped { .. } | Heap::Owned => max / 4,
            Heap::Globals { bytes } => size64(bytes - 3 * word),
        } / size64(word);
        let digits = digits_allocation(program, alloc, fail, word, most);
        let trim = trimming(program, word);
        let narrow = narrow.expect("arithmetic reads a small result back as a word");
        let finish = finishing(program, trim, narrow, release, half);
        let boxed = boxing(program, digits, trim, word);
        let required = if config.digit_runs {
            required_runs(needs)
        } else {
            Vec::new()
        };
        let runs = Runs::append(program, &required, word);
        // Only routines producing new objects use global operand scratch space.
        let fresh = [
            Helper::Add,
            Helper::Sub,
            Helper::Mul,
            Helper::And,
            Helper::Or,
            Helper::Xor,
        ];
        let scratch = (config.inline_small && fresh.into_iter().any(|h| needs.contains(h)))
            .then(|| [(); 2].map(|()| scratch_object(program, word)));
        let storage = Storage {
            word,
            most,
            half,
            alloc: digits,
            finish,
            fail,
            boxed,
            release,
            runs,
            scratch,
        };
        storage.append(program, needs, compare, &mut library);
        storage.append_bitwise(program, needs, &mut library);
        storage.append_shifts(program, needs, &mut library);
    }
    Ok(library)
}

/// Scratch objects have no reference count or release operation.
fn scratch_object(p: &mut Program, word: usize) -> DataId {
    let padding = (word - p.globals().len() % word) % word;
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
    let mut bytes = vec![0; 4 * word];
    header(&mut bytes, 0, size64(4 * word), word);
    p.global(&bytes)
}

/// Without a target run for the first product row, a second loop would
/// duplicate the loop that adds the later rows.
fn required_runs(needs: Needs) -> Vec<Run> {
    let mut runs = Vec::new();
    for (helper, dependencies) in [
        (Helper::Add, &[Run::Add][..]),
        (Helper::Sub, &[Run::Sub]),
        (Helper::Mul, &[Run::MulAdd]),
        (Helper::Div, &[Run::MulSub, Run::Add]),
        (Helper::Mod, &[Run::MulSub, Run::Add]),
    ] {
        if needs.contains(helper) {
            runs.extend_from_slice(dependencies);
        }
    }
    let products = [Helper::Mul, Helper::Div, Helper::Mod];
    if products.into_iter().any(|h| needs.contains(h)) {
        runs.push(Run::Mul);
    }
    runs
}

pub(super) const fn half(word_bits: u16) -> u64 {
    1 << (word_bits - 1)
}

/// Requires `n` to be below `half`.
fn small(b: &mut Builder<'_>, n: u64) -> ValueId {
    let encoded = number(b, 2 * n);
    b.convert(A, encoded)
}

/// Requires the input to be below `half`.
fn small_word(b: &mut Builder<'_>, n: ValueId) -> ValueId {
    let doubled = b.shift(W, Direction::Up, n, 1);
    b.convert(A, doubled)
}

fn is_small(b: &mut Builder<'_>, value: ValueId) -> ValueId {
    let encoded = b.convert(W, value);
    let bit = b.convert(Class::fixed(1), encoded);
    let zero = number(b, 0);
    eq(b, bit, zero)
}

fn is_object(b: &mut Builder<'_>, value: ValueId) -> ValueId {
    let encoded = b.convert(W, value);
    b.convert(Class::fixed(1), encoded)
}

fn either_object(b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
    let named_a = is_object(b, a);
    let named_c = is_object(b, c);
    let named_a = b.convert(W, named_a);
    add(b, named_a, named_c)
}

fn object(b: &mut Builder<'_>, handle: ValueId) -> ValueId {
    let encoded = b.convert(W, handle);
    let one = number(b, 1);
    let at = sub(b, encoded, one);
    b.convert(A, at)
}

fn where_named(b: &mut Builder<'_>, value: ValueId, then: impl FnOnce(&mut Builder<'_>)) {
    let named = is_object(b, value);
    b.when(named, then);
}

fn handle(b: &mut Builder<'_>, address: ValueId) -> ValueId {
    let encoded = b.convert(W, address);
    let one = number(b, 1);
    let named = add(b, encoded, one);
    b.convert(A, named)
}

pub(super) fn unwrapped(b: &mut Builder<'_>, value: ValueId) -> ValueId {
    let encoded = b.convert(W, value);
    b.shift(W, Direction::Down, encoded, 1)
}

/// Immediate naturals hold no ownership.
fn unless_small(program: &mut Program, name: &str, count: FunctionId) -> FunctionId {
    let f = declare(program, name, &[A], &[]);
    program.define(f, |b, args| {
        let value = args[0];
        let named = is_object(b, value);
        b.when(named, |b| {
            let at = object(b, value);
            b.call(count, &[at]);
        });
        b.ret(&[]);
    });
    f
}

/// Where large blocks are mapped, the last release unmaps one.
fn claims(
    program: &mut Program,
    config: Config,
    classes: Option<SizeClasses>,
    sizes: SizeWord,
) -> (CountRoutines, Option<Mapped>) {
    let max = u64::MAX >> (64 - config.word_bits);
    let exit = program.external("exit!", &[W], super::Returns::Never);
    let fail = program.declare_never("nat.fail", &[]);
    program.define(fail, |b, _| {
        let status = number(b, 2);
        b.call(exit, &[status]);
    });
    let mapped = matches!(config.heap, Heap::Mapped { .. })
        .then(|| Mapped::append(program, u64::from(config.word_bits / 8), max, fail));
    let retain = declare(program, "nat.retain", &[A], &[A]);
    let release = declare(program, "nat.release", &[A], &[]);
    let routines = CountRoutines {
        retain,
        release,
        fail,
    };
    counting(program, routines, max, classes, sizes, mapped);
    (routines, mapped)
}

#[derive(Clone, Copy)]
struct Storage {
    word: usize,
    /// The digit limit must be checked before calculating the allocation size.
    most: u64,
    half: u64,
    /// Objects must lie in the lower half of the address space.
    alloc: FunctionId,
    finish: FunctionId,
    fail: FunctionId,
    boxed: FunctionId,
    release: FunctionId,
    runs: Runs,
    /// Each operand of a routine producing a new object has its own immortal
    /// scratch object.
    scratch: Option<[DataId; 2]>,
}

impl Storage {
    fn append(self, p: &mut Program, needs: Needs, compare: Option<FunctionId>, lib: &mut Library) {
        if needs.contains(Helper::FromWord) {
            lib.insert(Helper::FromWord, promotion(p, self));
        }
        let divides = [Helper::Div, Helper::Mod, Helper::DivWord, Helper::ModWord]
            .into_iter()
            .any(|h| needs.contains(h));
        let divisions = divides.then(|| Divisions::append(p, self));
        for (helper, result) in [
            (Helper::DivWord, DivisionResult::Quotient),
            (Helper::ModWord, DivisionResult::Remainder),
        ] {
            if needs.contains(helper) {
                let divisions = divisions.expect("a division has its short division");
                lib.insert(
                    helper,
                    Self::by_word(p, divisions.short, result, lib.retain),
                );
            }
        }
        if needs.contains(Helper::Mul) {
            let objects = multiplication(p, self);
            lib.insert(Helper::Mul, self.product(p, objects));
        }
        if [Helper::Add, Helper::Sub, Helper::Div, Helper::Mod]
            .into_iter()
            .any(|h| needs.contains(h))
        {
            if needs.contains(Helper::Add) {
                let objects = addition(p, self);
                lib.insert(Helper::Add, self.sum(p, objects));
            }
            if [Helper::Sub, Helper::Div, Helper::Mod]
                .into_iter()
                .any(|h| needs.contains(h))
            {
                let compare = compare.expect("subtraction and division compare digits");
                self.append_subdivision(p, needs, lib, compare, divisions);
            }
        }
    }

    fn append_shifts(self, p: &mut Program, needs: Needs, lib: &mut Library) {
        let shifts = [
            (Helper::ShiftUp, Direction::Up),
            (Helper::ShiftDown, Direction::Down),
        ];
        if !shifts.iter().any(|&(helper, _)| needs.contains(helper)) {
            return;
        }
        for (helper, direction) in shifts {
            if needs.contains(helper) {
                let objects = shifting_digits(p, self, direction);
                lib.insert(helper, self.shift(p, objects, direction));
            }
        }
    }

    fn append_bitwise(self, p: &mut Program, needs: Needs, lib: &mut Library) {
        let bitwise = [
            (Helper::And, Binary::And, "and"),
            (Helper::Or, Binary::Or, "or"),
            (Helper::Xor, Binary::Xor, "xor"),
        ];
        if !bitwise.iter().any(|&(helper, ..)| needs.contains(helper)) {
            return;
        }
        let digit = digit_reader(p, self.word);
        for (helper, op, name) in bitwise {
            if needs.contains(helper) {
                let objects = bitwise_digits(p, self, digit, op, name);
                lib.insert(helper, self.bitwise(p, objects, op, name));
            }
        }
    }

    fn append_subdivision(
        self,
        p: &mut Program,
        needs: Needs,
        lib: &mut Library,
        compare: FunctionId,
        divisions: Option<Divisions>,
    ) {
        if needs.contains(Helper::Sub) {
            let objects = monus(p, self, compare);
            lib.insert(Helper::Sub, self.difference(p, objects));
        }
        if needs.contains(Helper::Div) || needs.contains(Helper::Mod) {
            let divisions = divisions.expect("a division has its short division");
            let divmod = division(p, self, compare, lib.retain, divisions);
            if needs.contains(Helper::Div) {
                lib.insert(
                    Helper::Div,
                    self.quotient(p, divmod, DivisionResult::Quotient),
                );
            }
            if needs.contains(Helper::Mod) {
                lib.insert(
                    Helper::Mod,
                    self.quotient(p, divmod, DivisionResult::Remainder),
                );
            }
        }
    }
}

/// A remainder returned for division by zero is owned even though the input is
/// borrowed.
fn divide_by_zero_result(
    b: &mut Builder<'_>,
    a: ValueId,
    small_a: ValueId,
    result: DivisionResult,
    retain: FunctionId,
) -> ValueId {
    match result {
        DivisionResult::Quotient => small(b, 0),
        DivisionResult::Remainder => {
            b.unless(small_a, |b| {
                let at = object(b, a);
                b.call(retain, &[at]);
            });
            a
        }
    }
}

/// The callback must terminate its arm.
fn both_small(
    b: &mut Builder<'_>,
    a: ValueId,
    c: ValueId,
    then: impl FnOnce(&mut Builder<'_>, ValueId, ValueId),
) {
    let objects = either_object(b, a, c);
    b.exit_unless(objects, |b| {
        let x = unwrapped(b, a);
        let y = unwrapped(b, c);
        then(b, x, y);
    });
}

/// The comparison result is zero for less, one for equal, and two for greater.
fn comparing(p: &mut Program, objects: FunctionId) -> FunctionId {
    let f = declare(p, "nat.compare", &[A, A], &[W]);
    p.define(f, |b, args| {
        let (a, c) = (args[0], args[1]);
        let small_a = is_small(b, a);
        let small_c = is_small(b, c);
        b.exit_if(small_a, |b| {
            b.if_(
                small_c,
                &[],
                |b| {
                    let x = b.convert(W, a);
                    let y = b.convert(W, c);
                    let less = lt(b, x, y);
                    let same = eq(b, x, y);
                    let one = number(b, 1);
                    let apart = b.binary(Binary::Sub, one, same);
                    let up = add(b, one, apart);
                    let order = b.binary(Binary::Sub, up, less);
                    let order = b.binary(Binary::Sub, order, less);
                    b.ret(&[order]);
                },
                |b| {
                    let less = number(b, 0);
                    b.ret(&[less]);
                },
            );
        });
        b.exit_if(small_c, |b| {
            let greater = number(b, 2);
            b.ret(&[greater]);
        });
        let named = [a, c].map(|value| object(b, value));
        let order = b.call_one(objects, &named);
        b.ret(&[order]);
    });
    f
}

fn lowering(p: &mut Program, objects: FunctionId) -> FunctionId {
    let f = declare(p, "nat.to_word", &[A], &[W]);
    p.define(f, |b, args| {
        let a = args[0];
        let small_a = is_small(b, a);
        b.exit_if(small_a, |b| {
            let n = unwrapped(b, a);
            b.ret(&[n]);
        });
        let a = object(b, a);
        let out = b.call_one(objects, &[a]);
        b.ret(&[out]);
    });
    f
}

fn promotion(p: &mut Program, storage: Storage) -> FunctionId {
    let Storage { half, boxed, .. } = storage;
    let f = declare(p, "nat.from_word", &[W], &[A]);
    p.define(f, |b, args| {
        let value = args[0];
        let top = number(b, half);
        let fits = lt(b, value, top);
        b.exit_if(fits, |b| {
            let encoded = small_word(b, value);
            b.ret(&[encoded]);
        });
        let out = b.call_one(boxed, &[value]);
        let out = handle(b, out);
        b.ret(&[out]);
    });
    f
}

fn narrowing(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.to_word_digits", &[A], &[W]);
    p.define(f, |b, args| {
        let a = args[0];
        let len = length(b, a);
        let zero = number(b, 0);
        let empty = eq(b, len, zero);
        let out = b.if_(
            empty,
            &[W],
            |b| b.yield_(&[zero]),
            |b| {
                let low = read_digit(b, a, zero, word);
                b.yield_(&[low]);
            },
        )[0];
        b.ret(&[out]);
    });
    f
}
