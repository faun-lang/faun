//! Shared machine IR for natural arithmetic.
//!
//! A natural is one word, and its low bit says which of two forms it has:
//!
//! - An immediate holds a small number, doubled, so its low bit is zero. Sums
//!   and remainders of immediates need no adjustment, since `2a + 2b` is
//!   `2(a + b)`.
//! - A handle has a low bit of one. It is the address of an object plus one.
//!
//! An object starts with three words: its block's size, its reference count and
//! its number of digits. The digits follow, least significant first, each a
//! target word. The highest digit is not zero. An object in the image has a
//! count of all ones, which never changes.
//!
//! The routines borrow their operands and return owned results. Retaining an
//! object requires that it is live, and releasing one requires a claim to it.
//! Division uses Knuth's algorithm D.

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

/// The source of the memory that the runtime allocates from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Heap {
    /// The program asks the target for memory with `grow` as the heap fills.
    /// The first request is for at least `first_bytes`.
    Requested { first_bytes: usize },
    /// Like [`Self::Requested`], but a block too large for the heap gets a
    /// mapping of its own, through the target's `map`, `unmap` and `remap`.
    Mapped { first_bytes: usize },
    /// The heap and the stack share the memory that the image leaves free. The
    /// target's `heap_start` and `heap_bytes` give the heap's part.
    Owned,
    /// The heap is an array of `bytes` in the globals, where a test can read
    /// it.
    Globals { bytes: usize },
}

impl Heap {
    pub(super) const fn is_requested(self) -> bool {
        matches!(self, Self::Requested { .. } | Self::Mapped { .. })
    }

    /// Returns this heap without mappings, for a program that never asks for a
    /// block large enough to be mapped.
    #[must_use]
    pub const fn unmapped(self) -> Self {
        match self {
            Self::Mapped { first_bytes } => Self::Requested { first_bytes },
            other => other,
        }
    }
}

/// The addresses at which the processor can load or store a word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordAccess {
    Anywhere,
    /// An address that isn't a multiple of the word's size faults.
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
    /// Whether to inline the arithmetic on immediates. This speeds up loop
    /// counters and makes the code larger.
    pub inline_small: bool,
    /// Inlining the counting speeds up changes of ownership and makes the code
    /// larger.
    pub reference_counts: ReferenceCounts,
    /// Whether to add the routines for joining lists.
    ///
    /// When a program prepends repeatedly, they grow the second list at its
    /// front, which bounds the copying. The target must be able to pass six
    /// arguments and return two results.
    pub join_routines: bool,
    /// Whether the target provides the routines in [`DIGIT_RUNS`], which can
    /// keep the carry between digits in the processor's flags.
    pub digit_runs: bool,
    /// Whether to keep a list of free blocks for each small size.
    ///
    /// The allocator then takes one without scanning the live blocks, and uses
    /// the free blocks before the heap grows. A heap that grows always has
    /// these lists.
    pub size_classes: bool,
    pub word_access: WordAccess,
    /// The copies that the target can do with block instructions. The runtime
    /// calls `seq.move` for the others.
    pub blocks: super::block::Native,
}

/// A routine of the natural runtime. The runtime contains only the routines
/// that the program needs.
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

/// Code that counts claims in place, without a call.
///
/// An object in the image has a count of all ones, called immortal, which never
/// changes. The code tests for it, so such an object needs no call either. A
/// routine is called only if the last claim is released, or if the count is
/// zero because the object was already freed.
#[derive(Clone, Copy, Debug)]
pub(super) struct Counting {
    immortal: u64,
    /// Called when a claim is taken to a freed object. It never returns.
    fail: FunctionId,
}

/// An object with a reference count. The count is at the offset `count` from
/// the address `at`. `passed` is the argument for the routine that handles the
/// last claim.
#[derive(Clone, Copy)]
pub(super) struct Counted {
    pub at: ValueId,
    pub count: Offset,
    pub passed: ValueId,
}

impl Counted {
    /// A block whose value is its own address, with its count in word 1.
    pub(super) const fn block(at: ValueId) -> Self {
        Self {
            at,
            count: Offset::Words(1),
            passed: at,
        }
    }
}

impl Counting {
    /// Takes a claim to `object` by adding one to its count, unless the count
    /// is immortal.
    ///
    /// One unsigned comparison finds both special cases. An immortal count plus
    /// one wraps to zero, and a freed object's count plus one is one. A freed
    /// object then calls `fail`. A count one below immortal becomes immortal,
    /// as it does in the retain routine.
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

    /// Gives up a claim to `object`.
    ///
    /// The last claim is the most common case, so the code tests for it first
    /// and calls `last`. A freed object's count of zero also goes to `last`,
    /// which fails. Any other count goes down by one, unless it is immortal.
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

    /// Gives up a claim to `object`. Returns what `last` does if it may have
    /// been the last claim, and `otherwise` if not.
    pub(super) fn give_or(
        self,
        b: &mut Builder<'_>,
        object: Counted,
        otherwise: ValueId,
        last: impl FnOnce(&mut Builder<'_>) -> ValueId,
    ) -> ValueId {
        let refs = b.load(Width::Word, object.at, object.count);
        let ended = Self::is_ended(b, refs);
        b.if_(
            ended,
            &[Class::Word],
            |b| {
                let result = last(b);
                b.yield_(&[result]);
            },
            |b| {
                self.count_down(b, object, refs);
                b.yield_(&[otherwise]);
            },
        )[0]
    }

    /// Gives up a claim to `object`. If it may have been the last claim, runs
    /// `last`, which must close its region.
    pub(super) fn give_or_exit(
        self,
        b: &mut Builder<'_>,
        object: Counted,
        last: impl FnOnce(&mut Builder<'_>),
    ) {
        let refs = b.load(Width::Word, object.at, object.count);
        let ended = Self::is_ended(b, refs);
        b.exit_if(ended, last);
        self.count_down(b, object, refs);
    }

    /// Does the same as [`Self::give`]. The code for replacing a list element
    /// calls it.
    pub(super) fn give_held(self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        self.give(b, object, last);
    }

    /// Does the same as [`Self::give`], and then returns from the routine.
    ///
    /// The call to `last` is a tail call. A release that recurses into its last
    /// child therefore uses no stack for that child.
    pub(super) fn give_and_return(self, b: &mut Builder<'_>, object: Counted, last: FunctionId) {
        self.give_or_exit(b, object, |b| b.tail_call(last, &[object.passed]));
        b.ret(&[]);
    }

    /// Returns whether a count is one, for the last claim, or zero, for a freed
    /// object.
    fn is_ended(b: &mut Builder<'_>, refs: ValueId) -> ValueId {
        let two = number(b, 2);
        lt(b, refs, two)
    }

    /// Stores the count of `object` minus one, unless it is immortal. The
    /// current count is `refs`, which must be at least two.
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

/// The routines of the natural runtime in one program. For a tagged natural,
/// use [`Library::retain_value`] and [`Library::release_value`].
#[derive(Clone, Debug)]
pub(super) struct Library {
    /// The allocator, if the program has one. Arithmetic can need it even if
    /// the program doesn't ask for [`Helper::Allocate`].
    pub(super) heap_entry: Option<FunctionId>,
    pub retain: FunctionId,
    pub release: FunctionId,
    pub fail: FunctionId,
    /// Retains a natural, whether or not it is an object. Sharing this routine
    /// makes each call site smaller.
    keep: FunctionId,
    drop: FunctionId,
    small_paths: SmallPaths,
    pub counting: Option<Counting>,
    pub half: u64,
    /// The allocator for cells that keep other data beside the size in word 0,
    /// if the program has such cells.
    pub shared_cell: Option<CellBlocks>,
    /// The routine that frees a block, if the heap grows.
    pub free: Option<FunctionId>,
    requested: Option<Requested>,
    helpers: [Option<FunctionId>; Helper::ALL.len()],
}

impl Library {
    /// Defines `nat.extend(block, cap)`, which makes a block in use larger, if
    /// the heap grows.
    pub(super) fn define_extend(&self, program: &mut Program) -> Option<FunctionId> {
        self.requested.map(|heap| heap.extending(program))
    }

    /// Frees the block at `block`. Its word 0 must hold only its size.
    pub(super) fn give(&self, b: &mut Builder<'_>, block: ValueId) {
        give(b, self.free, block);
    }

    pub(super) fn small(&self, b: &mut Builder<'_>, n: u64) -> Option<ValueId> {
        (n < self.half).then(|| small(b, n))
    }

    /// Encodes `n`, which must be below half a word's range, as an immediate.
    pub(super) fn small_word(b: &mut Builder<'_>, n: ValueId) -> ValueId {
        small_word(b, n)
    }

    /// Converts a word to a natural. Most words are small enough for an
    /// immediate, so that case is inlined.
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
            // The count itself isn't inlined here. In programs that retain many
            // naturals, those checks were most of the code.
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

    /// Releases a natural. Few naturals are objects, so inlining the count
    /// would cost more than it saves.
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

    /// Releases a claim to `object`. `last` is called for the last claim, and
    /// must also release the object's fields or elements.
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

    /// Adds two naturals, taking over the claims to both.
    ///
    /// Two immediates below a quarter of the word's range have a sum that is
    /// also an immediate. Neither has a claim to release, so that path is
    /// inlined. Anything else calls `helper`.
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

    /// Adds or subtracts two naturals. For a loop counter, the call would be
    /// most of the work, so the case of two immediates is inlined.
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
                    // Recomputing `c` from the sum means that its register is
                    // free after the addition. A target can then add in place.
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

    /// Multiplies a natural by the constant `factor`. The operands `a` and `c`
    /// are `other` and the factor, in either order.
    ///
    /// The product of an immediate is itself an immediate if the doubled number
    /// is at most the largest word divided by the factor. That case is inlined.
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

    /// Multiplies two naturals. If both are immediates below the square root of
    /// half a word's range, the product is an immediate and needs no call.
    pub(super) fn product(&self, b: &mut Builder<'_>, a: ValueId, c: ValueId) -> ValueId {
        let helper = self.require(Helper::Mul);
        if self.small_paths == SmallPaths::Call {
            return b.call_one(helper, &[a, c]);
        }
        let root = 1u64 << (self.half.trailing_zeros() / 2);
        let x = b.convert(W, a);
        let y = b.convert(W, c);
        // Rotating moves the low bit to the top. A handle sets that bit, so
        // after the rotation it is above `most`, like any number that is too
        // large.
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

    /// Compares two naturals. Two immediates are compared directly, which
    /// leaves one comparison for a target to branch on.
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

    fn ordered(&self, b: &mut Builder<'_>, relation: Relation, a: ValueId, c: ValueId) -> ValueId {
        let order = b.call_one(self.require(Helper::Compare), &[a, c]);
        let expected_order = b.constant(W, u64::from(relation == Relation::Equal));
        b.compare(Relation::Equal, order, expected_order)
    }

    /// Compares `a` and `c` when the one on the side `object` is known to be an
    /// object. An immediate is always less than an object, so inlined code
    /// calls the routine only if both are objects.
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

    /// Compares `a` and `c` when the operands named by `immediate` are never
    /// objects. An object is greater than every immediate and equal to none, so
    /// inlined code needs no call.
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

    /// Returns whether `value` is less than the immediate whose encoding is
    /// `limit`, a power of two. This is true if `value` has no bit set at or
    /// above that one, and no tag.
    fn fits_below(&self, b: &mut Builder<'_>, value: ValueId, limit: u64) -> ValueId {
        let word = self.half | (self.half - 1);
        let rest = number(b, !(limit - 2) & word);
        let encoded = b.convert(W, value);
        let rest = b.binary(Binary::And, encoded, rest);
        let none = number(b, 0);
        eq(b, rest, none)
    }

    /// Combines the bits of two encoded numbers, to test both for a tag or a
    /// top bit at once. A constant immediate below a quarter of the word's
    /// range has neither bit set, so it is left out.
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

    /// Rotates `value` right by one bit, so that its tag becomes the top bit.
    /// An immediate becomes its number, and a handle becomes greater than any
    /// immediate's number.
    fn rotated(&self, b: &mut Builder<'_>, value: ValueId) -> ValueId {
        let encoded = b.convert(W, value);
        let number = b.shift(W, Direction::Down, encoded, 1);
        let tag = b.shift(W, Direction::Up, encoded, self.top_bit());
        b.binary(Binary::Or, number, tag)
    }

    /// Divides a natural by a word. Dividing by zero gives a quotient of zero,
    /// and a remainder equal to the dividend.
    ///
    /// `remainder` is given if every remainder is below half a word's range. It
    /// is the class that holds the remainder, which is then encoded as an
    /// immediate.
    pub(super) fn by_word(
        &self,
        b: &mut Builder<'_>,
        op: Binary,
        helper: FunctionId,
        a: ValueId,
        divisor: ValueId,
        remainder: Option<Class>,
    ) -> ValueId {
        if self.small_paths == SmallPaths::Call {
            return b.call_one(helper, &[a, divisor]);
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
                    let out = b.call_one(helper, &[a, divisor]);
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
                let out = b.call_one(helper, &[a, divisor]);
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

/// The operands of a comparison that are known never to be objects.
#[derive(Clone, Copy)]
pub(super) enum Immediate {
    Left,
    Right,
    Both,
}

/// The operand of a comparison that is known to be an object.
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

/// Appends the object for a constant natural to the program's data. Its count
/// is immortal.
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

/// Appends the natural routines that `needs` names, and those that they call.
///
/// Their signatures fit the calling convention of the narrowest target. The
/// target must provide `exit!(word)`, which never returns.
///
/// `cells` is the content of word 0 of a counted cell, if the program builds
/// cells that get their own block from the allocator. If cells are kept in
/// runs, `sweep` frees the runs in which every cell is free.
///
/// # Errors
/// If the heap configuration is invalid.
#[expect(
    clippy::too_many_lines,
    reason = "the library is generated in the order its routines depend on one another"
)]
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
    // A program without an allocator never frees a block, so it needs no lists.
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
            // Every block on a size list has exactly that list's size. A cell
            // asks for its size, so a block from the list needs no check.
            (Some(SizeWord::Whole), Some(classes)) => Some(CellBlocks::Listed(cell_blocks(
                program, allocator, classes, arena, max,
            ))),
            (Some(SizeWord::Whole) | None, _) => None,
        };
        // The most digits an object can have. In a fixed heap in the globals,
        // it is the heap less a header. Otherwise it is a quarter of the
        // address space.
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
        // These routines always return a new object, so they can read an
        // immediate operand from a scratch object in the globals.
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

/// Adds a global object with room for one digit. A routine that expects an
/// object can read an immediate from it. The object is never counted or
/// released.
fn scratch_object(p: &mut Program, word: usize) -> DataId {
    let padding = (word - p.globals().len() % word) % word;
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
    let mut bytes = vec![0; 4 * word];
    header(&mut bytes, 0, size64(4 * word), word);
    p.global(&bytes)
}

/// Returns the digit loops that the needed routines use.
///
/// The first row of a product has a loop of its own, [`Run::Mul`], only if the
/// target provides one. Otherwise it would duplicate the loop that adds the
/// later rows.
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

/// Encodes `n`, which must be below `half`, as an immediate.
fn small(b: &mut Builder<'_>, n: u64) -> ValueId {
    let encoded = number(b, 2 * n);
    b.convert(A, encoded)
}

/// Encodes `n`, which must be below `half`, as an immediate.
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

/// Defines a routine that calls `count` on a natural's object. An immediate has
/// no claims, so the routine does nothing for one.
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

/// Defines the routines that count claims. If large blocks are mapped,
/// releasing the last claim to one gives up its mapping. The routines that map
/// memory are therefore defined here too.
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
    /// The most digits an object can have. This is checked before the
    /// allocation's size is computed, so that the size can't overflow.
    most: u64,
    half: u64,
    /// Allocates an object, given its number of digits.
    alloc: FunctionId,
    finish: FunctionId,
    fail: FunctionId,
    boxed: FunctionId,
    release: FunctionId,
    runs: Runs,
    /// Two scratch objects, one for each operand of a routine that returns a
    /// new object. See [`scratch_object`].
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
        let digit = digit_reader(p, self.word);
        for (helper, direction) in shifts {
            if needs.contains(helper) {
                let objects = shifting_digits(p, self, digit, direction);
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

/// Returns the result of dividing by zero. The remainder is the dividend, which
/// is borrowed. The result must be owned, so the dividend is retained.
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

/// Runs `then` with both numbers if both operands are immediates. `then` must
/// end its branch, for example by returning.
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

/// Defines `nat.compare`, which returns 0 for less, 1 for equal and 2 for
/// greater.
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
