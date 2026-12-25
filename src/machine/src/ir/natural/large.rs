//! Blocks of at least [`LARGE_BYTES`], each in a mapping of its own.
//!
//! If a buffer that keeps doubling is in the heap, each copy leaves a hole that
//! is too small for the next one, and those pages stay in memory. A block of
//! this size is therefore mapped by itself. It grows with `remap`, which moves
//! pages instead of copying bytes. No block in the heap is ever this large, so
//! a block's size is enough to tell where it is.
//!
//! When mappings are released, a few are kept for the next blocks and for
//! blocks that grow. See [`super::kept`]. A loop that builds large values in
//! each round, and drops the ones from the round before, then makes no system
//! calls for memory, even if a value doubles while it is built.

use super::heap::{SMALLEST_BLOCK, SizeWord};
use super::kept::Kept;
use super::{
    A, Binary, Builder, FunctionId, Offset, Program, ValueId, W, Width, add, address, declare, lt,
    number, set_length, sub,
};
use crate::ir::block::{Block, BlockKind, Overlap};
use crate::ir::{Direction, Returns};

/// The least size in bytes of a mapped block. Smaller blocks are in the heap.
pub(in crate::ir) const LARGE_BYTES: u64 = 128 * 1024;
/// The unit of a mapping's size in bytes. A system with larger pages maps and
/// unmaps whole pages of its own size.
pub(in crate::ir) const PAGE: u64 = 4096;
pub(super) const LINE: u64 = 64;

#[derive(Clone, Copy, Debug)]
pub(super) struct Mapped {
    /// `nat.map(requested, cap)` returns a mapped block of at least `requested`
    /// bytes, claimed once for `cap`.
    allocate: FunctionId,
    remap: FunctionId,
    /// `nat.fill(at, held, bytes)` tells the system that the program is about
    /// to fill the `bytes` bytes of pages at `at`. The bytes after the first
    /// `held` are new.
    fill: FunctionId,
    kept: Kept,
    word: u64,
    /// The greatest word. If a system call fails, it returns an address close
    /// to this.
    max: u64,
}

impl Mapped {
    pub(super) fn append(p: &mut Program, word: u64, max: u64, fail: FunctionId) -> Self {
        let map = p.external("map", &[W], Returns::Values(&[A]));
        let unmap = p.external("unmap", &[A, W], Returns::Values(&[]));
        let remap = p.external("remap", &[A, W, W], Returns::Values(&[A]));
        let allocate = declare(p, "nat.map", &[W, W], &[A]);
        let kept = Kept::append(p, word, max, unmap);
        let mapped = Self {
            allocate,
            remap,
            fill: filling(p),
            kept,
            word,
            max,
        };
        p.define(allocate, |b, args| {
            let (requested, cap) = (args[0], args[1]);
            let bytes = pages(b, requested);
            let taken = mapped.kept.take(b, bytes);
            let at = b.if_(
                taken,
                &[A],
                |b| {
                    let at = b.convert(A, taken);
                    b.yield_(&[at]);
                },
                |b| {
                    mapped.kept.fresh(b, bytes);
                    let at = b.call_one(map, &[bytes]);
                    let failed = mapped.failed(b, at);
                    b.fail_if(failed, fail);
                    mapped.fill_fresh(b, at, bytes);
                    b.yield_(&[at]);
                },
            )[0];
            let at = claimed(b, at, bytes, requested, cap);
            b.ret(&[at]);
        });
        mapped
    }

    /// Returns from the routine with a mapped block claimed for `cap`, if
    /// `requested` bytes are too many for the heap.
    pub(super) fn take(self, b: &mut Builder<'_>, requested: ValueId, cap: ValueId) {
        let least = number(b, self.least_requested());
        let small = lt(b, requested, least);
        b.exit_unless(small, |b| {
            let block = b.call_one(self.allocate, &[requested, cap]);
            b.ret(&[block]);
        });
    }

    /// If `block` is mapped, keeps its pages for later blocks and returns from
    /// the routine. The block's last claim must have been released.
    pub(super) fn give(self, b: &mut Builder<'_>, block: ValueId, size: ValueId) {
        let mapped = is_mapped(b, size);
        b.exit_if(mapped, |b| {
            let mapping = mapping(b, block, size);
            let none = number(b, 0);
            b.store(Width::Word, block, Offset::Words(1), none);
            let base = b.convert(W, mapping.base);
            self.kept.keep(b, base, mapping.bytes);
            b.ret(&[]);
        });
    }

    /// Does the same as [`Self::give`] for a block whose size is in word 0 in
    /// the form that `sizes` describes.
    pub(super) fn give_block(self, b: &mut Builder<'_>, block: ValueId, sizes: SizeWord) {
        let word = b.load(Width::Word, block, Offset::Words(0));
        let size = sizes.size(b, word);
        self.give(b, block, size);
    }

    /// Emits the part of `nat.extend(block, cap)` that handles large blocks.
    /// Nothing else may hold `block`, whose size is `size`.
    ///
    /// A mapped block grows, and the routine returns its new address, or zero
    /// if the system can't move it. A block in the heap that would become too
    /// large for the heap makes the routine return zero, so that the caller
    /// copies it to a mapping. Any other block is left to the code that
    /// follows.
    pub(super) fn extend(
        self,
        b: &mut Builder<'_>,
        block: ValueId,
        size: ValueId,
        requested: ValueId,
    ) {
        let nil = number(b, 0);
        let mapped = is_mapped(b, size);
        b.exit_if(mapped, |b| {
            let more = lt(b, size, requested);
            b.exit_unless(more, |b| {
                let named = b.convert(W, block);
                b.ret(&[named]);
            });
            let mapping = mapping(b, block, size);
            let skip = mapping.skip;
            let bytes = pages(b, requested);
            let base = mapping.grow(b, self, bytes);
            let at = address(b, base, skip);
            let usable = sub(b, bytes, skip);
            // If the block needs the end of the last page, it moves to the
            // start of the first one, over the skipped line.
            let short = lt(b, usable, requested);
            b.exit_if(short, |b| {
                let copy = Block::new(BlockKind::Copy(Overlap::Downward));
                b.block(copy, &[at, base, size]);
                finish(b, base, bytes);
            });
            finish(b, at, usable);
        });
        let least = number(b, self.least_requested());
        let small = lt(b, requested, least);
        b.exit_unless(small, |b| b.ret(&[nil]));
    }

    /// Tells the system that the program is about to fill the `bytes` at `at`,
    /// which are all new.
    pub(super) fn fill_fresh(self, b: &mut Builder<'_>, at: ValueId, bytes: ValueId) {
        let none = number(b, 0);
        b.call(self.fill, &[at, none, bytes]);
    }

    pub(super) const fn kept(self) -> Kept {
        self.kept
    }

    /// Returns the smallest request that is mapped. A request in the heap can
    /// get a block larger than it asked for by up to the smallest block's size,
    /// and that must still be less than [`LARGE_BYTES`].
    pub(super) const fn least_requested(self) -> u64 {
        LARGE_BYTES - SMALLEST_BLOCK * self.word
    }

    /// Returns whether `at` stands for a failed system call. A page at such an
    /// address would run past the end of the address space.
    fn failed(self, b: &mut Builder<'_>, at: ValueId) -> ValueId {
        let last = number(b, self.max - PAGE);
        let from = b.convert(W, at);
        lt(b, last, from)
    }
}

/// Defines `nat.fill`, which only calls the target's routine. A target can emit
/// that routine's code in place of the call, and the code is long, so callers
/// share this one copy.
fn filling(p: &mut Program) -> FunctionId {
    let huge_pages = p.external("huge_pages", &[A, W, W], Returns::Values(&[]));
    let fill = declare(p, "nat.fill", &[A, W, W], &[]);
    p.define(fill, |b, args| {
        b.call(huge_pages, args);
        b.ret(&[]);
    });
    fill
}

/// Turns the `bytes` at `base` into a block claimed once for `cap`, and returns
/// its address.
fn claimed(
    b: &mut Builder<'_>,
    base: ValueId,
    bytes: ValueId,
    requested: ValueId,
    cap: ValueId,
) -> ValueId {
    let skip = prefix(b, base, bytes, requested);
    // These pages may have held another block. If the first line is skipped,
    // its first word must be zero.
    let zero = number(b, 0);
    b.store(Width::Word, base, Offset::Words(0), zero);
    let at = address(b, base, skip);
    let usable = sub(b, bytes, skip);
    b.store(Width::Word, at, Offset::Words(0), usable);
    let one = number(b, 1);
    b.store(Width::Word, at, Offset::Words(1), one);
    set_length(b, at, cap);
    at
}

fn is_mapped(b: &mut Builder<'_>, size: ValueId) -> ValueId {
    let below = number(b, LARGE_BYTES - 1);
    lt(b, below, size)
}

fn pages(b: &mut Builder<'_>, bytes: ValueId) -> ValueId {
    let less = number(b, PAGE - 1);
    let up = add(b, bytes, less);
    let whole = number(b, !(PAGE - 1));
    b.binary(Binary::And, up, whole)
}

/// Returns the bytes to skip at the start of a mapping, either none or one
/// cache line.
///
/// Memory accesses that are a multiple of 4 KiB apart can slow each other down.
/// Skipping a line in every other page separates two neighbouring blocks that
/// have an odd number of pages. This is only done if rounding up to whole pages
/// left enough room.
fn prefix(b: &mut Builder<'_>, base: ValueId, bytes: ValueId, requested: ValueId) -> ValueId {
    let at = b.convert(W, base);
    let shift = u16::try_from(PAGE.ilog2() - LINE.ilog2()).expect("word shift");
    let page = b.shift(W, Direction::Down, at, shift);
    let line = number(b, LINE);
    let skip = b.binary(Binary::And, page, line);
    let spare = sub(b, bytes, requested);
    let short = lt(b, spare, skip);
    let zero = number(b, 0);
    b.if_(short, &[W], |b| b.yield_(&[zero]), |b| b.yield_(&[skip]))[0]
}

struct Mapping {
    base: ValueId,
    bytes: ValueId,
    skip: ValueId,
}

fn mapping(b: &mut Builder<'_>, block: ValueId, size: ValueId) -> Mapping {
    let at = b.convert(W, block);
    let mask = number(b, PAGE - 1);
    let skip = b.binary(Binary::And, at, mask);
    let bytes = add(b, size, skip);
    let base = sub(b, at, skip);
    Mapping {
        base: b.convert(A, base),
        bytes,
        skip,
    }
}

fn finish(b: &mut Builder<'_>, at: ValueId, size: ValueId) {
    b.store(Width::Word, at, Offset::Words(0), size);
    let named = b.convert(W, at);
    b.ret(&[named]);
}

impl Mapping {
    /// Makes the mapping hold `bytes` and returns its address. It stays in
    /// place if it is large enough, or if the kept pages after it have room.
    /// Otherwise the system may move it.
    fn grow(self, b: &mut Builder<'_>, mapped: Mapped, bytes: ValueId) -> ValueId {
        let grow = lt(b, self.bytes, bytes);
        b.if_(
            grow,
            &[A],
            |b| {
                let more = sub(b, bytes, self.bytes);
                let base = b.convert(W, self.base);
                let end = add(b, base, self.bytes);
                let taken = mapped.kept.take_at(b, end, more);
                let at = b.if_(
                    taken,
                    &[A],
                    |b| b.yield_(&[self.base]),
                    |b| {
                        mapped.kept.fresh(b, more);
                        let moved = b.call_one(mapped.remap, &[self.base, self.bytes, bytes]);
                        let failed = mapped.failed(b, moved);
                        b.exit_if(failed, |b| {
                            mapped.kept.give_up(b, more);
                            let nil = number(b, 0);
                            b.ret(&[nil]);
                        });
                        b.call(mapped.fill, &[moved, self.bytes, bytes]);
                        b.yield_(&[moved]);
                    },
                )[0];
                b.yield_(&[at]);
            },
            |b| b.yield_(&[self.base]),
        )[0]
    }
}
