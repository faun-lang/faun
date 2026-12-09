//! Blocks of at least [`LARGE_BYTES`], each a mapping of its own.
//!
//! In a heap, a buffer that doubles leaves its old copy behind, resident,
//! since the next copy is too large for the hole. A block this large is
//! mapped alone instead. It grows by `remap`, which moves pages rather than
//! bytes, and its last release unmaps it. No block in the heap is ever this
//! large, so a block's size alone says where it lies.

use super::heap::{SMALLEST_BLOCK, SizeWord};
use super::{
    A, Builder, FunctionId, Offset, Program, ValueId, W, Width, add, declare, lt, number,
    set_length,
};
use crate::ir::Returns;

/// The least size of a mapped block. Below it a block stays in the heap.
pub(super) const LARGE_BYTES: u64 = 128 * 1024;
/// A mapping's size is a whole number of these. A system with larger pages
/// maps and unmaps whole pages of its own.
const PAGE: u64 = 4096;

#[derive(Clone, Copy, Debug)]
pub(super) struct Mapped {
    /// `nat.map(requested, cap)`: a mapped block of at least `requested`
    /// bytes, claimed once for `cap`.
    allocate: FunctionId,
    unmap: FunctionId,
    remap: FunctionId,
    word: u64,
    /// The greatest word, near which the system's failures lie.
    max: u64,
}

impl Mapped {
    pub(super) fn append(p: &mut Program, word: u64, max: u64, fail: FunctionId) -> Self {
        let map = p.external("map", &[W], Returns::Values(&[A]));
        let unmap = p.external("unmap", &[A, W], Returns::Values(&[]));
        let remap = p.external("remap", &[A, W, W], Returns::Values(&[A]));
        let allocate = declare(p, "nat.map", &[W, W], &[A]);
        let mapped = Self {
            allocate,
            unmap,
            remap,
            word,
            max,
        };
        p.define(allocate, |b, args| {
            let (requested, cap) = (args[0], args[1]);
            let bytes = pages(b, requested);
            let at = b.call_one(map, &[bytes]);
            let failed = mapped.failed(b, at);
            b.fail_if(failed, fail);
            b.store(Width::Word, at, Offset::Words(0), bytes);
            let one = number(b, 1);
            b.store(Width::Word, at, Offset::Words(1), one);
            set_length(b, at, cap);
            b.ret(&[at]);
        });
        mapped
    }

    /// Return a mapped block, claimed for `cap`, where `requested` bytes are
    /// too many for the heap: there, a free block may be taken whole with up
    /// to a smallest block's bytes more than asked for.
    pub(super) fn take(self, b: &mut Builder<'_>, requested: ValueId, cap: ValueId) {
        let least = number(b, self.least_requested());
        let small = lt(b, requested, least);
        b.exit_unless(small, |b| {
            let block = b.call_one(self.allocate, &[requested, cap]);
            b.ret(&[block]);
        });
    }

    /// Unmap `block`, of `size` bytes, whose last claim is going, and
    /// return, where it is mapped.
    pub(super) fn give(self, b: &mut Builder<'_>, block: ValueId, size: ValueId) {
        let mapped = is_mapped(b, size);
        b.exit_if(mapped, |b| {
            b.call(self.unmap, &[block, size]);
            b.ret(&[]);
        });
    }

    /// [`Self::give`] for a block whose word 0 says its size as `sizes` read it.
    pub(super) fn give_block(self, b: &mut Builder<'_>, block: ValueId, sizes: SizeWord) {
        let word = b.load(Width::Word, block, Offset::Words(0));
        let size = sizes.size(b, word);
        self.give(b, block, size);
    }

    /// In `nat.extend(block, cap)`, where nothing else holds `block`, of
    /// `size` bytes, and `requested` bytes would hold `cap`: where it is
    /// mapped, return where it now lies, holding them, or zero where the
    /// system could not move it; and return zero for a block in the heap
    /// that would grow too large for it, so that it is copied to a mapping.
    pub(super) fn extend(
        self,
        b: &mut Builder<'_>,
        block: ValueId,
        size: ValueId,
        requested: ValueId,
        marker: Option<ValueId>,
    ) {
        let nil = number(b, 0);
        let mapped = is_mapped(b, size);
        b.exit_if(mapped, |b| {
            let bytes = pages(b, requested);
            // Its last page may have room enough already.
            let fits = lt(b, size, bytes);
            b.exit_unless(fits, |b| {
                let named = b.convert(W, block);
                b.ret(&[named]);
            });
            let moved = b.call_one(self.remap, &[block, size, bytes]);
            let failed = self.failed(b, moved);
            b.exit_if(failed, |b| {
                let nil = number(b, 0);
                b.ret(&[nil]);
            });
            super::packed_buffer::write_size(b, moved, bytes, marker);
            let named = b.convert(W, moved);
            b.ret(&[named]);
        });
        let least = number(b, self.least_requested());
        let small = lt(b, requested, least);
        b.exit_unless(small, |b| b.ret(&[nil]));
    }

    const fn least_requested(self) -> u64 {
        LARGE_BYTES - SMALLEST_BLOCK * self.word
    }

    /// Whether `at` is the system's failure: a page there would run past
    /// the end of the address space.
    fn failed(self, b: &mut Builder<'_>, at: ValueId) -> ValueId {
        let last = number(b, self.max - PAGE);
        let from = b.convert(W, at);
        lt(b, last, from)
    }
}

/// Whether a block of `size` bytes is a mapping of its own.
fn is_mapped(b: &mut Builder<'_>, size: ValueId) -> ValueId {
    let below = number(b, LARGE_BYTES - 1);
    lt(b, below, size)
}

/// `bytes` rounded up to whole pages.
fn pages(b: &mut Builder<'_>, bytes: ValueId) -> ValueId {
    let less = number(b, PAGE - 1);
    let up = add(b, bytes, less);
    let whole = number(b, !(PAGE - 1));
    b.binary(super::Binary::And, up, whole)
}
