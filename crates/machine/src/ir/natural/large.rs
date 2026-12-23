//! Blocks of at least [`LARGE_BYTES`], each a mapping of its own.
//!
//! In a heap, a buffer that doubles leaves its old copy behind, resident,
//! since the next copy is too large for the hole. A block this large is
//! mapped alone instead. It grows by `remap`, which moves pages rather than
//! bytes. No block in the heap is ever this large, so a block's size alone
//! says where it lies.
//!
//! The last mapping released is kept. The next request takes as many pages as
//! it needs from its front, and a block that grows takes the kept pages after
//! it. A loop that builds a large value each round and drops the one before
//! then asks the system for nothing, even where the value doubles as it is
//! built. A block released before the kept pages joins them again. The heap unmaps what is kept before it grows, so that it does not
//! lie unused beside a growing heap.

use super::heap::{SMALLEST_BLOCK, SizeWord};
use super::{
    A, Binary, Builder, FunctionId, Offset, Program, ValueId, W, Width, add, address, declare, lt,
    number, set_length, sub,
};
use crate::ir::block::{Block, BlockKind, Overlap};
use crate::ir::{DataId, Direction, Relation, Returns};

/// The least size of a mapped block. Below it a block stays in the heap.
pub(in crate::ir) const LARGE_BYTES: u64 = 128 * 1024;
/// A mapping's size is a whole number of these. A system with larger pages
/// maps and unmaps whole pages of its own.
pub(in crate::ir) const PAGE: u64 = 4096;
pub(super) const LINE: u64 = 64;

#[derive(Clone, Copy, Debug)]
pub(super) struct Mapped {
    /// `nat.map(requested, cap)`: a mapped block of at least `requested`
    /// bytes, claimed once for `cap`.
    allocate: FunctionId,
    unmap: FunctionId,
    remap: FunctionId,
    /// `nat.fill(at, held, bytes)`: tell the system that the fresh bytes of
    /// the pages at `at`, past the first `held` of `bytes`, are about to be
    /// filled.
    fill: FunctionId,
    kept: Kept,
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
        let kept = Kept::append(p, word);
        let mapped = Self {
            allocate,
            unmap,
            remap,
            fill: filling(p),
            kept,
            word,
            max,
        };
        p.define(allocate, |b, args| {
            let (requested, cap) = (args[0], args[1]);
            let bytes = pages(b, requested);
            let released = mapped.kept.load(b);
            let short = lt(b, released.bytes, bytes);
            let at = b.if_(
                short,
                &[A],
                |b| {
                    mapped.unmap_kept(b);
                    let at = b.call_one(map, &[bytes]);
                    let failed = mapped.failed(b, at);
                    b.fail_if(failed, fail);
                    mapped.fill_fresh(b, at, bytes);
                    b.yield_(&[at]);
                },
                |b| {
                    mapped.kept.advance(b, &released, bytes);
                    let at = b.convert(A, released.base);
                    b.yield_(&[at]);
                },
            )[0];
            let at = claimed(b, at, bytes, requested, cap);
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

    /// Keep the mapping of `block`, of `size` bytes, whose last claim is
    /// going, and return, where it is mapped. It joins the pages kept before
    /// where they follow it, and otherwise takes their place.
    pub(super) fn give(self, b: &mut Builder<'_>, block: ValueId, size: ValueId) {
        let mapped = is_mapped(b, size);
        b.exit_if(mapped, |b| {
            let mapping = mapping(b, block, size);
            let none = number(b, 0);
            b.store(Width::Word, block, Offset::Words(1), none);
            let base = b.convert(W, mapping.base);
            let end = add(b, base, mapping.bytes);
            let released = self.kept.load(b);
            let follows = b.compare(Relation::Equal, end, released.base);
            let bytes = b.if_(
                follows,
                &[W],
                |b| {
                    let joined = add(b, mapping.bytes, released.bytes);
                    b.yield_(&[joined]);
                },
                |b| {
                    self.unmap_kept(b);
                    b.yield_(&[mapping.bytes]);
                },
            )[0];
            self.kept.put(b, base, bytes);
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
            // Reclaim the prefix if growth needs the end of the last page.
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

    /// Tell the system that the `bytes` at `at`, all fresh, are about to be
    /// filled.
    pub(super) fn fill_fresh(self, b: &mut Builder<'_>, at: ValueId, bytes: ValueId) {
        let none = number(b, 0);
        b.call(self.fill, &[at, none, bytes]);
    }

    /// The two words that say where the kept pages are and how many bytes
    /// they hold.
    pub(super) const fn kept_pages(self) -> DataId {
        self.kept.0
    }

    /// Give the kept pages back to the system.
    pub(super) fn unmap_kept(self, b: &mut Builder<'_>) {
        let released = self.kept.load(b);
        b.when(released.bytes, |b| {
            let base = b.convert(A, released.base);
            b.call(self.unmap, &[base, released.bytes]);
            self.kept.advance(b, &released, released.bytes);
        });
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

/// `nat.fill`, which only calls the target's routine: that is long, so its
/// callers share one.
fn filling(p: &mut Program) -> FunctionId {
    let huge_pages = p.external("huge_pages", &[A, W, W], Returns::Values(&[]));
    let fill = declare(p, "nat.fill", &[A, W, W], &[]);
    p.define(fill, |b, args| {
        b.call(huge_pages, args);
        b.ret(&[]);
    });
    fill
}

/// Two global words: where the kept pages are, and how many bytes they hold,
/// which is zero where none are kept.
#[derive(Clone, Copy, Debug)]
struct Kept(DataId);

/// What [`Kept`] holds.
struct Released {
    base: ValueId,
    bytes: ValueId,
}

impl Kept {
    fn append(p: &mut Program, word: u64) -> Self {
        let word = usize::try_from(word).expect("a word's bytes");
        let padding = (word - p.globals().len() % word) % word;
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        Self(p.global(&vec![0; 2 * word]))
    }

    fn load(self, b: &mut Builder<'_>) -> Released {
        let slot = b.address_of(self.0);
        Released {
            base: b.load(Width::Word, slot, Offset::Words(0)),
            bytes: b.load(Width::Word, slot, Offset::Words(1)),
        }
    }

    fn put(self, b: &mut Builder<'_>, base: ValueId, bytes: ValueId) {
        let slot = b.address_of(self.0);
        b.store(Width::Word, slot, Offset::Words(0), base);
        b.store(Width::Word, slot, Offset::Words(1), bytes);
    }

    /// Keep only what follows the first `taken` bytes of `released`.
    fn advance(self, b: &mut Builder<'_>, released: &Released, taken: ValueId) {
        let base = add(b, released.base, taken);
        let bytes = sub(b, released.bytes, taken);
        self.put(b, base, bytes);
    }
}

/// The block in the `bytes` at `base`, claimed once for `cap`.
fn claimed(
    b: &mut Builder<'_>,
    base: ValueId,
    bytes: ValueId,
    requested: ValueId,
    cap: ValueId,
) -> ValueId {
    let skip = prefix(b, base, bytes, requested);
    // Kept pages may have held a block here, and a skipped line starts with
    // zero.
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
    b.binary(Binary::And, up, whole)
}

/// Adjacent runs of an odd number of pages start on opposite page
/// parities. Separate their streams by a cache line to avoid 4 KiB
/// aliasing, but only where page rounding already paid for it.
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
    /// Where the mapping lies once it holds `bytes`: here, where it has them
    /// or the kept pages that follow it do, or where the system moved it.
    fn grow(self, b: &mut Builder<'_>, mapped: Mapped, bytes: ValueId) -> ValueId {
        let grow = lt(b, self.bytes, bytes);
        b.if_(
            grow,
            &[A],
            |b| {
                let released = mapped.kept.load(b);
                let more = sub(b, bytes, self.bytes);
                let base = b.convert(W, self.base);
                let end = add(b, base, self.bytes);
                let follows = b.compare(Relation::Equal, end, released.base);
                let enough = b.both(follows, |b| {
                    let short = lt(b, released.bytes, more);
                    let zero = number(b, 0);
                    b.compare(Relation::Equal, short, zero)
                });
                let at = b.if_(
                    enough,
                    &[A],
                    |b| {
                        mapped.kept.advance(b, &released, more);
                        b.yield_(&[self.base]);
                    },
                    |b| {
                        let moved = b.call_one(mapped.remap, &[self.base, self.bytes, bytes]);
                        let failed = mapped.failed(b, moved);
                        b.exit_if(failed, |b| {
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
