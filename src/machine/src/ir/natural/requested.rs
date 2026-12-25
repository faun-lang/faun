//! A heap that asks the target for more memory as it fills.
//!
//! The memory is a list of arenas, newest first. Each arena is normally at
//! least as large as the whole heap before it, so the number of requests is
//! logarithmic in the memory the program holds. The blocks of an arena are next
//! to each other. After the last one comes a count that is not zero. A block
//! can therefore be joined to free blocks after it without a test for the end
//! of the arena.
//!
//! A free block is in one of three places:
//!
//! - If it has one of the sizes in [`SizeClasses`], it is on that size's list.
//!   Its count marks it as listed, and it isn't joined to its neighbours until
//!   a sweep. The next request of that size takes it.
//! - A larger block is in a bin, a list linked in both directions. Each bin
//!   holds the sizes between a power of two and the next. The block's count is
//!   zero.
//! - One block is the front, which most new blocks are split from. Its count is
//!   zero.
//!
//! When a block too large for a size list is freed, it is joined to the free
//! blocks directly after it, up to the first block whose count is not zero.
//! Joining it to a free block before it would need another word at the end of
//! every block. Instead, if no list, bin or front has room, the heap is swept.
//! A sweep joins every run of free blocks and lists all of them again. It
//! passes every block, so it runs only if enough was freed since the last
//! sweep. Otherwise the heap grows.
//!
//! A large size is rounded up by at most a 64th. When the block is freed, it
//! then has room for the next request of nearly the same size.

use super::heap::{
    Allocator, Arena, Claimed, KeptHeap, Place, SMALLEST_BLOCK, SizeClasses, block_size,
    claim_front, claim_whole,
};
use super::large::{LARGE_BYTES, Mapped};
use super::{
    A, Binary, Builder, DataId, FunctionId, Offset, Program, ValueId, W, Width, add, address,
    declare, eq, header, lt, number, size64, sub,
};
use crate::ir::Direction;

/// The words at the start of every arena: the address of the next arena, which
/// is zero in the oldest, and the offset at which its blocks end.
pub(super) const ARENA_WORDS: u64 = 2;
/// The words after an arena's blocks. They are laid out like a block's header:
/// a size, which is never read, and a count that is not zero.
const END_WORDS: u64 = 2;

/// The offsets in a binned block of the next block and the one before it.
///
/// The first block's `BEFORE` is the address two words before its bin. Word 2
/// from there is the bin itself, so [`unlink`] can remove the first block with
/// the same store as any other.
const NEXT: Offset = Offset::Words(2);
const BEFORE: Offset = Offset::Words(3);

/// The first bin holds blocks of fewer words than this. The limit doubles for
/// each bin after it, and the last bin holds everything larger. No size list
/// holds blocks this large.
const FIRST_BIN_WORDS: u64 = 64;
/// How many blocks that may be too small [`Requested::define_fit`] tries. After
/// that it goes on to the next bin, where every block is large enough.
const TRIES: u64 = 4;
/// Large requests are rounded up to a multiple of their bin's upper limit,
/// shifted down by this many bits. That is a 64th of the bin's smallest size.
const ROUNDED: u16 = 7;

/// A heap up to this size is swept if anything at all was freed, so that a
/// small program doesn't hold more memory than it needs.
const SWEPT_FOR_ANY: u64 = 1 << 20;
/// A larger heap is swept if the bytes freed are at least the part above
/// [`SWEPT_FOR_ANY`], shifted down by this many bits.
const WORTH_A_SWEEP: u16 = 4;

/// Word offsets into the heap's state. This one is the newest arena.
const NEWEST: u8 = 0;
/// The free block that new ones are split from, or zero.
const FRONT: u8 = 1;
/// The heap's size in bytes. It starts at the size of the first request, so
/// that request is counted twice.
const TOTAL: u8 = 2;
/// The bytes freed since the last sweep, except for blocks on the size lists.
const FREED: u8 = 3;
/// The bytes that the last sweep left on the size lists.
const LEFT: u8 = 4;
/// The end of the newest arena's blocks, until the count that belongs there is
/// written. After that it is zero.
///
/// Until then only the front reaches the end, and nothing reads the count after
/// the front. Waiting to write it means that the arena's last page isn't
/// touched until the rest is used.
const UNENDED: u8 = 5;
const STATE_WORDS: usize = 6;

#[derive(Clone, Copy, Debug)]
pub(super) struct Requested {
    state: DataId,
    word: u64,
    max: u64,
    classes: SizeClasses,
    mapped: Option<Mapped>,
    free: FunctionId,
    /// `nat.list(block)` puts a free block on its size's list or in its bin.
    /// Word 0 of the block must be its size.
    list: FunctionId,
    /// `nat.bin(size)` returns the address of the bin for a size, and the bin's
    /// upper limit.
    bin: FunctionId,
    /// `nat.fit(bin, requested)` takes a block with room for `requested` bytes
    /// out of `bin` or a later one. It returns zero if there is none.
    fit: FunctionId,
}

/// Defines the allocator of a heap that grows. The first request to the target
/// is for at least `first_bytes`. `sweep_cells` frees the runs of cells in
/// which every cell is free.
pub(super) fn requested(
    p: &mut Program,
    first_bytes: usize,
    arena: Arena,
    classes: SizeClasses,
    sweep_cells: Option<FunctionId>,
    mapped: Option<Mapped>,
) -> Allocator {
    let heap = Requested::append(p, first_bytes, arena, classes, mapped);
    p.kept_heap = Some(KeptHeap {
        kept_pages: mapped.map(|mapped| mapped.kept().slots()),
        ..KeptHeap::new(Place::Arenas { newest: heap.state }, arena, Some(classes))
    });
    p.define(heap.bin, |b, args| heap.define_bin(b, args[0]));
    p.define(heap.list, |b, args| heap.define_list(b, args[0]));
    p.define(heap.fit, |b, args| heap.define_fit(b, args[0], args[1]));
    p.define(heap.free, |b, args| heap.define_free(b, args[0]));
    let sweep = heap.sweeping(p, sweep_cells);
    let grow = heap.growing(p, arena.fail);
    let search = declare(p, "nat.search", &[W, W], &[A]);
    p.define(search, |b, args| {
        heap.search(b, args[0], args[1], sweep, grow);
    });
    let large = declare(p, "nat.large", &[W, W], &[A]);
    p.define(large, |b, args| {
        heap.allocate_large(b, args[0], args[1], search);
    });
    let allocate = declare(p, "nat.allocate", &[W], &[A]);
    // The quick paths need no stack frame. `nat.search` takes `cap` first
    // because `nat.allocate` does, so `cap` is already in the right register.
    p.define(allocate, |b, args| {
        let cap = args[0];
        let requested = block_size(b, cap, arena.word);
        classes.take(b, requested, cap, |b| {
            arena.answer_unusual(b, cap);
            b.tail_call(large, &[cap, requested]);
        });
        heap.split_front(b, requested, Claimed::Block { cap });
        b.tail_call(search, &[cap, requested]);
    });
    Allocator {
        allocate,
        search: Some(search),
        requested: Some(heap),
    }
}

/// Returns the number of bins for a word of `word` bytes. The last bin starts
/// at the size from which blocks are mapped, or at half the address space if
/// that is smaller.
pub(super) fn bin_count(word: u64) -> u64 {
    let largest = LARGE_BYTES.min(1 << (8 * word - 1));
    u64::from((largest / (FIRST_BIN_WORDS * word)).ilog2()) + 2
}

impl Requested {
    /// Adds the heap's state and declares its routines without defining them.
    fn append(
        p: &mut Program,
        first_bytes: usize,
        arena: Arena,
        classes: SizeClasses,
        mapped: Option<Mapped>,
    ) -> Self {
        let word = size64(arena.word);
        let padding = p.globals().len().next_multiple_of(arena.word) - p.globals().len();
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        let mut state = vec![0; STATE_WORDS * arena.word];
        header(
            &mut state,
            usize::from(TOTAL),
            size64(first_bytes),
            arena.word,
        );
        Self {
            state: p.global(&state),
            word,
            max: arena.max,
            classes,
            mapped,
            free: classes.free.expect("a heap that grows is given blocks"),
            list: declare(p, "nat.list", &[A], &[]),
            bin: declare(p, "nat.bin", &[W], &[W, W]),
            fit: declare(p, "nat.fit", &[W, W], &[W]),
        }
    }

    fn load(self, b: &mut Builder<'_>, state: u8) -> ValueId {
        let at = b.address_of(self.state);
        b.load(Width::Word, at, Offset::Words(i32::from(state)))
    }

    fn store(self, b: &mut Builder<'_>, state: u8, value: ValueId) {
        let at = b.address_of(self.state);
        b.store(Width::Word, at, Offset::Words(i32::from(state)), value);
    }

    /// Makes `block` the front. It must be free and in no list.
    fn set_front(self, b: &mut Builder<'_>, block: ValueId) {
        let named = b.convert(W, block);
        self.store(b, FRONT, named);
    }

    fn no_front(self, b: &mut Builder<'_>) {
        let nil = number(b, 0);
        self.store(b, FRONT, nil);
    }

    /// The size in bytes of the smallest block that can be split off.
    const fn smallest(self) -> u64 {
        SMALLEST_BLOCK * self.word
    }

    /// Returns whether a free block of `size` bytes has room for `requested`
    /// bytes and another block after them.
    fn splits(self, b: &mut Builder<'_>, size: ValueId, requested: ValueId) -> ValueId {
        let short = number(b, self.smallest() - 1);
        let short = add(b, requested, short);
        lt(b, short, size)
    }

    /// Returns from the routine with a block of `requested` bytes split from
    /// the front, if at least the smallest block would be left.
    pub(super) fn split_front(self, b: &mut Builder<'_>, requested: ValueId, claimed: Claimed) {
        let front = self.load(b, FRONT);
        b.when(front, |b| {
            let block = b.convert(A, front);
            let size = b.load(Width::Word, block, Offset::Words(0));
            let fits = self.splits(b, size, requested);
            b.exit_if(fits, |b| {
                let rest = rest(b, block, size, requested);
                self.set_front(b, rest);
                claim_front(b, block, requested, claimed);
                b.ret(&[block]);
            });
        });
    }

    /// Returns from the routine with the whole front, claimed for `cap` bytes,
    /// if it has room for `requested` bytes.
    fn take_front(self, b: &mut Builder<'_>, requested: ValueId, cap: ValueId) {
        let front = self.load(b, FRONT);
        b.when(front, |b| {
            let block = b.convert(A, front);
            let size = b.load(Width::Word, block, Offset::Words(0));
            let small = lt(b, size, requested);
            b.exit_unless(small, |b| {
                self.no_front(b);
                claim_whole(b, block, cap);
                b.ret(&[block]);
            });
        });
    }

    /// Defines `nat.large(cap, requested)`, which allocates a block too large
    /// for a size list. It tries the bins first and then the front.
    fn allocate_large(
        self,
        b: &mut Builder<'_>,
        cap: ValueId,
        requested: ValueId,
        search: FunctionId,
    ) {
        if let Some(mapped) = self.mapped {
            mapped.take(b, requested, cap);
        }
        let bin = b.call(self.bin, &[requested]);
        let (bin, limit) = (bin[0], bin[1]);
        let requested = self.rounded(b, requested, limit);
        let found = b.call_one(self.fit, &[bin, requested]);
        b.exit_if(found, |b| {
            let block = b.convert(A, found);
            let size = b.load(Width::Word, block, Offset::Words(0));
            let splits = self.splits(b, size, requested);
            b.when(splits, |b| {
                let rest = rest(b, block, size, requested);
                b.call(self.list, &[rest]);
                b.store(Width::Word, block, Offset::Words(0), requested);
            });
            let taken = b.load(Width::Word, block, Offset::Words(0));
            let freed = self.load(b, FREED);
            let freed = b.binary(Binary::Monus, freed, taken);
            self.store(b, FREED, freed);
            claim_whole(b, block, cap);
            b.ret(&[block]);
        });
        self.split_front(b, requested, Claimed::Block { cap });
        b.tail_call(search, &[cap, requested]);
    }

    /// Rounds up `requested`, whose bin has the upper limit `limit`. A size
    /// that would then be large enough to be mapped is not rounded.
    fn rounded(self, b: &mut Builder<'_>, requested: ValueId, limit: ValueId) -> ValueId {
        let unit = b.shift(W, Direction::Down, limit, ROUNDED);
        let one = number(b, 1);
        let less = sub(b, unit, one);
        let up = add(b, requested, less);
        let nil = number(b, 0);
        let whole = sub(b, nil, unit);
        let rounded = b.binary(Binary::And, up, whole);
        let Some(mapped) = self.mapped else {
            return rounded;
        };
        let least = number(b, mapped.least_requested());
        let small = lt(b, rounded, least);
        b.if_(
            small,
            &[W],
            |b| b.yield_(&[rounded]),
            |b| b.yield_(&[requested]),
        )[0]
    }

    /// Defines `nat.search(cap, requested)`, which runs after the quicker ways
    /// to allocate have failed.
    ///
    /// If the front has no room, a block that does have room becomes the front.
    /// This request and later ones are then split from it.
    fn search(
        self,
        b: &mut Builder<'_>,
        cap: ValueId,
        requested: ValueId,
        sweep: FunctionId,
        grow: FunctionId,
    ) {
        b.loop_(&[], &[], |b, _| {
            self.split_front(b, requested, Claimed::Block { cap });
            // Below, the front can become a block with another one after it, so
            // the arena's end must have its count.
            self.end_arena(b);
            self.take_front(b, requested, cap);
            let bin = b.call(self.bin, &[requested])[0];
            let found = b.call_one(self.fit, &[bin, requested]);
            b.exit_if(found, |b| {
                self.replace_front(b, found);
                b.continue_(&[]);
            });
            let swept = b.call_one(sweep, &[]);
            b.exit_if(swept, |b| {
                self.classes.take(b, requested, cap, |b| b.yield_(&[]));
                b.continue_(&[]);
            });
            // The new memory has enough room, so the next round splits the
            // front.
            let grown = b.call_one(grow, &[requested]);
            self.replace_front(b, grown);
            b.continue_(&[]);
        });
    }

    /// Makes the block at `found` the front, and frees the old front. `found`
    /// must be free and in no list. If the new front starts where the old one
    /// ends, freeing the old one joins them.
    fn replace_front(self, b: &mut Builder<'_>, found: ValueId) {
        let before = self.load(b, FRONT);
        self.store(b, FRONT, found);
        b.when(before, |b| {
            let before = b.convert(A, before);
            b.call(self.free, &[before]);
        });
    }

    fn define_bin(self, b: &mut Builder<'_>, size: ValueId) {
        let first = self.classes.first_bin(b);
        let first = b.convert(W, first);
        let last = self.last_bin(b);
        let limit = number(b, FIRST_BIN_WORDS * self.word);
        let found = b.loop_(&[first, limit], &[W, W], |b, state| {
            let (bin, limit) = (state[0], state[1]);
            let below = lt(b, size, limit);
            let ends = eq(b, bin, last);
            let here = b.binary(Binary::Or, below, ends);
            b.exit_if(here, |b| b.break_(&[bin, limit]));
            let word = number(b, self.word);
            let bin = add(b, bin, word);
            let limit = add(b, limit, limit);
            b.continue_(&[bin, limit]);
        });
        b.ret(&found);
    }

    fn last_bin(self, b: &mut Builder<'_>) -> ValueId {
        let first = self.classes.first_bin(b);
        let last = number(b, (self.classes.bins - 1) * self.word);
        let last = address(b, first, last);
        b.convert(W, last)
    }

    fn define_list(self, b: &mut Builder<'_>, block: ValueId) {
        let size = b.load(Width::Word, block, Offset::Words(0));
        self.classes.list(b, block, size);
        let bin = b.call(self.bin, &[size])[0];
        let bin = b.convert(A, bin);
        let first = b.load(Width::Word, bin, Offset::Words(0));
        let nil = number(b, 0);
        b.store(Width::Word, block, Offset::Words(1), nil);
        b.store(Width::Word, block, NEXT, first);
        // `BEFORE` is the address two words before the bin, so that word 2 from
        // there is the bin.
        let named = b.convert(W, bin);
        let two = number(b, 2 * self.word);
        let before = sub(b, named, two);
        b.store(Width::Word, block, BEFORE, before);
        let named = b.convert(W, block);
        b.store(Width::Word, bin, Offset::Words(0), named);
        b.when(first, |b| {
            let first = b.convert(A, first);
            b.store(Width::Word, first, BEFORE, named);
        });
        b.ret(&[]);
    }

    fn define_fit(self, b: &mut Builder<'_>, bin: ValueId, requested: ValueId) {
        let last = self.last_bin(b);
        let tries = number(b, TRIES);
        let first = first_in(b, bin);
        let found = b.loop_(&[bin, first, tries], &[W], |b, state| {
            let (bin, named, tries) = (state[0], state[1], state[2]);
            let ends = eq(b, bin, last);
            b.exit_unless(named, |b| {
                b.exit_if(ends, |b| {
                    b.break_(&[named]);
                });
                let word = number(b, self.word);
                let bin = add(b, bin, word);
                let first = first_in(b, bin);
                b.continue_(&[bin, first, tries]);
            });
            let block = b.convert(A, named);
            let size = b.load(Width::Word, block, Offset::Words(0));
            let small = lt(b, size, requested);
            b.exit_unless(small, |b| {
                unlink(b, block);
                b.break_(&[named]);
            });
            // Every block in the last bin is tried, since there is no bin after
            // it. Few blocks are that large.
            let one = number(b, 1);
            let left = sub(b, tries, one);
            let goes_on = b.binary(Binary::Or, left, ends);
            b.exit_if(goes_on, |b| {
                let next = b.load(Width::Word, block, NEXT);
                b.continue_(&[bin, next, left]);
            });
            let nil = number(b, 0);
            b.continue_(&[bin, nil, left]);
        });
        b.ret(&found);
    }

    /// Defines `nat.free(block)`, which frees a block and joins it to the free
    /// blocks after it. Word 0 of the block must be its size.
    fn define_free(self, b: &mut Builder<'_>, block: ValueId) {
        let size = b.load(Width::Word, block, Offset::Words(0));
        let freed = self.load(b, FREED);
        let freed = add(b, freed, size);
        self.store(b, FREED, freed);
        let front = self.load(b, FRONT);
        let nil = number(b, 0);
        b.store(Width::Word, block, Offset::Words(1), nil);
        let joined = b.loop_(&[size], &[W], |b, state| {
            let size = state[0];
            let after = address(b, block, size);
            let count = b.load(Width::Word, after, Offset::Words(1));
            b.exit_if(count, |b| b.break_(&[size]));
            let more = b.load(Width::Word, after, Offset::Words(0));
            let joined = add(b, size, more);
            let named = b.convert(W, after);
            let is_front = eq(b, named, front);
            b.exit_if(is_front, |b| {
                b.store(Width::Word, block, Offset::Words(0), joined);
                self.set_front(b, block);
                b.ret(&[]);
            });
            unlink(b, after);
            b.continue_(&[joined]);
        })[0];
        b.store(Width::Word, block, Offset::Words(0), joined);
        b.call(self.list, &[block]);
        b.ret(&[]);
    }

    /// Defines `nat.extend(block, cap)`, which makes a block hold `cap` bytes,
    /// more than it holds now. It returns the block's address, or zero if the
    /// block can't grow.
    ///
    /// A block in the heap can grow if nothing else holds it and it is followed
    /// by a free block with enough room. A mapped block may move. Word 0 of the
    /// block must be its size. The caller writes the new capacity to word 2.
    pub(super) fn extending(self, p: &mut Program) -> FunctionId {
        let f = declare(p, "nat.extend", &[A, W], &[W]);
        p.define(f, |b, args| {
            let (block, cap) = (args[0], args[1]);
            let requested = block_size(b, cap, self.classes.word);
            let size = size_held_alone(b, block);
            if let Some(mapped) = self.mapped {
                mapped.extend(b, block, size, requested);
            }
            let nil = number(b, 0);
            // If the request is so large that its size wrapped, it is less than
            // the block's size.
            let short = lt(b, size, requested);
            b.exit_unless(short, |b| b.ret(&[nil]));
            let after = address(b, block, size);
            let count = b.load(Width::Word, after, Offset::Words(1));
            b.exit_if(count, |b| b.ret(&[nil]));
            let more = b.load(Width::Word, after, Offset::Words(0));
            let joined = add(b, size, more);
            let small = lt(b, joined, requested);
            b.exit_if(small, |b| b.ret(&[nil]));
            self.take_after(
                b,
                Extended {
                    block,
                    free: after,
                    joined,
                    requested,
                },
            );
            let named = b.convert(W, block);
            b.ret(&[named]);
        });
        f
    }

    /// Extends a block into the free block after it. The block takes all of it
    /// if the rest would be too small to be a block.
    fn take_after(self, b: &mut Builder<'_>, taken: Extended) {
        let Extended {
            block,
            free,
            joined,
            requested,
        } = taken;
        let front = self.load(b, FRONT);
        let named = b.convert(W, free);
        let is_front = eq(b, named, front);
        b.unless(is_front, |b| unlink(b, free));
        let splits = self.splits(b, joined, requested);
        b.if_(
            splits,
            &[],
            |b| {
                let rest = rest(b, block, joined, requested);
                b.store(Width::Word, block, Offset::Words(0), requested);
                b.if_(
                    is_front,
                    &[],
                    |b| {
                        self.set_front(b, rest);
                        b.yield_(&[]);
                    },
                    |b| {
                        b.call(self.list, &[rest]);
                        b.yield_(&[]);
                    },
                );
                b.yield_(&[]);
            },
            |b| {
                b.store(Width::Word, block, Offset::Words(0), joined);
                b.when(is_front, |b| {
                    self.end_arena(b);
                    self.no_front(b);
                });
                b.yield_(&[]);
            },
        );
    }

    /// Defines `nat.sweep()`, which joins every run of free blocks and lists
    /// them all again. It does this only if enough was freed since the last
    /// sweep, and returns whether it did.
    fn sweeping(self, p: &mut Program, sweep_cells: Option<FunctionId>) -> FunctionId {
        let f = declare(p, "nat.sweep", &[], &[W]);
        p.define(f, |b, _| {
            if let Some(sweep_cells) = sweep_cells {
                b.call(sweep_cells, &[]);
            }
            let pays = self.sweep_pays(b);
            b.exit_unless(pays, |b| b.ret(&[pays]));
            self.classes.forget_all(b);
            self.no_front(b);
            let nil = number(b, 0);
            self.store(b, FREED, nil);
            let newest = self.load(b, NEWEST);
            let left = b.loop_(&[newest, nil], &[W], |b, state| {
                let (arena, left) = (state[0], state[1]);
                b.exit_unless(arena, |b| b.break_(&[left]));
                let arena = b.convert(A, arena);
                let left = self.sweep_arena(b, arena, left);
                let next = b.load(Width::Word, arena, Offset::Words(0));
                b.continue_(&[next, left]);
            })[0];
            self.store(b, LEFT, left);
            b.ret(&[pays]);
        });
        f
    }

    /// Returns whether anything was freed since the last sweep, and at least
    /// the part of the heap that [`SWEPT_FOR_ANY`] and [`WORTH_A_SWEEP`] ask
    /// for.
    fn sweep_pays(self, b: &mut Builder<'_>) -> ValueId {
        let listed = self.classes.listed_bytes(b);
        let left = self.load(b, LEFT);
        let listed = b.binary(Binary::Monus, listed, left);
        let freed = self.load(b, FREED);
        let freed = add(b, freed, listed);
        let total = self.load(b, TOTAL);
        let for_any = number(b, SWEPT_FOR_ANY.min(self.max));
        let beyond = b.binary(Binary::Monus, total, for_any);
        let price = b.shift(W, Direction::Down, beyond, WORTH_A_SWEEP);
        // This is true if `freed` is at least `price` and also at least one,
        // since `price` can be zero.
        let one = number(b, 1);
        let below = b.binary(Binary::Monus, price, one);
        lt(b, below, freed)
    }

    /// Joins and lists the free blocks of `arena`. Returns `left` plus the
    /// bytes that went on size lists.
    fn sweep_arena(self, b: &mut Builder<'_>, arena: ValueId, left: ValueId) -> ValueId {
        let end = b.load(Width::Word, arena, Offset::Words(1));
        let end = address(b, arena, end);
        let end = b.convert(W, end);
        let start = number(b, ARENA_WORDS * self.word);
        let first = address(b, arena, start);
        let first = b.convert(W, first);
        let nil = number(b, 0);
        // `run` is the start of the free blocks directly before `at`, or zero.
        b.loop_(&[first, nil, left], &[W], |b, state| {
            let (at, run, left) = (state[0], state[1], state[2]);
            let block = b.convert(A, at);
            let free = self.is_free(b, block);
            b.exit_if(free, |b| {
                let run = b.if_(run, &[W], |b| b.yield_(&[run]), |b| b.yield_(&[at]))[0];
                let size = b.load(Width::Word, block, Offset::Words(0));
                let next = add(b, at, size);
                b.continue_(&[next, run, left]);
            });
            let left = b.if_(
                run,
                &[W],
                |b| {
                    let size = sub(b, at, run);
                    let left = self.list_run(b, run, size, left);
                    b.yield_(&[left]);
                },
                |b| b.yield_(&[left]),
            )[0];
            // The count after the last block is not zero, so a run always ends
            // by there.
            let done = eq(b, at, end);
            b.exit_if(done, |b| b.break_(&[left]));
            let size = b.load(Width::Word, block, Offset::Words(0));
            let size = self.classes.sizes.size(b, size);
            let next = add(b, at, size);
            let nil = number(b, 0);
            b.continue_(&[next, nil, left]);
        })[0]
    }

    /// Makes the `size` bytes at `run` one free block and lists it. Returns
    /// `left`, plus `size` if the block went on a size list.
    fn list_run(self, b: &mut Builder<'_>, run: ValueId, size: ValueId, left: ValueId) -> ValueId {
        let block = b.convert(A, run);
        b.store(Width::Word, block, Offset::Words(0), size);
        b.call(self.list, &[block]);
        let kept = self.classes.keeps(b, size);
        let more = add(b, left, size);
        b.if_(kept, &[W], |b| b.yield_(&[more]), |b| b.yield_(&[left]))[0]
    }

    /// Returns whether a block is free. A block on a size list has the count
    /// `listed`. Any other free block, such as one in a bin, has a count of
    /// zero.
    fn is_free(self, b: &mut Builder<'_>, block: ValueId) -> ValueId {
        let count = b.load(Width::Word, block, Offset::Words(1));
        let nil = number(b, 0);
        let listed = number(b, self.classes.listed);
        let in_bin = eq(b, count, nil);
        let listed = eq(b, count, listed);
        b.binary(Binary::Or, in_bin, listed)
    }

    /// Defines `nat.grow(requested)`, which gets memory from the target and
    /// returns it as a free block with room for `requested` bytes. The block is
    /// in no list.
    fn growing(self, p: &mut Program, fail: FunctionId) -> FunctionId {
        let ask = p.external("grow", &[W], crate::ir::Returns::Values(&[A]));
        let f = declare(p, "nat.grow", &[W], &[W]);
        p.define(f, |b, args| {
            if let Some(mapped) = self.mapped {
                mapped.kept().unmap_all(b);
            }
            let total = self.load(b, TOTAL);
            let around = number(b, (ARENA_WORDS + END_WORDS) * self.word);
            let least = add(b, args[0], around);
            let smaller = lt(b, least, total);
            let wanted = b.if_(
                smaller,
                &[W],
                |b| b.yield_(&[total]),
                |b| b.yield_(&[least]),
            )[0];
            // The first request is for as much as the whole heap. If the target
            // refuses that, ask for the least that is needed.
            let got = b.loop_(&[wanted], &[A, W], |b, state| {
                let page = b.call_one(ask, &[state[0]]);
                let refused = self.refused(b, page, state[0]);
                b.exit_unless(refused, |b| b.break_(&[page, state[0]]));
                let was_least = eq(b, state[0], least);
                b.fail_if(was_least, fail);
                b.continue_(&[least]);
            });
            let (page, bytes) = (got[0], got[1]);
            if let Some(mapped) = self.mapped {
                mapped.fill_fresh(b, page, bytes);
            }
            b.census_arena(page, bytes);
            let grown = add(b, total, bytes);
            self.store(b, TOTAL, grown);
            self.add_arena(b, page, bytes);
        });
        f
    }

    /// Returns whether the target refused a request for `bytes`. It then
    /// returns an address so high that the bytes would run past the end of the
    /// address space.
    fn refused(self, b: &mut Builder<'_>, page: ValueId, bytes: ValueId) -> ValueId {
        let top = number(b, self.max);
        let room = sub(b, top, bytes);
        let from = b.convert(W, page);
        lt(b, room, from)
    }

    /// Returns from the routine with a free block made of the `bytes` at
    /// `page`. They become a new arena, or part of the newest one if they
    /// follow it.
    fn add_arena(self, b: &mut Builder<'_>, page: ValueId, bytes: ValueId) {
        let newest = self.load(b, NEWEST);
        let around = number(b, END_WORDS * self.word);
        let from = b.convert(W, page);
        // Linux is the target that maps large blocks, and it puts each new
        // mapping below the last one. New memory then never follows the newest
        // arena.
        if self.mapped.is_none() {
            self.lengthen_arena(b, newest, from, bytes);
        }
        b.store(Width::Word, page, Offset::Words(0), newest);
        self.store(b, NEWEST, from);
        let end = sub(b, bytes, around);
        b.store(Width::Word, page, Offset::Words(1), end);
        let start = number(b, ARENA_WORDS * self.word);
        let size = sub(b, end, start);
        let first = add(b, from, start);
        self.lone_block(b, first, size);
    }

    /// If the `bytes` at `from` start where the `newest` arena ends, adds them
    /// to that arena and returns from the routine with them as a free block.
    ///
    /// This happens on targets that hand out their memory in order.
    fn lengthen_arena(self, b: &mut Builder<'_>, newest: ValueId, from: ValueId, bytes: ValueId) {
        b.when(newest, |b| {
            let arena = b.convert(A, newest);
            let end = b.load(Width::Word, arena, Offset::Words(1));
            let ends_at = add(b, newest, end);
            let around = number(b, END_WORDS * self.word);
            let past = add(b, ends_at, around);
            let goes_on = eq(b, past, from);
            b.exit_if(goes_on, |b| {
                let end = add(b, end, bytes);
                b.store(Width::Word, arena, Offset::Words(1), end);
                self.lone_block(b, ends_at, bytes);
            });
        });
    }

    /// Writes the count after the last block of the newest arena, if it isn't
    /// written yet.
    fn end_arena(self, b: &mut Builder<'_>) {
        let end = self.load(b, UNENDED);
        b.when(end, |b| {
            let end = b.convert(A, end);
            let held = number(b, self.max);
            b.store(Width::Word, end, Offset::Words(1), held);
            let nil = number(b, 0);
            self.store(b, UNENDED, nil);
        });
    }

    /// Returns from the routine with the `size` bytes at `at` as a free block.
    /// It is the last block of its arena, and the caller makes it the front.
    fn lone_block(self, b: &mut Builder<'_>, at: ValueId, size: ValueId) {
        let block = b.convert(A, at);
        let nil = number(b, 0);
        b.store(Width::Word, block, Offset::Words(0), size);
        b.store(Width::Word, block, Offset::Words(1), nil);
        let end = add(b, at, size);
        self.store(b, UNENDED, end);
        b.ret(&[at]);
    }
}

/// Splits a block of `size` bytes after its first `requested` bytes. Returns
/// the part after them as a free block that is in no list.
fn rest(b: &mut Builder<'_>, block: ValueId, size: ValueId, requested: ValueId) -> ValueId {
    let left = sub(b, size, requested);
    let rest = address(b, block, requested);
    let nil = number(b, 0);
    b.store(Width::Word, rest, Offset::Words(0), left);
    b.store(Width::Word, rest, Offset::Words(1), nil);
    rest
}

/// Returns the first block of the bin at `bin`, or zero.
fn first_in(b: &mut Builder<'_>, bin: ValueId) -> ValueId {
    let bin = b.convert(A, bin);
    b.load(Width::Word, bin, Offset::Words(0))
}

fn unlink(b: &mut Builder<'_>, block: ValueId) {
    let next = b.load(Width::Word, block, NEXT);
    let before = b.load(Width::Word, block, BEFORE);
    let at = b.convert(A, before);
    b.store(Width::Word, at, NEXT, next);
    b.when(next, |b| {
        let next = b.convert(A, next);
        b.store(Width::Word, next, BEFORE, before);
    });
}

/// The sizes for extending `block` into `free`, the free block after it.
/// `joined` is the size of both together, and `requested` is the size that
/// `block` needs.
#[derive(Clone, Copy)]
struct Extended {
    block: ValueId,
    free: ValueId,
    joined: ValueId,
    requested: ValueId,
}

/// Returns the size of `block`, whose word 0 must be its size. If something
/// else also holds the block, the routine returns zero instead.
fn size_held_alone(b: &mut Builder<'_>, block: ValueId) -> ValueId {
    let refs = b.load(Width::Word, block, Offset::Words(1));
    let one = number(b, 1);
    let alone = eq(b, refs, one);
    b.exit_unless(alone, |b| {
        let nil = number(b, 0);
        b.ret(&[nil]);
    });
    b.load(Width::Word, block, Offset::Words(0))
}
