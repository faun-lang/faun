//! A heap that asks the target for more memory as it fills.
//!
//! Its memory is a list of arenas, the newest first, each at least as large
//! as the heap before it, so a program asks the target a number of times
//! logarithmic in what it holds. An arena's blocks lie end to end, and a
//! count that is not zero follows the last, so a block can be joined to a
//! free one after it without asking whether it is the last.
//!
//! A free block is in one of three places:
//!
//! - One of a size in [`SizeClasses`] is on that size's list, and holds a
//!   count that says so. Another such request takes it, and nothing joins it.
//! - A larger one is in a bin, a list of blocks between a power of two and
//!   the next, linked both ways. It counts zero.
//! - One is the front, which most new blocks are split from. It counts zero.
//!
//! A block freed that is too large for a size list is joined to the free
//! blocks after it, as far as the first that does not count zero. Joining it
//! to one before it would take a word at the end of each block. Instead,
//! where nothing listed has room, the heap is swept: every run of free
//! blocks becomes one, and all are listed again. A sweep passes every block,
//! so it waits until enough was freed since the last to pay for it, and
//! where too little was, the heap grows.
//!
//! A large size is rounded up, by at most a 64th, so that a block freed has
//! room for the next request of nearly its size.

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

/// Words at the start of every arena: the next arena, zero after the
/// oldest, and where its blocks end.
pub(super) const ARENA_WORDS: u64 = 2;
/// Words after an arena's blocks, laid out as a header: a size, which is
/// never read, and a count that is not zero.
const END_WORDS: u64 = 2;

/// Where a block in a bin holds the next, and the one before it. The first
/// holds the address two words before its bin, so that it too is taken out
/// by writing word 2 of the one before.
const NEXT: Offset = Offset::Words(2);
const BEFORE: Offset = Offset::Words(3);

/// The first bin holds blocks of fewer words than this, and every other
/// blocks of up to twice the one before, but the last, which holds all that
/// are larger. No size list holds as many words.
const FIRST_BIN_WORDS: u64 = 64;
/// How many blocks of the first bin that may have room are asked, before a
/// block is taken from the next, where every one has.
const TRIES: u64 = 4;
/// The part of a bin's upper limit that sizes in it are whole multiples of,
/// as a shift: a 64th of the smallest.
const ROUNDED: u16 = 7;

/// A heap no larger than this is swept for anything freed: a small program
/// holds no more than it needs.
const SWEPT_FOR_ANY: u64 = 1 << 20;
/// The part of a larger heap that must have been freed for a sweep to pay,
/// as a shift.
const WORTH_A_SWEEP: u16 = 4;

/// The words of the heap's state: the newest arena.
const NEWEST: u8 = 0;
/// The free block that new ones are split from, or zero.
const FRONT: u8 = 1;
/// How many bytes the heap holds, counting what it first asks for twice.
const TOTAL: u8 = 2;
/// How many bytes were freed since the last sweep, but for blocks on the
/// size lists.
const FREED: u8 = 3;
/// How many bytes the last sweep left on the size lists.
const LEFT: u8 = 4;
/// Where the blocks of the newest arena end, until the count there is
/// written, and zero after. The front alone reaches it till then, and nothing
/// asks what follows the front. So the last page of an arena is not touched
/// before the rest is used up.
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
    /// `nat.list(block)`: puts a free block, whose word 0 is its size, on
    /// its size's list or in its bin.
    list: FunctionId,
    /// `nat.bin(size)`: the word holding the first block of the size's bin,
    /// and the bin's upper limit.
    bin: FunctionId,
    /// `nat.fit(bin, requested)`: a block with room for `requested` bytes
    /// taken out of `bin` or a later one, or zero.
    fit: FunctionId,
}

/// The allocator of a heap that grows, whose first arena is `first_bytes`
/// large. `sweep_cells` gives back the runs of cells found empty.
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
    // Taking a listed block or splitting the front needs no frame, and the
    // search takes the capacity first, where the request leaves it.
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

/// How many bins a heap of `word`-byte words has: the last holds the blocks
/// that are as large as a mapped one.
pub(super) fn bin_count(word: u64) -> u64 {
    let largest = LARGE_BYTES.min(1 << (8 * word - 1));
    u64::from((largest / (FIRST_BIN_WORDS * word)).ilog2()) + 2
}

impl Requested {
    /// The heap's state and bins, and its routines, not yet defined.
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

    /// Make `block`, free and in no list, the front.
    fn set_front(self, b: &mut Builder<'_>, block: ValueId) {
        let named = b.convert(W, block);
        self.store(b, FRONT, named);
    }

    /// Leave no block the front.
    fn no_front(self, b: &mut Builder<'_>) {
        let nil = number(b, 0);
        self.store(b, FRONT, nil);
    }

    /// The fewest bytes left of a free block that make a block of their own.
    const fn smallest(self) -> u64 {
        SMALLEST_BLOCK * self.word
    }

    /// Whether a free block of `size` bytes leaves room for another block
    /// after `requested` bytes.
    fn splits(self, b: &mut Builder<'_>, size: ValueId, requested: ValueId) -> ValueId {
        let short = number(b, self.smallest() - 1);
        let short = add(b, requested, short);
        lt(b, short, size)
    }

    /// Return a block of `requested` bytes split from the front, where that
    /// leaves at least the smallest block behind.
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

    /// Return the front whole, claimed for `cap` bytes, where it has
    /// `requested`.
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

    /// `nat.large(cap, requested)`: a block too large for a size list, from
    /// the bins where one has room, and else from the front.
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

    /// `requested` bytes, of the bin whose limit is `limit`, rounded up, but
    /// not to as many as a mapped block holds.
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

    /// `nat.search(cap, requested)`: a block where no list of its size gave
    /// one. Where the front has no room, a block that has becomes the front,
    /// for this request and those after it.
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
            // From here on the front may be the block before another.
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
            // What the target gives has room, so the front does next.
            let grown = b.call_one(grow, &[requested]);
            self.replace_front(b, grown);
            b.continue_(&[]);
        });
    }

    /// Make the block at `found`, free and in no list, the front, and give
    /// back the one that was. That is joined to the new one where it begins
    /// at its end.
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
        // Word 2 of what lies two words before a bin is the bin.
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
            // The last bin has no next, and few blocks as large.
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

    /// `nat.free(block)`: give back a block, whose word 0 is its size alone,
    /// joined to the free blocks after it.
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

    /// `nat.extend(block, cap)`: make the block at `block`, whose word 0 is
    /// its size, hold `cap` bytes, more than it does, and return where it
    /// lies now, or zero where it could not. A block in the heap can where
    /// nothing else holds it and a free block with the room follows it. A
    /// mapped block moves where its mapping cannot grow. Word 2 is the
    /// caller's to write.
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
            // A request so large it wraps is smaller than the block.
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

    /// Give a block the front of the free block after it, or all of it where
    /// too little would be left.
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

    /// `nat.sweep()`: join every run of free blocks and list all anew, where
    /// what was freed since the last sweep pays for passing every block.
    /// Returns whether it did.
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

    /// Whether [`WORTH_A_SWEEP`] of the heap past [`SWEPT_FOR_ANY`] was freed
    /// since the last sweep, and anything at all.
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
        // At least the price, and more than nothing where that is zero.
        let one = number(b, 1);
        let below = b.binary(Binary::Monus, price, one);
        lt(b, below, freed)
    }

    /// Join and list the free blocks of `arena`. Returns `left` and the
    /// bytes of those put on size lists.
    fn sweep_arena(self, b: &mut Builder<'_>, arena: ValueId, left: ValueId) -> ValueId {
        let end = b.load(Width::Word, arena, Offset::Words(1));
        let end = address(b, arena, end);
        let end = b.convert(W, end);
        let start = number(b, ARENA_WORDS * self.word);
        let first = address(b, arena, start);
        let first = b.convert(W, first);
        let nil = number(b, 0);
        // Where the free blocks just before `at` begin, or zero.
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
            // The count after the last block is not zero, so no run passes it.
            let done = eq(b, at, end);
            b.exit_if(done, |b| b.break_(&[left]));
            let size = b.load(Width::Word, block, Offset::Words(0));
            let size = self.classes.sizes.size(b, size);
            let next = add(b, at, size);
            let nil = number(b, 0);
            b.continue_(&[next, nil, left]);
        })[0]
    }

    /// Make the `size` bytes at `run` one free block and list it. Returns
    /// `left`, and the bytes where a size list took them.
    fn list_run(self, b: &mut Builder<'_>, run: ValueId, size: ValueId, left: ValueId) -> ValueId {
        let block = b.convert(A, run);
        b.store(Width::Word, block, Offset::Words(0), size);
        b.call(self.list, &[block]);
        let kept = self.classes.keeps(b, size);
        let more = add(b, left, size);
        b.if_(kept, &[W], |b| b.yield_(&[more]), |b| b.yield_(&[left]))[0]
    }

    /// Whether the block at `block` is free, on a size list or not.
    fn is_free(self, b: &mut Builder<'_>, block: ValueId) -> ValueId {
        let count = b.load(Width::Word, block, Offset::Words(1));
        let nil = number(b, 0);
        let listed = number(b, self.classes.listed);
        let in_bin = eq(b, count, nil);
        let listed = eq(b, count, listed);
        b.binary(Binary::Or, in_bin, listed)
    }

    /// `nat.grow(requested)`: a free block with room for `requested` bytes,
    /// in no list, from the target.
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
            // Refused as much as the heap so far, the target is asked for as
            // much as is needed.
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

    /// Whether the target had no `bytes` to give: it then answers an address
    /// they would run past the end of the address space from.
    fn refused(self, b: &mut Builder<'_>, page: ValueId, bytes: ValueId) -> ValueId {
        let top = number(b, self.max);
        let room = sub(b, top, bytes);
        let from = b.convert(W, page);
        lt(b, room, from)
    }

    /// Return the free block of the `bytes` at `page`, a new arena.
    fn add_arena(self, b: &mut Builder<'_>, page: ValueId, bytes: ValueId) {
        let newest = self.load(b, NEWEST);
        let around = number(b, END_WORDS * self.word);
        let from = b.convert(W, page);
        // Linux, which maps large blocks, puts a new mapping below the last.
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

    /// Where the target hands out memory in one run, the `bytes` at `from`
    /// begin where the `newest` arena ends: make that longer, and return
    /// them as a free block.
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

    /// Write the count after the last block of the newest arena, where none is
    /// yet.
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

    /// Return the `size` bytes at `at` as a free block, the last of its
    /// arena, which is to be the front.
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

/// Make what is left of `block`, of `size` bytes, past the first
/// `requested` a free block, in no list yet.
fn rest(b: &mut Builder<'_>, block: ValueId, size: ValueId, requested: ValueId) -> ValueId {
    let left = sub(b, size, requested);
    let rest = address(b, block, requested);
    let nil = number(b, 0);
    b.store(Width::Word, rest, Offset::Words(0), left);
    b.store(Width::Word, rest, Offset::Words(1), nil);
    rest
}

/// The first block of the bin at the address `bin`, or zero.
fn first_in(b: &mut Builder<'_>, bin: ValueId) -> ValueId {
    let bin = b.convert(A, bin);
    b.load(Width::Word, bin, Offset::Words(0))
}

/// Take the free block at `block` out of its bin.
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

/// A block, the free one at its end, how many bytes they come to, and how
/// many of them the block is to hold.
#[derive(Clone, Copy)]
struct Extended {
    block: ValueId,
    free: ValueId,
    joined: ValueId,
    requested: ValueId,
}

/// The size of `block`, whose word 0 is its size, after a return of zero
/// where something else holds it.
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
