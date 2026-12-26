use super::large::Mapped;
use super::requested::{Requested, bin_count};
use super::{
    A, Binary, Builder, DataId, FunctionId, Heap, Offset, Program, ValueId, W, Width, add, address,
    declare, eq, lt, number, set_length, size64, sub,
};

#[derive(Clone, Copy)]
pub(super) struct CountRoutines {
    pub(super) retain: FunctionId,
    pub(super) release: FunctionId,
    pub(super) fail: FunctionId,
}

#[derive(Clone, Copy)]
pub(super) struct Arena {
    pub(super) word: usize,
    pub(super) max: u64,
    pub(super) empty: DataId,
    pub(super) fail: FunctionId,
    /// The contents of word 0 of a counted cell, if the program builds any.
    pub(super) cells: Option<SizeWord>,
}

/// The contents of word 0 of a block in use. In a free block it is always just
/// the size, so only a release, or a search that passes a block in use, needs
/// this.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(in crate::ir) enum SizeWord {
    /// The block's size.
    #[default]
    Whole,
    /// A cell keeps its size in the bits of `size`, next to other data, and
    /// sets bit 0. A size never has bit 0 set, so any other block still holds
    /// just its size.
    Shared { size: u64 },
}

impl SizeWord {
    /// Computes the size of the block in use whose word 0 is `word`.
    pub(super) fn size(self, b: &mut Builder<'_>, word: ValueId) -> ValueId {
        let Self::Shared { size } = self else {
            return word;
        };
        let one = number(b, 1);
        let shared = b.binary(Binary::And, word, one);
        b.if_(
            shared,
            &[W],
            |b| {
                let mask = number(b, size);
                let size = b.binary(Binary::And, word, mask);
                b.yield_(&[size]);
            },
            |b| b.yield_(&[word]),
        )[0]
    }

    /// Does the same as [`Self::size`] for a word read after a run.
    #[cfg(any(test, feature = "test-support"))]
    const fn size_of(self, word: u64) -> u64 {
        match self {
            Self::Shared { size } if word & 1 == 1 => word & size,
            _ => word,
        }
    }

    /// Reduces word 0 of `block`, which is being freed, to its size.
    fn free(self, b: &mut Builder<'_>, block: ValueId) {
        let Self::Shared { size } = self else {
            return;
        };
        let word = b.load(Width::Word, block, Offset::Words(0));
        let one = number(b, 1);
        let shared = b.binary(Binary::And, word, one);
        b.when(shared, |b| {
            let mask = number(b, size);
            let size = b.binary(Binary::And, word, mask);
            b.store(Width::Word, block, Offset::Words(0), size);
        });
    }
}

struct ClassLookup {
    /// The offset of the list's word from the first list, in bytes.
    offset: ValueId,
    kept: ValueId,
}

pub(super) fn counting(
    p: &mut Program,
    routines: CountRoutines,
    max: u64,
    classes: Option<SizeClasses>,
    sizes: SizeWord,
    mapped: Option<Mapped>,
) {
    p.define(routines.retain, |b, args| {
        let a = args[0];
        let refs = live_count(b, a, routines.fail);
        let immortal = number(b, max);
        let static_ = eq(b, refs, immortal);
        b.unless(static_, |b| {
            let one = number(b, 1);
            let next = add(b, refs, one);
            b.store(Width::Word, a, Offset::Words(1), next);
        });
        b.ret(&[a]);
    });
    define_release(p, routines, max, classes, sizes, mapped);
}

/// Defines the release routine. It tests for the last claim first, because that
/// is the most common case.
fn define_release(
    p: &mut Program,
    CountRoutines { release, fail, .. }: CountRoutines,
    max: u64,
    classes: Option<SizeClasses>,
    sizes: SizeWord,
    mapped: Option<Mapped>,
) {
    p.define(release, |b, args| {
        let a = args[0];
        let refs = b.load(Width::Word, a, Offset::Words(1));
        let next = if classes.is_some() || sizes != SizeWord::Whole || mapped.is_some() {
            let one = number(b, 1);
            let last = eq(b, refs, one);
            b.if_(
                last,
                &[W],
                |b| {
                    b.census_free(a);
                    match (classes, mapped) {
                        (Some(classes), _) => classes.put(b, a, mapped),
                        (None, Some(mapped)) => mapped.give_block(b, a, sizes),
                        (None, None) => {}
                    }
                    sizes.free(b, a);
                    let nil = number(b, 0);
                    b.yield_(&[nil]);
                },
                |b| {
                    let next = one_fewer(b, refs, max, fail);
                    b.yield_(&[next]);
                },
            )[0]
        } else {
            one_fewer(b, refs, max, fail)
        };
        b.store(Width::Word, a, Offset::Words(1), next);
        b.ret(&[]);
    });
}

/// Computes `refs` less one, for a `refs` that isn't one. Fails if the object
/// is already free, and returns from the routine if it is immortal.
fn one_fewer(b: &mut Builder<'_>, refs: ValueId, max: u64, fail: FunctionId) -> ValueId {
    let nil = number(b, 0);
    let freed = eq(b, refs, nil);
    b.fail_if(freed, fail);
    let immortal = number(b, max);
    let static_ = eq(b, refs, immortal);
    b.exit_if(static_, |b| b.ret(&[]));
    let one = number(b, 1);
    sub(b, refs, one)
}

fn live_count(b: &mut Builder<'_>, object: ValueId, fail: FunctionId) -> ValueId {
    let refs = b.load(Width::Word, object, Offset::Words(1));
    let zero = number(b, 0);
    let freed = eq(b, refs, zero);
    b.fail_if(freed, fail);
    refs
}

/// The size of a block's header and `cap` bytes, in whole words.
pub(super) fn block_size(b: &mut Builder<'_>, cap: ValueId, word: usize) -> ValueId {
    let overhead = number(b, size64(4 * word - 1));
    let size = add(b, cap, overhead);
    whole_words(b, size, word)
}

fn whole_words(b: &mut Builder<'_>, size: ValueId, word: usize) -> ValueId {
    let whole_words = number(b, (u64::MAX >> (64 - 8 * word)) & !size64(word - 1));
    b.binary(Binary::And, size, whole_words)
}

/// The entry points of the allocator.
///
/// `search` is a separate routine if the heap grows, or if it has size lists
/// and the program builds counted cells. It is called when the size's list has
/// no block and, in a heap that grows, the front has no room.
#[derive(Clone, Copy)]
pub(super) struct Allocator {
    pub(super) allocate: FunctionId,
    pub(super) search: Option<FunctionId>,
    /// The heap, if it can grow.
    pub(super) requested: Option<Requested>,
}

/// The contents of a newly claimed block, besides its count.
#[derive(Clone, Copy)]
pub(super) enum Claimed {
    /// The size, and `cap` in the word where a natural keeps its length.
    Block { cap: ValueId },
    /// Word 0 of a cell that keeps other data next to its size.
    Cell { shared: ValueId },
}

/// Claims the first `requested` bytes of a free block.
pub(super) fn claim_front(
    b: &mut Builder<'_>,
    block: ValueId,
    requested: ValueId,
    claimed: Claimed,
) {
    let one = number(b, 1);
    b.store(Width::Word, block, Offset::Words(1), one);
    match claimed {
        Claimed::Block { cap } => {
            b.store(Width::Word, block, Offset::Words(0), requested);
            set_length(b, block, cap);
        }
        Claimed::Cell { shared } => {
            b.store(Width::Word, block, Offset::Words(0), shared);
        }
    }
}

/// Claims all of a free block for `cap` bytes. Its word 0 already holds its
/// size.
pub(super) fn claim_whole(b: &mut Builder<'_>, block: ValueId, cap: ValueId) {
    let one = number(b, 1);
    b.store(Width::Word, block, Offset::Words(1), one);
    set_length(b, block, cap);
}

impl Arena {
    pub(super) fn sizes(self) -> SizeWord {
        self.cells.unwrap_or_default()
    }

    /// Returns the shared empty object from the routine if `cap` is zero, and
    /// fails if `cap` is too large.
    pub(super) fn answer_unusual(self, b: &mut Builder<'_>, cap: ValueId) {
        let nil = number(b, 0);
        let is_empty = eq(b, cap, nil);
        b.exit_if(is_empty, |b| {
            let empty = b.address_of(self.empty);
            b.ret(&[empty]);
        });
        // No request this large can be met, and the limit is low enough that
        // the arithmetic on sizes can't wrap.
        let limit = number(b, self.max / 4);
        let huge = lt(b, limit, cap);
        b.fail_if(huge, self.fail);
    }
}

/// The size of the smallest block, in words: a header of three words and one
/// word of digits or fields. A cell with a header of two words leaves one
/// unused if it has a single field.
pub(super) const SMALLEST_BLOCK: u64 = 4;

/// Returns the size of the block for a request of `cap` bytes, as
/// [`block_size`] computes it at run time.
pub(in crate::ir) const fn block_bytes(cap: u64, word: u64) -> u64 {
    (cap + 4 * word - 1) / word * word
}

/// Returns the most bytes that a block for a request of `cap` bytes can have.
///
/// A free block is used whole if splitting it would leave less than the
/// smallest block. A heap that grows also rounds up large requests, but not
/// those for cells, whose size may have to fit next to the tag.
pub(in crate::ir) const fn most_block_bytes(cap: u64, word: u64) -> u64 {
    block_bytes(cap, word) + (SMALLEST_BLOCK - 1) * word
}

/// The way to allocate a counted cell.
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) enum CellBlocks {
    /// The routine takes word 0 of the cell, with the cell's exact size in it.
    Listed(FunctionId),
    /// The routine takes the bytes to request from the allocator, and the data
    /// to add to word 0 next to the block's size.
    Marked(FunctionId),
    /// The allocator itself, for 16-bit words.
    ///
    /// The size is the low byte of word 0, so the code that builds the cell
    /// sets the mark there and stores the high byte. That takes less code than
    /// passing both to a routine.
    InPlace(FunctionId),
}

/// Defines the allocator of cells for a heap without size lists.
///
/// It allocates a block and adds `args[1]` to word 0, next to the size. A call
/// takes less code than the load, mask and store at each place that builds a
/// cell.
pub(super) fn marked_cell_blocks(p: &mut Program, allocate: FunctionId) -> FunctionId {
    let f = declare(p, "nat.cell", &[W, W], &[A]);
    p.define(f, |b, args| {
        let block = b.call_one(allocate, &[args[0]]);
        let size = b.load(Width::Word, block, Offset::Words(0));
        let both = b.binary(Binary::Or, size, args[1]);
        b.store(Width::Word, block, Offset::Words(0), both);
        b.ret(&[block]);
    });
    f
}

/// Defines the allocator of cells for a heap with size lists.
///
/// It takes word 0 of the cell, which includes the size, and returns a block
/// with that word in it. A block from the size's list fits exactly, so it needs
/// no split. A block from the search can be larger, and then keeps its own
/// size.
pub(super) fn cell_blocks(
    p: &mut Program,
    allocator: Allocator,
    classes: SizeClasses,
    Arena { word, max, .. }: Arena,
    size: u64,
) -> FunctionId {
    let f = declare(p, "nat.cell", &[W], &[A]);
    p.define(f, |b, args| {
        let shared = args[0];
        let mask = number(b, size);
        let requested = b.binary(Binary::And, shared, mask);
        classes.take_cell(b, requested, shared);
        if let Some(heap) = allocator.requested {
            heap.split_front(b, requested, Claimed::Cell { shared });
        }
        let search = allocator
            .search
            .expect("the allocator of cells enters the search");
        let header = number(b, size64(3 * word));
        let cap = sub(b, requested, header);
        let block = b.call_one(search, &[cap, requested]);
        let granted = b.load(Width::Word, block, Offset::Words(0));
        let rest = number(b, max & !size);
        let rest = b.binary(Binary::And, shared, rest);
        let both = b.binary(Binary::Or, granted, rest);
        b.store(Width::Word, block, Offset::Words(0), both);
        b.ret(&[block]);
    });
    f
}

/// The number of block sizes, one word apart from the smallest, that have a
/// list of free blocks.
const SIZE_CLASSES: u64 = 32;

/// Lists of free blocks, one for each small size. The globals hold the first
/// block of each list, and word 2 of a listed block points to the next one.
///
/// A listed block's count is one less than an immortal's. The heap's search
/// only takes blocks with a count of zero, so it skips them.
#[derive(Clone, Copy, Debug)]
pub(super) struct SizeClasses {
    heads: DataId,
    pub(super) word: usize,
    pub(super) listed: u64,
    pub(super) sizes: SizeWord,
    /// `nat.free`, which frees a block too large for a list, if the heap can
    /// grow.
    pub(super) free: Option<FunctionId>,
    /// The number of bins of larger blocks, stored after the lists.
    pub(super) bins: u64,
}

impl SizeClasses {
    pub(super) fn append(
        p: &mut Program,
        word: usize,
        max: u64,
        sizes: SizeWord,
        heap: Heap,
    ) -> Self {
        let padding = (word - p.globals().len() % word) % word;
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        let bins = if heap.is_requested() {
            bin_count(size64(word))
        } else {
            0
        };
        let heads = usize::try_from(SIZE_CLASSES + bins).expect("a few lists");
        Self {
            heads: p.global(&vec![0; heads * word]),
            bins,
            word,
            listed: max - 1,
            sizes,
            free: heap
                .is_requested()
                .then(|| declare(p, "nat.free", &[A], &[])),
        }
    }

    pub(super) fn first_bin(self, b: &mut Builder<'_>) -> ValueId {
        let heads = b.address_of(self.heads);
        let lists = number(b, SIZE_CLASSES * size64(self.word));
        address(b, heads, lists)
    }

    pub(super) fn forget_all(self, b: &mut Builder<'_>) {
        let nil = number(b, 0);
        b.loop_(&[nil], &[], |b, state| {
            let end = number(b, (SIZE_CLASSES + self.bins) * size64(self.word));
            let done = eq(b, state[0], end);
            b.exit_if(done, |b| b.break_(&[]));
            let base = b.address_of(self.heads);
            let at = address(b, base, state[0]);
            let nil = number(b, 0);
            b.store(Width::Word, at, Offset::Words(0), nil);
            let word = number(b, size64(self.word));
            let next = add(b, state[0], word);
            b.continue_(&[next]);
        });
    }

    /// Takes every block off the lists and sets its count to zero, so that a
    /// search finds it. Returns a word that isn't zero if there were any.
    pub(super) fn flush(self, b: &mut Builder<'_>) -> ValueId {
        let nil = number(b, 0);
        let any = self.each(b, nil, |b, listed, _, any| {
            let block = b.convert(A, listed);
            let nil = number(b, 0);
            b.store(Width::Word, block, Offset::Words(1), nil);
            b.binary(Binary::Or, any, listed)
        });
        self.forget_all(b);
        any
    }

    pub(super) fn listed_bytes(self, b: &mut Builder<'_>) -> ValueId {
        let nil = number(b, 0);
        self.each(b, nil, |b, _, size, bytes| add(b, bytes, size))
    }

    /// Runs `step` on every listed block and returns its last result. `step`
    /// takes the block's address, its size and the previous result, starting
    /// with `first`.
    fn each(
        self,
        b: &mut Builder<'_>,
        first: ValueId,
        step: impl FnOnce(&mut Builder<'_>, ValueId, ValueId, ValueId) -> ValueId,
    ) -> ValueId {
        let nil = number(b, 0);
        b.loop_(&[nil, first], &[W], |b, state| {
            let (class, result) = (state[0], state[1]);
            let all = number(b, SIZE_CLASSES);
            let done = eq(b, class, all);
            b.exit_if(done, |b| b.break_(&[result]));
            let slot = Self::slot(b, self.heads, class, self.word);
            let head = b.load(Width::Word, slot, Offset::Words(0));
            let width = number(b, size64(self.word));
            let past = b.binary(Binary::Mul, class, width);
            let smallest = number(b, SMALLEST_BLOCK * size64(self.word));
            let size = add(b, smallest, past);
            let result = b.loop_(&[head, result], &[W], |b, state| {
                let (listed, result) = (state[0], state[1]);
                b.exit_unless(listed, |b| b.break_(&[result]));
                let block = b.convert(A, listed);
                let next = b.load(Width::Word, block, Offset::Words(2));
                let result = step(b, listed, size, result);
                b.continue_(&[next, result]);
            })[0];
            let one = number(b, 1);
            let class = add(b, class, one);
            b.continue_(&[class, result]);
        })[0]
    }

    /// Returns the address of the word that holds the first block of `class`.
    fn slot(b: &mut Builder<'_>, heads: DataId, class: ValueId, word: usize) -> ValueId {
        let base = b.address_of(heads);
        let bytes = number(b, size64(word));
        let offset = b.binary(Binary::Mul, class, bytes);
        address(b, base, offset)
    }

    /// Finds the list for a block of `size` bytes, if there is one.
    ///
    /// Sizes are whole words, so a size's distance from the smallest is also
    /// the offset of its list's word. A size below the smallest wraps around to
    /// a large offset, which has no list.
    fn class(self, b: &mut Builder<'_>, size: ValueId) -> ClassLookup {
        let word = size64(self.word);
        let smallest = number(b, SMALLEST_BLOCK * word);
        let offset = sub(b, size, smallest);
        self.class_at(b, offset)
    }

    fn class_at(self, b: &mut Builder<'_>, offset: ValueId) -> ClassLookup {
        let classes = number(b, SIZE_CLASSES * size64(self.word));
        let kept = lt(b, offset, classes);
        ClassLookup { offset, kept }
    }

    fn listed(self, b: &mut Builder<'_>, class: &ClassLookup) -> ValueId {
        let base = b.address_of(self.heads);
        address(b, base, class.offset)
    }

    /// Returns whether blocks of `size` bytes have a list.
    pub(super) fn keeps(self, b: &mut Builder<'_>, size: ValueId) -> ValueId {
        self.class(b, size).kept
    }

    /// Puts the free block at `block` on the list for its size and returns from
    /// the routine. Does nothing if the size has no list.
    pub(super) fn list(self, b: &mut Builder<'_>, block: ValueId, size: ValueId) {
        let class = self.class(b, size);
        b.exit_if(class.kept, |b| {
            let slot = self.listed(b, &class);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            b.store(Width::Word, block, Offset::Words(2), first);
            let named = b.convert(W, block);
            b.store(Width::Word, slot, Offset::Words(0), named);
            let listed = number(b, self.listed);
            b.store(Width::Word, block, Offset::Words(1), listed);
            b.ret(&[]);
        });
    }

    /// Frees the block at `block`, whose last claim is being released. Returns
    /// from the routine if a list or the heap takes the block.
    pub(super) fn put(self, b: &mut Builder<'_>, block: ValueId, mapped: Option<Mapped>) {
        let size = b.load(Width::Word, block, Offset::Words(0));
        let size = self.sizes.size(b, size);
        if self.sizes != SizeWord::Whole {
            b.store(Width::Word, block, Offset::Words(0), size);
        }
        self.list(b, block, size);
        if let Some(mapped) = mapped {
            mapped.give(b, block, size);
        }
        // A buffer in a slot outside the heap has a size of zero, which is too
        // small for a list and must not reach `free`.
        if let Some(free) = self.free {
            let smallest = number(b, SMALLEST_BLOCK * size64(self.word));
            let slot = lt(b, size, smallest);
            b.exit_unless(slot, |b| b.tail_call(free, &[block]));
        }
    }

    /// Returns a block from the list for `requested` bytes, with a count of one
    /// and `shared` in word 0. Does nothing if the list is empty.
    fn take_cell(self, b: &mut Builder<'_>, requested: ValueId, shared: ValueId) {
        let class = self.class(b, requested);
        b.when(class.kept, |b| {
            let slot = self.listed(b, &class);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            let nil = number(b, 0);
            let any = lt(b, nil, first);
            b.exit_if(any, |b| {
                let block = b.convert(A, first);
                let next = b.load(Width::Word, block, Offset::Words(2));
                b.store(Width::Word, slot, Offset::Words(0), next);
                let one = number(b, 1);
                b.store(Width::Word, block, Offset::Words(1), one);
                b.store(Width::Word, block, Offset::Words(0), shared);
                b.ret(&[block]);
            });
        });
    }

    /// Returns a block from the list for `requested` bytes, claimed for `cap`
    /// bytes. It fits exactly, so it needs no split.
    ///
    /// Does nothing if the list is empty. If the size has no list, `larger`
    /// writes the code for that case, including the region's exit.
    pub(super) fn take(
        self,
        b: &mut Builder<'_>,
        requested: ValueId,
        cap: ValueId,
        larger: impl FnOnce(&mut Builder<'_>),
    ) {
        let class = self.class(b, requested);
        self.take_from(b, &class, cap, larger);
    }

    /// Try the size list before computing the full block size. The first
    /// list holds one word of payload, the second two, and so on. Rounding
    /// the last byte's index down to a word gives the list offset directly.
    /// For zero bytes the subtraction wraps, missing all lists.
    ///
    /// On a miss, add back the smallest block size. Pass that size to
    /// `larger` if there is no list and return it if the list was empty.
    pub(super) fn take_first(
        self,
        b: &mut Builder<'_>,
        cap: ValueId,
        larger: impl FnOnce(&mut Builder<'_>, ValueId),
    ) -> ValueId {
        let one = number(b, 1);
        let last = sub(b, cap, one);
        let offset = whole_words(b, last, self.word);
        let class = self.class_at(b, offset);
        let smallest = number(b, SMALLEST_BLOCK * size64(self.word));
        self.take_from(b, &class, cap, |b| {
            let requested = add(b, offset, smallest);
            larger(b, requested);
        });
        add(b, offset, smallest)
    }

    fn take_from(
        self,
        b: &mut Builder<'_>,
        class: &ClassLookup,
        cap: ValueId,
        larger: impl FnOnce(&mut Builder<'_>),
    ) {
        b.if_(
            class.kept,
            &[],
            |b| {
                let slot = self.listed(b, class);
                let first = b.load(Width::Word, slot, Offset::Words(0));
                let nil = number(b, 0);
                let any = lt(b, nil, first);
                b.exit_if(any, |b| {
                    let block = b.convert(A, first);
                    let next = b.load(Width::Word, block, Offset::Words(2));
                    b.store(Width::Word, slot, Offset::Words(0), next);
                    let one = number(b, 1);
                    b.store(Width::Word, block, Offset::Words(1), one);
                    set_length(b, block, cap);
                    b.ret(&[block]);
                });
                b.yield_(&[]);
            },
            larger,
        );
    }
}

pub(super) fn coalescing(p: &mut Program) -> FunctionId {
    let f = declare(p, "nat.coalesce", &[A, W, W], &[W]);
    p.define(f, |b, args| {
        let base = args[0];
        let offset = args[1];
        let pool = args[2];
        let at = address(b, base, offset);
        let size = b.load(Width::Word, at, Offset::Words(0));
        let nil = number(b, 0);
        let merged = b.loop_(&[size], &[W], |b, state| {
            let size = state[0];
            let next = add(b, offset, size);
            let end = eq(b, next, pool);
            b.exit_if(end, |b| b.break_(&[size]));
            let after = address(b, base, next);
            let refs = b.load(Width::Word, after, Offset::Words(1));
            let free = eq(b, refs, nil);
            b.if_(
                free,
                &[],
                |b| {
                    let more = b.load(Width::Word, after, Offset::Words(0));
                    let total = add(b, size, more);
                    b.continue_(&[total]);
                },
                |b| b.break_(&[size]),
            );
        })[0];
        b.ret(&[merged]);
    });
    f
}

pub(super) fn claiming(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.claim", &[A, W, W], &[]);
    p.define(f, |b, args| {
        let at = args[0];
        let requested = args[1];
        let cap = args[2];
        let merged = b.load(Width::Word, at, Offset::Words(0));
        let rest = sub(b, merged, requested);
        let minimum = number(b, SMALLEST_BLOCK * size64(word));
        let tiny = lt(b, rest, minimum);
        let nil = number(b, 0);
        let one = number(b, 1);
        b.unless(tiny, |b| {
            let tail = address(b, at, requested);
            b.store(Width::Word, tail, Offset::Words(0), rest);
            b.store(Width::Word, tail, Offset::Words(1), nil);
            b.store(Width::Word, tail, Offset::Words(2), nil);
            b.store(Width::Word, at, Offset::Words(0), requested);
        });
        b.store(Width::Word, at, Offset::Words(1), one);
        set_length(b, at, cap);
        b.ret(&[]);
    });
    f
}

/// The parts of a program's heap that a test needs to count the claimed blocks.
#[cfg_attr(
    not(any(test, feature = "test-support")),
    expect(dead_code, reason = "only a test reads where the blocks are")
)]
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) struct KeptHeap {
    pub(super) place: Place,
    pub(in crate::ir) sizes: SizeWord,
    pub(super) word: usize,
    /// The count of an object that is never freed.
    pub(super) immortal: u64,
    /// The count of a free block on a size list, if the heap has lists.
    pub(super) listed: Option<u64>,
    /// The slots of the runs of cells, if the program uses runs.
    pub(in crate::ir) runs: Option<KeptRuns>,
    pub(super) kept_pages: Option<DataId>,
}

/// The slots of the runs of cells: their address, number and width.
#[cfg_attr(
    not(any(test, feature = "test-support")),
    expect(dead_code, reason = "only a test walks the runs")
)]
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) struct KeptRuns {
    pub slots: DataId,
    pub count: usize,
    pub stride: u64,
    /// The slots' address in the globals, filled in before the blocks are
    /// counted.
    slots_at: Option<u64>,
}

/// Where a thread's heap is, for a target to give it back as the thread ends.
#[derive(Clone, Copy, Debug, Default)]
pub struct ThreadHeap {
    /// The word that names the newest arena, or zero. Each starts with the
    /// address of the one before, or zero, and how far into it its blocks end,
    /// which is on its last page.
    pub arenas: Option<DataId>,
    /// The slots of the runs of pages kept for large blocks, two words each.
    pub kept_pages: Option<DataId>,
    pub kept_runs: u64,
}

impl Program {
    /// Where the heap of a thread that runs this program is.
    #[must_use]
    pub fn thread_heap(&self) -> ThreadHeap {
        let Some(kept) = self.kept_heap else {
            return ThreadHeap::default();
        };
        ThreadHeap {
            arenas: match kept.place {
                Place::Arenas { newest } => Some(newest),
                Place::Run { .. } | Place::Target => None,
            },
            kept_pages: kept.kept_pages,
            kept_runs: super::kept::SLOTS,
        }
    }
}

impl KeptRuns {
    pub(in crate::ir) const fn new(slots: DataId, count: usize, stride: u64) -> Self {
        Self {
            slots,
            count,
            stride,
            slots_at: None,
        }
    }
}

/// The parts of the heap that runs of cells use. `run` is the count that marks
/// a block as a run, and `most_run` is the largest size of a run in bytes.
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) struct RunsHeap {
    pub allocate: FunctionId,
    /// Frees a block, if the heap can grow.
    pub free: Option<FunctionId>,
    pub sweep: FunctionId,
    pub run: u64,
    pub most_run: u64,
}

impl RunsHeap {
    pub(in crate::ir) fn give(self, b: &mut Builder<'_>, block: ValueId) {
        give(b, self.free, block);
    }

    /// Returns the count that marks a block as a run of cells: one less than a
    /// listed block's, which is one less than an immortal's.
    pub(in crate::ir) const fn run_count(max: u64) -> u64 {
        max - 2
    }
}

/// Frees the block at `block`, whose word 0 must be just its size. A heap that
/// can't grow finds free blocks by their count of zero, so setting that is
/// enough.
pub(super) fn give(b: &mut Builder<'_>, free: Option<FunctionId>, block: ValueId) {
    if let Some(free) = free {
        b.call(free, &[block]);
    } else {
        let nil = number(b, 0);
        b.store(Width::Word, block, Offset::Words(1), nil);
    }
}

impl KeptHeap {
    pub(in crate::ir) const fn with_runs(self, runs: KeptRuns) -> Self {
        Self {
            runs: Some(runs),
            ..self
        }
    }

    pub(super) fn new(place: Place, arena: Arena, classes: Option<SizeClasses>) -> Self {
        Self {
            place,
            sizes: arena.sizes(),
            word: arena.word,
            immortal: arena.max,
            listed: classes.map(|classes| classes.listed),
            runs: None,
            kept_pages: None,
        }
    }

    /// Counts the claimed blocks in the mapping `bytes` at `base`, skipping the
    /// free pages in `kept`.
    #[cfg(any(test, feature = "test-support"))]
    fn claimed_in_mapping(
        self,
        base: u64,
        bytes: &[u8],
        kept: &[std::ops::Range<u64>],
    ) -> Option<usize> {
        let memory = Memory {
            globals: bytes,
            base,
            word: self.word,
        };
        let mut claimed = 0;
        let mut at = 0;
        while at < size64(bytes.len()) {
            if let Some(run) = kept.iter().find(|run| run.start == base + at) {
                at += run.end - run.start;
                continue;
            }
            // A skipped cache line starts with a zero word.
            if memory.word(at)? == 0 {
                at += super::large::LINE;
            }
            claimed += usize::from(self.is_claimed(memory.word(at + size64(self.word))?));
            at += memory.word(at)?;
        }
        Some(claimed)
    }

    /// Returns whether a block with this count is claimed. Free, listed and
    /// immortal blocks aren't.
    #[cfg(any(test, feature = "test-support"))]
    fn is_claimed(self, count: u64) -> bool {
        count != 0 && count != self.immortal && Some(count) != self.listed
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Place {
    /// The blocks are end to end in one global. The second word of `state` is
    /// the number of bytes in use.
    #[cfg_attr(
        not(any(test, feature = "test-support")),
        expect(dead_code, reason = "only a test reads where the blocks are")
    )]
    Run { blocks: DataId, state: DataId },
    /// A list of arenas. The first word of `newest` is the newest arena's
    /// address.
    Arenas { newest: DataId },
    /// Memory from the target, which can't be read after a run.
    Target,
}

/// Counts the claimed blocks in `program`'s heap at the end of `evaluation`.
/// Returns `None` if the target owns the heap's memory or the heap is corrupt.
#[cfg(any(test, feature = "test-support"))]
#[must_use]
pub fn live_objects(
    program: &Program,
    evaluation: &crate::ir::evaluate::Evaluation,
) -> Option<usize> {
    let Some(mut kept) = program.kept_heap else {
        return Some(0);
    };
    if let Some(runs) = &mut kept.runs {
        runs.slots_at = Some(u64::from(program.datum(runs.slots).start));
    }
    let memory = Memory {
        globals: &evaluation.globals,
        base: crate::ir::evaluate::globals_base(program).ok()?,
        word: kept.word,
    };
    let runs = match kept.place {
        Place::Run { blocks, state } => {
            let start = u64::from(program.datum(blocks).start);
            let used = memory.word(u64::from(program.datum(state).start) + size64(kept.word))?;
            vec![(start, start + used)]
        }
        Place::Arenas { newest } => memory.arenas(u64::from(program.datum(newest).start))?,
        Place::Target => return None,
    };
    let kept_pages = match kept.kept_pages {
        Some(slots) => memory.kept_pages(u64::from(program.datum(slots).start))?,
        None => Vec::new(),
    };
    let mapped = evaluation
        .mappings
        .iter()
        .map(|(&base, bytes)| kept.claimed_in_mapping(base, bytes, &kept_pages))
        .sum::<Option<usize>>()?;
    runs.into_iter()
        .map(|(start, end)| memory.claimed_blocks(start, end, kept))
        .sum::<Option<usize>>()
        .map(|claimed| claimed + mapped)
}

#[cfg(any(test, feature = "test-support"))]
struct Memory<'a> {
    globals: &'a [u8],
    base: u64,
    word: usize,
}

#[cfg(any(test, feature = "test-support"))]
impl Memory<'_> {
    fn word(&self, at: u64) -> Option<u64> {
        let at = usize::try_from(at).ok()?;
        let bytes = self.globals.get(at..at.checked_add(self.word)?)?;
        let mut value = [0; 8];
        value[..self.word].copy_from_slice(bytes);
        Some(u64::from_le_bytes(value))
    }

    /// Returns the runs of free pages kept for the next large blocks.
    fn kept_pages(&self, slots: u64) -> Option<Vec<std::ops::Range<u64>>> {
        let word = size64(self.word);
        (0..super::kept::SLOTS)
            .map(|slot| {
                let at = slots + 2 * word * slot;
                let base = self.word(at)?;
                Some(base..base + self.word(at + word)?)
            })
            .filter(|run| run.as_ref().is_none_or(|run| !run.is_empty()))
            .collect()
    }

    /// Returns the start and end of the blocks in each arena. `newest` is the
    /// offset of the word that points to the newest arena, and each arena
    /// points to the one before it.
    fn arenas(&self, newest: u64) -> Option<Vec<(u64, u64)>> {
        let word = size64(self.word);
        let mut runs = Vec::new();
        let mut next = self.word(newest)?;
        while next != 0 {
            let at = next.checked_sub(self.base)?;
            let end = self.word(at + word)?;
            runs.push((at + super::requested::ARENA_WORDS * word, at + end));
            next = self.word(at)?;
            if runs.len() > 1 << 16 {
                return None;
            }
        }
        Some(runs)
    }

    /// Counts the claimed blocks from `start` to `end`. Word 1 of a block is
    /// its count, which is zero if the block is free.
    fn claimed_blocks(&self, start: u64, end: u64, kept: KeptHeap) -> Option<usize> {
        let word = size64(self.word);
        let (mut at, mut claimed) = (start, 0);
        while at < end {
            let count = self.word(at + word)?;
            let first = self.word(at)?;
            let size = if count == 0 {
                first
            } else {
                kept.sizes.size_of(first)
            };
            if size == 0 || at + size > end {
                return None;
            }
            claimed += match kept.runs {
                Some(runs) if count == RunsHeap::run_count(kept.immortal) => {
                    self.claimed_cells(at, size, runs, kept)?
                }
                _ => usize::from(kept.is_claimed(count)),
            };
            at += size;
        }
        Some(claimed)
    }

    /// Counts the claimed cells in the run at `at`, which has `size` bytes. The
    /// newest run of a size is only partly filled, up to an address stored in
    /// its slot.
    fn claimed_cells(&self, at: u64, size: u64, runs: KeptRuns, kept: KeptHeap) -> Option<usize> {
        let word = size64(self.word);
        let cell = self.word(at + 2 * word)?;
        let slots = runs.slots_at?;
        let filled = (0..size64(runs.count))
            .map(|index| slots + index * runs.stride)
            .find(|&slot| self.word(slot + 3 * word) == Some(self.base + at))
            .map(|slot| self.word(slot + word).map(|filled| filled - self.base));
        let end = match filled {
            Some(filled) => filled?,
            None => at + size,
        };
        let (mut next, mut claimed) = (at + 4 * word, 0);
        while cell > 0 && next + cell <= end {
            let count = self.word(next)?;
            claimed += usize::from(count != 0 && count != kept.immortal);
            next += cell;
        }
        Some(claimed)
    }
}
