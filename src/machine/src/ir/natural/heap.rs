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
    /// What word 0 of a counted cell holds, where the program builds any.
    pub(super) cells: Option<SizeWord>,
}

/// What word 0 of a block in use holds. A free block's is always its size
/// alone, so only a search passing a block in use, and a release, ask.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(in crate::ir) enum SizeWord {
    /// Its size.
    #[default]
    Whole,
    /// A cell's holds its size in the bits of `size`, beside what else the
    /// cell keeps there, and sets bit 0, which no size does. Any other
    /// block's is its size.
    Shared { size: u64 },
}

impl SizeWord {
    /// The size of the block in use whose word 0 is `word`.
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

    /// The size of a block in use whose word 0 is `word`, read after a run.
    #[cfg(any(test, feature = "test-support"))]
    const fn size_of(self, word: u64) -> u64 {
        match self {
            Self::Shared { size } if word & 1 == 1 => word & size,
            _ => word,
        }
    }

    /// Leave the block at `block`, which is being freed, its size alone.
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
    /// How far into the lists the word of this one lies, in bytes.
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

/// Most claims given up are the last, so that is asked first.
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

/// One claim fewer than `refs`, which is not the last. An immortal object
/// has no count to lower: the routine returns.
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

/// A block's header and `cap` bytes, in whole words.
pub(super) fn block_size(b: &mut Builder<'_>, cap: ValueId, word: usize) -> ValueId {
    let overhead = number(b, size64(4 * word - 1));
    let size = add(b, cap, overhead);
    let whole_words = number(b, (u64::MAX >> (64 - 8 * word)) & !size64(word - 1));
    b.binary(Binary::And, size, whole_words)
}

/// The allocator's entries. Where blocks are kept on size lists and cells
/// share word 0, the search is a routine of its own, entered where a list
/// has no block, as the allocator of cells does too. So it is on a heap
/// that grows, whose front is split before the search is entered.
#[derive(Clone, Copy)]
pub(super) struct Allocator {
    pub(super) allocate: FunctionId,
    pub(super) search: Option<FunctionId>,
    /// The heap, where it grows.
    pub(super) requested: Option<Requested>,
}

/// What a block split from the front of a free one holds beside its count.
#[derive(Clone, Copy)]
pub(super) enum Claimed {
    /// Its size, and the capacity asked for where a natural keeps its length.
    Block { cap: ValueId },
    /// The word 0 a cell that shares it asked for.
    Cell { shared: ValueId },
}

/// Claim the front `requested` bytes of a free block.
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

/// Claim a free block, whose word 0 is its size, for `cap` bytes.
pub(super) fn claim_whole(b: &mut Builder<'_>, block: ValueId, cap: ValueId) {
    let one = number(b, 1);
    b.store(Width::Word, block, Offset::Words(1), one);
    set_length(b, block, cap);
}

impl Arena {
    /// What word 0 of a block in use holds.
    pub(super) fn sizes(self) -> SizeWord {
        self.cells.unwrap_or_default()
    }

    /// Return the one empty object for a request for no bytes, and fail for
    /// one too large to meet.
    pub(super) fn answer_unusual(self, b: &mut Builder<'_>, cap: ValueId) {
        let nil = number(b, 0);
        let is_empty = eq(b, cap, nil);
        b.exit_if(is_empty, |b| {
            let empty = b.address_of(self.empty);
            b.ret(&[empty]);
        });
        // Far below what could wrap: no request that large is met.
        let limit = number(b, self.max / 4);
        let huge = lt(b, limit, cap);
        b.fail_if(huge, self.fail);
    }
}

/// The size of the smallest block, in words: a header of three and a word
/// of digits or fields. A cell that shares word 0 has a header of two, so
/// one of a single field leaves a word unused.
pub(super) const SMALLEST_BLOCK: u64 = 4;

/// The bytes of the block a request for `cap` bytes asks for, as
/// [`block_size`] computes them while the program runs.
pub(in crate::ir) const fn block_bytes(cap: u64, word: u64) -> u64 {
    (cap + 4 * word - 1) / word * word
}

/// The most bytes a block answering a request for `cap` bytes holds: a
/// free block is taken whole where splitting it would leave less than the
/// smallest block. A heap that grows rounds a large request up first, but
/// not a cell's, whose size may have to fit beside its tag.
pub(in crate::ir) const fn most_block_bytes(cap: u64, word: u64) -> u64 {
    block_bytes(cap, word) + (SMALLEST_BLOCK - 1) * word
}

/// How a cell that shares word 0 is given its block.
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) enum CellBlocks {
    /// A routine taking the word a block just large enough holds.
    Listed(FunctionId),
    /// A routine taking the bytes to ask the allocator for, then what the
    /// word holds beside the block's size.
    Marked(FunctionId),
    /// The allocator, on a 16-bit word, where the size is the word's low
    /// byte: the mark is set there and the high byte stored where the cell
    /// is built, which is smaller than passing both to a routine.
    InPlace(FunctionId),
}

/// The allocator of cells that share word 0, where blocks are kept on no
/// size list: the allocator's block, with `rest` beside its size. One
/// call is smaller than the load, the mask and the store where each cell
/// is built.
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

/// The allocator of cells that share word 0, where blocks are kept on
/// size lists. It takes the word a cell of the size asked for holds
/// there, and answers a block holding it, but for the size where the block
/// was left larger. A block from its size's list is exactly as large, so
/// it is claimed here with no split to try.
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

/// How many sizes of block, a word apart from the smallest, keep a list of
/// their free blocks.
const SIZE_CLASSES: u64 = 32;

/// Lists of free blocks, one for each small size, kept in the globals as
/// the first block of each. A block on a list says where the next is in
/// its third word, which a live block holds its length in, and holds a
/// count of one short of an immortal's, so the heap's search, which takes
/// only blocks counting zero, passes over it.
#[derive(Clone, Copy, Debug)]
pub(super) struct SizeClasses {
    heads: DataId,
    pub(super) word: usize,
    /// The count a block on a list holds.
    pub(super) listed: u64,
    pub(super) sizes: SizeWord,
    /// Where the heap grows, `nat.free`, which is given each block too large
    /// for a list.
    pub(super) free: Option<FunctionId>,
    /// How many bins of larger blocks follow the lists.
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

    /// Where the first bin is.
    pub(super) fn first_bin(self, b: &mut Builder<'_>) -> ValueId {
        let heads = b.address_of(self.heads);
        let lists = number(b, SIZE_CLASSES * size64(self.word));
        address(b, heads, lists)
    }

    /// Empty the lists and the bins.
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

    /// Give every listed block back to a search for blocks that count zero.
    /// Returns whether there was one, as a word that is not zero.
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

    /// How many bytes the lists hold.
    pub(super) fn listed_bytes(self, b: &mut Builder<'_>) -> ValueId {
        let nil = number(b, 0);
        self.each(b, nil, |b, _, size, bytes| add(b, bytes, size))
    }

    /// Run `step` on every listed block, with where it lies, the size of its
    /// list's blocks and what the step before returned, `first` at the
    /// start. Returns what the last did.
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

    /// The word holding the first block of `class`'s list.
    fn slot(b: &mut Builder<'_>, heads: DataId, class: ValueId, word: usize) -> ValueId {
        let base = b.address_of(heads);
        let bytes = number(b, size64(word));
        let offset = b.binary(Binary::Mul, class, bytes);
        address(b, base, offset)
    }

    /// The list a block of `size` bytes is kept on, and whether it is kept
    /// on one: a size below the smallest wraps past the last class. A size
    /// is whole words, so how far it is past the smallest block is how far
    /// its list's word is into the lists.
    fn class(self, b: &mut Builder<'_>, size: ValueId) -> ClassLookup {
        let word = size64(self.word);
        let smallest = number(b, SMALLEST_BLOCK * word);
        let offset = sub(b, size, smallest);
        let classes = number(b, SIZE_CLASSES * word);
        let kept = lt(b, offset, classes);
        ClassLookup { offset, kept }
    }

    /// The word holding the first block of the list `class` finds.
    fn listed(self, b: &mut Builder<'_>, class: &ClassLookup) -> ValueId {
        let base = b.address_of(self.heads);
        address(b, base, class.offset)
    }

    /// Whether a block of `size` bytes is kept on a list.
    pub(super) fn keeps(self, b: &mut Builder<'_>, size: ValueId) -> ValueId {
        self.class(b, size).kept
    }

    /// Put the free block at `block`, of `size` bytes, on its size's list,
    /// and return, where it has one.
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

    /// Give back the block at `block`, whose last claim is going, and
    /// return, where a list or the heap is given it.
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
        // A buffer slot outside the heap counts its size as zero, which is
        // below the lists too.
        if let Some(free) = self.free {
            let smallest = number(b, SMALLEST_BLOCK * size64(self.word));
            let slot = lt(b, size, smallest);
            b.exit_unless(slot, |b| b.tail_call(free, &[block]));
        }
    }

    /// Return a block of exactly `requested` bytes from its size's list,
    /// counted once and holding `shared` in word 0, where the list has one.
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

    /// Return a block of `requested` bytes from its size's list, claimed for
    /// `cap` bytes, where the list has one. A listed block is exactly that
    /// large, so there is nothing to split. For a size too large for
    /// a list, `larger` says how the region it is given ends.
    pub(super) fn take(
        self,
        b: &mut Builder<'_>,
        requested: ValueId,
        cap: ValueId,
        larger: impl FnOnce(&mut Builder<'_>),
    ) {
        let class = self.class(b, requested);
        b.if_(
            class.kept,
            &[],
            |b| {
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

/// Where a program's heap keeps its blocks, so that a test can count those
/// still claimed after a run.
#[cfg_attr(
    not(any(test, feature = "test-support")),
    expect(dead_code, reason = "only a test reads where the blocks are")
)]
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) struct KeptHeap {
    pub(super) place: Place,
    pub(in crate::ir) sizes: SizeWord,
    pub(super) word: usize,
    /// The count of an object no release frees.
    pub(super) immortal: u64,
    /// The count of a free block on a size list, where there are lists.
    pub(super) listed: Option<u64>,
    /// Where the program keeps cells in runs, the slots of their sizes.
    pub(in crate::ir) runs: Option<KeptRuns>,
    /// The slots of the runs of pages kept for the next large blocks.
    pub(super) kept_pages: Option<DataId>,
}

/// The slots of the sizes of cells kept in runs: where they lie, how many
/// there are and how wide each is.
#[cfg_attr(
    not(any(test, feature = "test-support")),
    expect(dead_code, reason = "only a test walks the runs")
)]
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) struct KeptRuns {
    pub slots: DataId,
    pub count: usize,
    pub stride: u64,
    /// Where the slots lie in the globals, once read.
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

/// What runs of cells take from the heap: its allocator and what gives a
/// block back, the routine giving empty runs back that the heap calls before
/// it grows, the count that marks a run, and the most bytes a run grows to.
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) struct RunsHeap {
    pub allocate: FunctionId,
    /// Gives back a block no longer in use, where the heap grows.
    pub free: Option<FunctionId>,
    pub sweep: FunctionId,
    pub run: u64,
    pub most_run: u64,
}

impl RunsHeap {
    /// Give back the block at `block`, whose word 0 is its size alone.
    pub(in crate::ir) fn give(self, b: &mut Builder<'_>, block: ValueId) {
        give(b, self.free, block);
    }

    /// The count that marks a block holding a run of cells: below a listed
    /// block's, which is below an immortal's.
    pub(in crate::ir) const fn run_count(max: u64) -> u64 {
        max - 2
    }
}

/// Give back the block at `block`, whose word 0 is its size alone, to
/// `free`, where the heap grows. Another finds it by its count of zero.
pub(super) fn give(b: &mut Builder<'_>, free: Option<FunctionId>, block: ValueId) {
    if let Some(free) = free {
        b.call(free, &[block]);
    } else {
        let nil = number(b, 0);
        b.store(Width::Word, block, Offset::Words(1), nil);
    }
}

impl KeptHeap {
    /// Note that cells are kept in runs, whose sizes' slots `runs` says.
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

    /// How many blocks in the mapping `bytes` at `base` hold a claim, where
    /// the pages in `kept` hold none.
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
            // A skipped line starts with zero.
            if memory.word(at)? == 0 {
                at += super::large::LINE;
            }
            claimed += usize::from(self.is_claimed(memory.word(at + size64(self.word))?));
            at += memory.word(at)?;
        }
        Some(claimed)
    }

    /// Whether a block whose count is `count` holds a claim a release may
    /// give up.
    #[cfg(any(test, feature = "test-support"))]
    fn is_claimed(self, count: u64) -> bool {
        count != 0 && count != self.immortal && Some(count) != self.listed
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Place {
    /// One run in the globals, and the global whose second word is how
    /// many bytes of it are in use.
    #[cfg_attr(
        not(any(test, feature = "test-support")),
        expect(dead_code, reason = "only a test reads where the blocks are")
    )]
    Run { blocks: DataId, state: DataId },
    /// Arenas, and the global whose first word is where the newest lies.
    Arenas { newest: DataId },
    /// Memory the target hands over, which a run does not show.
    Target,
}

/// How many blocks of `program`'s heap hold a claim when `evaluation`
/// ended; `None` where the heap is the target's, or reads as no heap could.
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

/// The globals at the end of a run, read a word at a time.
#[cfg(any(test, feature = "test-support"))]
struct Memory<'a> {
    globals: &'a [u8],
    /// The address of the first byte.
    base: u64,
    word: usize,
}

#[cfg(any(test, feature = "test-support"))]
impl Memory<'_> {
    /// The word `at` bytes into the globals.
    fn word(&self, at: u64) -> Option<u64> {
        let at = usize::try_from(at).ok()?;
        let bytes = self.globals.get(at..at.checked_add(self.word)?)?;
        let mut value = [0; 8];
        value[..self.word].copy_from_slice(bytes);
        Some(u64::from_le_bytes(value))
    }

    /// The runs of pages kept for the next large blocks, whose slots lie at
    /// `slots`.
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

    /// Where each arena's blocks begin and end, from the newest, which the
    /// word at `newest` names, to the oldest.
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

    /// How many blocks from `start` to `end` hold a claim a release may
    /// give up: word 1 of a block is its count, zero where it is free.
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

    /// How many cells of the run at `at`, `size` bytes, hold a claim: the
    /// newest run of its size is filled only to where its slot says.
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
