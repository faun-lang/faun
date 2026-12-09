use super::large::Mapped;
use super::packed_buffer;
use super::{
    A, Binary, Builder, DataId, FunctionId, Heap, Offset, Program, ValueId, W, Width, add, address,
    declare, eq, header, lt, number, set_length, size64, sub,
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
    pub(super) packed: bool,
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
    Shared {
        size: u64,
    },
    Packed {
        cells: Option<u64>,
    },
}

impl SizeWord {
    pub(in crate::ir) const fn with_buffers(cells: Option<Self>) -> Self {
        let cells = if let Some(Self::Shared { size }) = cells {
            Some(size)
        } else {
            None
        };
        Self::Packed { cells }
    }

    const fn cells(self) -> Self {
        match self {
            Self::Packed { cells: Some(size) } => Self::Shared { size },
            Self::Packed { cells: None } => Self::Whole,
            old => old,
        }
    }

    fn is_free(self, b: &mut Builder<'_>, block: ValueId, first: Option<ValueId>) -> ValueId {
        let busy = self.busy(b, block, first);
        let zero = number(b, 0);
        eq(b, busy, zero)
    }

    fn busy(self, b: &mut Builder<'_>, block: ValueId, first: Option<ValueId>) -> ValueId {
        let refs = b.load(Width::Word, block, Offset::Words(1));
        if matches!(self, Self::Packed { .. }) {
            let first = first.unwrap_or_else(|| b.load(Width::Word, block, Offset::Words(0)));
            let packed = packed_buffer::is_arena_buffer(b, first);
            b.binary(Binary::Or, packed, refs)
        } else {
            refs
        }
    }

    /// The size of the block in use whose word 0 is `word`.
    pub(super) fn size(self, b: &mut Builder<'_>, word: ValueId) -> ValueId {
        if let Self::Packed { .. } = self {
            let packed = packed_buffer::is_arena_buffer(b, word);
            return b.if_(
                packed,
                &[W],
                |b| {
                    let size = packed_buffer::size_from(b, word);
                    b.yield_(&[size]);
                },
                |b| {
                    let size = self.cells().size(b, word);
                    b.yield_(&[size]);
                },
            )[0];
        }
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
            Self::Packed { .. } if packed_buffer::is_packed(word) => {
                packed_buffer::arena_size(word)
            }
            Self::Packed { cells: Some(size) } if word & 1 == 1 => word & size,
            Self::Shared { size } if word & 1 == 1 => word & size,
            _ => word,
        }
    }

    /// Leave the block at `block`, which is being freed, its size alone.
    fn free(self, b: &mut Builder<'_>, block: ValueId) {
        let Self::Shared { size } = self.cells() else {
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
    CountRoutines {
        retain,
        release,
        fail,
    }: CountRoutines,
    max: u64,
    classes: Option<SizeClasses>,
    sizes: SizeWord,
    mapped: Option<Mapped>,
) {
    p.define(retain, |b, args| retain_block(b, args[0], sizes, fail, max));
    p.define(release, |b, args| {
        let [a, refs] = release_block(b, args[0], sizes, fail);
        let immortal = number(b, max);
        let static_ = eq(b, refs, immortal);
        b.unless(static_, |b| {
            let one = number(b, 1);
            let next = sub(b, refs, one);
            if classes.is_some() || sizes != SizeWord::Whole || mapped.is_some() {
                let nil = number(b, 0);
                let last = eq(b, next, nil);
                b.when(last, |b| {
                    match (classes, mapped) {
                        (Some(classes), _) => classes.put(b, a, mapped),
                        (None, Some(mapped)) => mapped.give_block(b, a, sizes),
                        (None, None) => {}
                    }
                    sizes.free(b, a);
                });
            }
            b.store(Width::Word, a, Offset::Words(1), next);
        });
        b.ret(&[]);
    });
}

fn retain_block(b: &mut Builder<'_>, a: ValueId, sizes: SizeWord, fail: FunctionId, max: u64) {
    if matches!(sizes, SizeWord::Packed { .. }) {
        let first = b.load(Width::Word, a, Offset::Words(0));
        let packed = packed_buffer::is_buffer(b, first);
        b.exit_if(packed, |b| packed_buffer::retain(b, a, fail));
    }
    let refs = live_count(b, a, fail);
    let immortal = number(b, max);
    let static_ = eq(b, refs, immortal);
    b.unless(static_, |b| {
        let one = number(b, 1);
        let next = add(b, refs, one);
        b.store(Width::Word, a, Offset::Words(1), next);
    });
    b.ret(&[a]);
}

fn release_block(
    b: &mut Builder<'_>,
    a: ValueId,
    sizes: SizeWord,
    fail: FunctionId,
) -> [ValueId; 2] {
    if !matches!(sizes, SizeWord::Packed { .. }) {
        return [a, live_count(b, a, fail)];
    }
    let first = b.load(Width::Word, a, Offset::Words(0));
    let packed = packed_buffer::is_buffer(b, first);
    let both = b.if_(
        packed,
        &[A, W],
        |b| {
            let raw = packed_buffer::release(b, a, fail);
            let one = number(b, 1);
            b.yield_(&[raw, one]);
        },
        |b| {
            let refs = live_count(b, a, fail);
            b.yield_(&[a, refs]);
        },
    );
    [both[0], both[1]]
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

/// Words at the start of every arena: the next arena, and where its blocks
/// end. A next of zero is the first arena, the one in the globals.
const ARENA_WORDS: usize = 2;

/// The allocator of a heap that grows: a ring of arenas, searched first-fit
/// from where the last allocation ended. The first is in the globals and
/// holds no blocks, so the image holds none of the heap: every other comes
/// from the target's `grow`, the first of them `first_bytes` large, which the
/// first allocation asks for. Where no arena has room, a new one at least as
/// large as the heap so far is asked for, so the heap doubles and a program
/// asks the target a number of times logarithmic in what it holds. Where the
/// target has not that much, it is asked for no more than is wanted.
///
/// Where the search starts is kept in the globals with the number of
/// arenas and the heap's size. Every allocation moves it, so a search that
/// coalesced blocks around it never starts inside one.
#[expect(
    clippy::too_many_lines,
    reason = "the search and the growth share the state they keep"
)]
pub(super) fn growing(
    p: &mut Program,
    first_bytes: usize,
    arena: Arena,
    classes: Option<SizeClasses>,
    mapped: Option<Mapped>,
) -> Allocator {
    let Arena {
        word, max, fail, ..
    } = arena;
    let sizes = arena.sizes();
    let padding = (word - p.globals().len() % word) % word;
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
    let start = ARENA_WORDS * word;
    // The first arena: its header, and no blocks, since its blocks end
    // where they begin.
    let mut bytes = vec![0; start];
    header(&mut bytes, 1, size64(start), word);
    let heap = p.global(&bytes);
    // Where the search starts, as an arena (zero for the first) and an
    // offset in it; how many arenas there are; how large the heap is
    // counted as, which is what the first arena asked for is; and how many
    // arenas a search has begun, kept here rather than iterating with it
    // so that a search carries two values, as the narrowest target does.
    let mut state = vec![0; 5 * word];
    header(&mut state, 1, size64(start), word);
    header(&mut state, 2, 1, word);
    header(&mut state, 3, size64(first_bytes), word);
    let kept_at = p.global(&state);
    let rover = Rover {
        heap,
        kept_at,
        word,
        freed: classes.and_then(|classes| classes.freed),
        mapped,
        sizes,
    };
    p.kept_heap = Some(KeptHeap::new(Place::Arenas { first: heap }, arena, classes));
    let grow = p.external("grow", &[W], crate::ir::Returns::Values(&[A]));
    let coalesce = coalescing_for(p, sizes);
    let claim = claiming(p, word);
    let allocate = declare(p, "nat.allocate", &[W], &[A]);
    // Apart from the search, taking a listed block or the heap's free end
    // needs no frame.
    // The search takes the capacity first, where the request leaves it, so
    // a miss reaches it with nothing to move.
    let search = classes.map(|_| declare(p, "nat.search", &[W, W], &[A]));
    let found = |b: &mut Builder<'_>, requested: ValueId, cap: ValueId| {
        rover.forget_freed(b);
        let nil = number(b, 0);
        let first = b.address_of(heap);
        let kept = b.address_of(kept_at);
        // An arena named by a word, where zero is the first.
        let arena_at = |b: &mut Builder<'_>, named: ValueId| rover.arena(b, named);
        let rover = b.load(Width::Word, kept, Offset::Words(0));
        let arena = arena_at(b, rover);
        let offset = b.load(Width::Word, kept, Offset::Words(1));
        let arenas = b.load(Width::Word, kept, Offset::Words(2));
        b.store(Width::Word, kept, Offset::Words(4), nil);
        let found = b.loop_(&[arena, offset], &[A, W], |b, state| {
            let (arena, offset) = (state[0], state[1]);
            let end = b.load(Width::Word, arena, Offset::Words(1));
            let at_end = eq(b, offset, end);
            b.exit_if(at_end, |b| {
                // On to the next arena, having begun as many as there
                // are after the one the search began part way through.
                let kept = b.address_of(kept_at);
                let starts = b.load(Width::Word, kept, Offset::Words(4));
                let one = number(b, 1);
                let more = add(b, starts, one);
                b.store(Width::Word, kept, Offset::Words(4), more);
                let done = lt(b, arenas, more);
                b.exit_if(done, |b| {
                    let nil = number(b, 0);
                    let first = b.address_of(heap);
                    b.break_(&[first, nil]);
                });
                let next = b.load(Width::Word, arena, Offset::Words(0));
                let next = arena_at(b, next);
                let start = number(b, size64(start));
                b.continue_(&[next, start]);
            });
            let at = address(b, arena, offset);
            let size = b.load(Width::Word, at, Offset::Words(0));
            let free = sizes.is_free(b, at, Some(size));
            b.if_(
                free,
                &[],
                |b| {
                    let merged = b.call_one(coalesce, &[arena, offset, end]);
                    b.store(Width::Word, at, Offset::Words(0), merged);
                    let small = lt(b, merged, requested);
                    b.if_(
                        small,
                        &[],
                        |b| {
                            let next = add(b, offset, merged);
                            b.continue_(&[arena, next]);
                        },
                        |b| {
                            b.call(claim, &[at, requested, cap]);
                            let taken = b.load(Width::Word, at, Offset::Words(0));
                            let after = add(b, offset, taken);
                            let named = b.convert(W, arena);
                            let kept = b.address_of(kept_at);
                            b.store(Width::Word, kept, Offset::Words(0), named);
                            b.store(Width::Word, kept, Offset::Words(1), after);
                            let one = number(b, 1);
                            b.break_(&[at, one]);
                        },
                    );
                },
                |b| {
                    let size = sizes.size(b, size);
                    let next = add(b, offset, size);
                    b.continue_(&[arena, next]);
                },
            );
        });
        let (block, met) = (found[0], found[1]);
        let one = number(b, 1);
        let met = eq(b, met, one);
        b.exit_if(met, |b| b.ret(&[block]));
        // Nothing had room. Blocks kept on the size lists go back to the
        // search first, which looks again, joining them with what lies
        // around them; the lists are then empty, so it looks again once.
        if let Some(classes) = classes {
            let given = b.call_one(classes.flush, &[]);
            b.exit_if(given, |b| {
                // The search went round every arena, joining free blocks
                // as it went, and may have joined the one it began at into
                // the block before it: where it began is then inside a
                // block, at a header no longer true. It looks again from
                // the first block of the first arena.
                let kept = b.address_of(kept_at);
                let nil = number(b, 0);
                let start = number(b, size64(start));
                b.store(Width::Word, kept, Offset::Words(0), nil);
                b.store(Width::Word, kept, Offset::Words(1), start);
                let again = match search {
                    Some(search) => b.call_one(search, &[cap, requested]),
                    None => b.call_one(allocate, &[cap]),
                };
                b.ret(&[again]);
            });
        }
        // Nothing had room: a new arena, at least as large as the heap.
        let total = b.load(Width::Word, kept, Offset::Words(3));
        let header_bytes = number(b, size64(start));
        let least = add(b, requested, header_bytes);
        let smaller = lt(b, least, total);
        let chunk = b.if_(
            smaller,
            &[W],
            |b| b.yield_(&[total]),
            |b| b.yield_(&[least]),
        )[0];
        // A target that has no more answers an address the chunk would run
        // past the end of the address space from. Rejected as much as the
        // heap so far, it is asked for as much as is wanted.
        let growth_failed = |b: &mut Builder<'_>, page: ValueId, chunk: ValueId| {
            let top = number(b, max);
            let room = sub(b, top, chunk);
            let from = b.convert(W, page);
            lt(b, room, from)
        };
        let page = b.call_one(grow, &[chunk]);
        let initial_growth_failed = growth_failed(b, page, chunk);
        let got = b.if_(
            initial_growth_failed,
            &[A, W],
            |b| {
                let page = b.call_one(grow, &[least]);
                b.yield_(&[page, least]);
            },
            |b| b.yield_(&[page, chunk]),
        );
        let (page, chunk) = (got[0], got[1]);
        let growth_failed = growth_failed(b, page, chunk);
        b.fail_if(growth_failed, fail);
        let from = b.convert(W, page);
        let after_first = b.load(Width::Word, first, Offset::Words(0));
        let grown = add(b, total, chunk);
        b.store(Width::Word, kept, Offset::Words(3), grown);
        // Where the target hands out memory in one run, what it grants
        // begins where the latest arena ends, and that arena is made longer
        // rather than a new one begun: blocks either side of where they
        // met are then one run, which a later search joins.
        let latest = b.convert(A, after_first);
        let any = lt(b, nil, after_first);
        let extends = b.if_(
            any,
            &[W],
            |b| {
                let end = b.load(Width::Word, latest, Offset::Words(1));
                let ends_at = add(b, after_first, end);
                let joins = eq(b, ends_at, from);
                b.yield_(&[joins]);
            },
            |b| b.yield_(&[nil]),
        )[0];
        b.exit_if(extends, |b| {
            let end = b.load(Width::Word, latest, Offset::Words(1));
            let longer = add(b, end, chunk);
            b.store(Width::Word, latest, Offset::Words(1), longer);
            let nil = number(b, 0);
            b.store(Width::Word, page, Offset::Words(0), chunk);
            b.store(Width::Word, page, Offset::Words(1), nil);
            b.call(claim, &[page, requested, cap]);
            let taken = b.load(Width::Word, page, Offset::Words(0));
            let after = add(b, end, taken);
            let kept = b.address_of(kept_at);
            b.store(Width::Word, kept, Offset::Words(0), after_first);
            b.store(Width::Word, kept, Offset::Words(1), after);
            b.ret(&[page]);
        });
        b.store(Width::Word, page, Offset::Words(0), after_first);
        b.store(Width::Word, first, Offset::Words(0), from);
        b.store(Width::Word, page, Offset::Words(1), chunk);
        let at = address(b, page, header_bytes);
        let blocks = sub(b, chunk, header_bytes);
        let nil = number(b, 0);
        b.store(Width::Word, at, Offset::Words(0), blocks);
        b.store(Width::Word, at, Offset::Words(1), nil);
        let one = number(b, 1);
        let arenas = add(b, arenas, one);
        b.store(Width::Word, kept, Offset::Words(2), arenas);
        b.call(claim, &[at, requested, cap]);
        let taken = b.load(Width::Word, at, Offset::Words(0));
        let after = add(b, header_bytes, taken);
        b.store(Width::Word, kept, Offset::Words(0), from);
        b.store(Width::Word, kept, Offset::Words(1), after);
        b.ret(&[at]);
    };
    Allocator {
        allocate,
        search,
        rover: Some(rover),
        mapped,
    }
    .define(p, arena, classes, found)
}

/// The allocator's entries. Where blocks are kept on size lists and cells
/// share word 0, the search is a routine of its own, entered where a list
/// has no block, as the allocator of cells does too. So it is on a heap
/// that grows, whose free end is taken before the search is entered.
#[derive(Clone, Copy)]
pub(super) struct Allocator {
    pub(super) allocate: FunctionId,
    pub(super) search: Option<FunctionId>,
    pub(super) rover: Option<Rover>,
    /// Where a large block is a mapping of its own.
    pub(super) mapped: Option<Mapped>,
}

impl Allocator {
    /// Declare the search as a routine of its own where the allocator of
    /// cells enters it.
    pub(super) fn search(
        p: &mut Program,
        classes: Option<SizeClasses>,
        cells: Option<SizeWord>,
    ) -> Option<FunctionId> {
        (classes.is_some() && cells.is_some()).then(|| declare(p, "nat.search", &[W, W], &[A]))
    }

    /// Define the entries around `found`, which returns a claimed block of
    /// the bytes asked for, for a request of the capacity it is passed
    /// second.
    pub(super) fn define(
        self,
        p: &mut Program,
        arena: Arena,
        classes: Option<SizeClasses>,
        found: impl FnOnce(&mut Builder<'_>, ValueId, ValueId),
    ) -> Self {
        let Self {
            allocate,
            search,
            rover,
            mapped,
        } = self;
        let enter = |b: &mut Builder<'_>, cap: ValueId| {
            let requested = arena.requested(b, cap);
            let larger = |b: &mut Builder<'_>| {
                if let Some(mapped) = mapped {
                    mapped.take(b, requested, cap);
                }
                if let Some(rover) = rover {
                    rover.take_freed(b, requested, cap);
                }
            };
            match classes {
                Some(classes) => classes.take(b, requested, cap, larger),
                None => larger(b),
            }
            requested
        };
        let Some(search) = search else {
            p.define(allocate, |b, args| {
                let requested = enter(b, args[0]);
                found(b, requested, args[0]);
            });
            return self;
        };
        p.define(allocate, |b, args| {
            let requested = enter(b, args[0]);
            if let Some(rover) = rover {
                rover.take(b, requested, Claimed::Block { cap: args[0] });
            }
            let block = b.call_one(search, &[args[0], requested]);
            b.ret(&[block]);
        });
        p.define(search, |b, args| found(b, args[1], args[0]));
        self
    }
}

/// Where the search starts: `kept_at` names an arena, zero for the first,
/// which is `heap`, and an offset in it.
#[derive(Clone, Copy, Debug)]
pub(super) struct Rover {
    heap: DataId,
    kept_at: DataId,
    word: usize,
    freed: Option<Freed>,
    mapped: Option<Mapped>,
    sizes: SizeWord,
}

/// The last block too large for a size list freed since the last search,
/// in a global word, or zero. A block may lie inside another only once the
/// search has joined it to the free block before it, or a block grown where
/// it lies has taken it: each forgets it.
#[derive(Clone, Copy, Debug)]
struct Freed(DataId);

impl Freed {
    fn load(self, b: &mut Builder<'_>) -> ValueId {
        let slot = b.address_of(self.0);
        b.load(Width::Word, slot, Offset::Words(0))
    }

    fn remember(self, b: &mut Builder<'_>, block: ValueId) {
        let slot = b.address_of(self.0);
        let named = b.convert(W, block);
        b.store(Width::Word, slot, Offset::Words(0), named);
    }

    fn forget(self, b: &mut Builder<'_>) {
        let slot = b.address_of(self.0);
        let nil = number(b, 0);
        b.store(Width::Word, slot, Offset::Words(0), nil);
    }
}

/// How far a block lies into the arena where the search starts, and
/// whether that is before where it starts.
struct Behind {
    offset: ValueId,
    behind: ValueId,
}

/// The block where the search starts, and how far into its arena it lies.
struct Start {
    at: ValueId,
    offset: ValueId,
    /// The size of the block before it.
    size: ValueId,
}

/// What a block taken from the heap's free end holds beside its count.
#[derive(Clone, Copy)]
enum Claimed {
    /// Its size, and the capacity asked for where a natural keeps its length.
    Block { cap: ValueId },
    /// The word 0 a cell that shares it asked for.
    Cell { shared: ValueId },
}

impl Rover {
    /// Return a block of `requested` bytes split from the front of the free
    /// block where the search starts, where that leaves at least the
    /// smallest block behind: the block the search would choose. A heap
    /// that grows takes most of its blocks this way, with nothing to search
    /// or join.
    fn take(self, b: &mut Builder<'_>, requested: ValueId, claimed: Claimed) {
        let kept = b.address_of(self.kept_at);
        let named = b.load(Width::Word, kept, Offset::Words(0));
        // The first arena holds no blocks: there the search grows the heap.
        let nil = number(b, 0);
        let later = lt(b, nil, named);
        b.when(later, |b| {
            let arena = b.convert(A, named);
            let offset = b.load(Width::Word, kept, Offset::Words(1));
            let end = b.load(Width::Word, arena, Offset::Words(1));
            let inside = lt(b, offset, end);
            b.when(inside, |b| {
                let at = address(b, arena, offset);
                let free = self.sizes.is_free(b, at, None);
                b.when(free, |b| self.split(b, at, requested, claimed));
            });
        });
    }

    /// Return the front of the free block at `at`, `requested` bytes, where
    /// that leaves at least the smallest block behind.
    fn split(self, b: &mut Builder<'_>, at: ValueId, requested: ValueId, claimed: Claimed) {
        // A free block's word 0 is its size alone.
        let size = b.load(Width::Word, at, Offset::Words(0));
        // One short of the bytes asked for and the smallest block.
        let short = number(b, SMALLEST_BLOCK * size64(self.word) - 1);
        let short = add(b, requested, short);
        let fits = lt(b, short, size);
        b.exit_if(fits, |b| {
            let rest = sub(b, size, requested);
            let tail = address(b, at, requested);
            let nil = number(b, 0);
            // Only a listed block's third word is read: the rest, free,
            // needs its size and a count of zero.
            b.store(Width::Word, tail, Offset::Words(0), rest);
            b.store(Width::Word, tail, Offset::Words(1), nil);
            let one = number(b, 1);
            b.store(Width::Word, at, Offset::Words(1), one);
            match claimed {
                Claimed::Block { cap } => {
                    b.store(Width::Word, at, Offset::Words(0), requested);
                    set_length(b, at, cap);
                }
                Claimed::Cell { shared } => {
                    b.store(Width::Word, at, Offset::Words(0), shared);
                }
            }
            let kept = b.address_of(self.kept_at);
            let offset = b.load(Width::Word, kept, Offset::Words(1));
            let after = add(b, offset, requested);
            b.store(Width::Word, kept, Offset::Words(1), after);
            b.ret(&[at]);
        });
    }

    /// `nat.extend(block, cap)`: make the block at `block`, whose word 0 is
    /// its size, hold `cap` bytes, more than it does, and return where it
    /// lies now, or zero where it could not.
    /// A block in the heap can where nothing else holds it, it ends where
    /// the search starts, and the free block there has the room. It takes
    /// the front it needs where that leaves at least the smallest block,
    /// which begins with its size alone, and the whole free block
    /// otherwise; the search starts after the block. A mapped block moves
    /// where its mapping cannot grow. Word 2 is the caller's to write.
    pub(super) fn extending(self, p: &mut Program) -> FunctionId {
        let f = declare(p, "nat.extend", &[A, W], &[W]);
        p.define(f, |b, args| {
            let (block, cap) = (args[0], args[1]);
            let nil = number(b, 0);
            let requested = block_size(b, cap, self.word);
            let (size, marker) = self.extending_block(b, block, requested);
            if let Some(mapped) = self.mapped {
                mapped.extend(b, block, size, requested, marker);
            }
            let after = self.free_after(b, block, size, requested);
            let more = sub(b, requested, after.size);
            let room = b.load(Width::Word, after.at, Offset::Words(0));
            let short = lt(b, room, more);
            b.exit_if(short, |b| b.ret(&[nil]));
            let rest = sub(b, room, more);
            let smallest = number(b, SMALLEST_BLOCK * size64(self.word));
            let whole = lt(b, rest, smallest);
            // Only a listed block's third word is read: the rest, free,
            // needs its size and a count of zero.
            let taken = b.if_(
                whole,
                &[W],
                |b| b.yield_(&[room]),
                |b| {
                    let tail = address(b, after.at, more);
                    b.store(Width::Word, tail, Offset::Words(0), rest);
                    let nil = number(b, 0);
                    b.store(Width::Word, tail, Offset::Words(1), nil);
                    b.yield_(&[more]);
                },
            )[0];
            let size = add(b, after.size, taken);
            packed_buffer::write_size(b, block, size, marker);
            let resumed = add(b, after.offset, taken);
            let kept = b.address_of(self.kept_at);
            b.store(Width::Word, kept, Offset::Words(1), resumed);
            self.forget_freed(b);
            let named = b.convert(W, block);
            b.ret(&[named]);
        });
        f
    }

    fn extending_block(
        self,
        b: &mut Builder<'_>,
        block: ValueId,
        requested: ValueId,
    ) -> (ValueId, Option<ValueId>) {
        if matches!(self.sizes, SizeWord::Packed { .. }) {
            let (size, marker) = packed_buffer::extending(b, block, requested);
            (size, Some(marker))
        } else {
            (size_held_alone(b, block), None)
        }
    }

    /// The free block `block`, of `size` bytes, ends at, where it is smaller
    /// than `requested` and the search starts there, and otherwise a return
    /// of zero.
    fn free_after(
        self,
        b: &mut Builder<'_>,
        block: ValueId,
        size: ValueId,
        requested: ValueId,
    ) -> Start {
        let nil = number(b, 0);
        // A request so large it wraps is smaller than the block.
        let short = lt(b, size, requested);
        b.exit_unless(short, |b| b.ret(&[nil]));
        let kept = b.address_of(self.kept_at);
        // The first arena, named zero, holds no blocks, and no block ends
        // within its header's bytes past address zero, so the search
        // starting there is never where a block ends.
        let named = b.load(Width::Word, kept, Offset::Words(0));
        let arena = b.convert(A, named);
        let offset = b.load(Width::Word, kept, Offset::Words(1));
        let past = address(b, block, size);
        let at = address(b, arena, offset);
        let (past, starts) = (b.convert(W, past), b.convert(W, at));
        let last = eq(b, past, starts);
        b.exit_unless(last, |b| b.ret(&[nil]));
        let end = b.load(Width::Word, arena, Offset::Words(1));
        let at_end = eq(b, offset, end);
        b.exit_if(at_end, |b| b.ret(&[nil]));
        let busy = self.sizes.busy(b, at, None);
        b.exit_if(busy, |b| b.ret(&[nil]));
        Start { at, offset, size }
    }

    /// Start the search at `block`, a block just freed, where it lies
    /// before where the search starts, in the same arena.
    pub(super) fn resume_at(self, b: &mut Builder<'_>, block: ValueId) {
        let named = b.convert(W, block);
        let Behind { offset, behind } = self.behind(b, named);
        b.when(behind, |b| {
            let kept = b.address_of(self.kept_at);
            b.store(Width::Word, kept, Offset::Words(1), offset);
        });
    }

    fn forget_freed(self, b: &mut Builder<'_>) {
        if let Some(freed) = self.freed {
            freed.forget(b);
        }
    }

    /// Take the large block freed where it is free, has `requested` bytes
    /// and lies before where the search starts, in the same arena, and
    /// forget it. Next-fit would reach that hole only after all the memory
    /// ahead, untouched too. A block with room to split starts the search,
    /// whose free block the fast path splits, so later requests continue in
    /// the hole; one it fits whole is returned, claimed for `cap` bytes, the
    /// search stays where it was, and the block after it is remembered.
    fn take_freed(self, b: &mut Builder<'_>, requested: ValueId, cap: ValueId) {
        let Some(freed) = self.freed else {
            return;
        };
        let named = freed.load(b);
        b.when(named, |b| {
            freed.forget(b);
            // Before where the search starts, the block's header is read
            // safely.
            let Behind { offset, behind } = self.behind(b, named);
            b.when(behind, |b| {
                let block = b.convert(A, named);
                let busy = self.sizes.busy(b, block, None);
                b.unless(busy, |b| {
                    let size = b.load(Width::Word, block, Offset::Words(0));
                    let short = number(b, SMALLEST_BLOCK * size64(self.word) - 1);
                    let short = add(b, requested, short);
                    let splits = lt(b, short, size);
                    b.if_(
                        splits,
                        &[],
                        |b| {
                            let kept = b.address_of(self.kept_at);
                            b.store(Width::Word, kept, Offset::Words(1), offset);
                            b.yield_(&[]);
                        },
                        |b| {
                            let small = lt(b, size, requested);
                            b.exit_unless(small, |b| {
                                let one = number(b, 1);
                                b.store(Width::Word, block, Offset::Words(1), one);
                                set_length(b, block, cap);
                                let after = address(b, block, size);
                                freed.remember(b, after);
                                b.ret(&[block]);
                            });
                            b.yield_(&[]);
                        },
                    );
                });
            });
        });
    }

    /// How far `named`, an address, lies into the arena where the search
    /// starts, and whether that is before where it starts. The first arena,
    /// named zero, holds no blocks, and no block lies within its header's
    /// bytes past address zero.
    fn behind(self, b: &mut Builder<'_>, named: ValueId) -> Behind {
        let kept = b.address_of(self.kept_at);
        let arena = b.load(Width::Word, kept, Offset::Words(0));
        let from = b.load(Width::Word, kept, Offset::Words(1));
        let offset = sub(b, named, arena);
        let behind = lt(b, offset, from);
        Behind { offset, behind }
    }

    /// The arena `named` names, where zero is the first.
    fn arena(self, b: &mut Builder<'_>, named: ValueId) -> ValueId {
        let nil = number(b, 0);
        let is_first = eq(b, named, nil);
        b.if_(
            is_first,
            &[A],
            |b| {
                let first = b.address_of(self.heap);
                b.yield_(&[first]);
            },
            |b| {
                let at = b.convert(A, named);
                b.yield_(&[at]);
            },
        )[0]
    }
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

impl Arena {
    /// What word 0 of a block in use holds.
    pub(super) fn sizes(self) -> SizeWord {
        if self.packed {
            SizeWord::with_buffers(self.cells)
        } else {
            self.cells.unwrap_or_default()
        }
    }

    /// The bytes of the block a request for `cap` bytes asks for. A
    /// request for none returns the one empty object, and one too large
    /// to meet fails.
    fn requested(self, b: &mut Builder<'_>, cap: ValueId) -> ValueId {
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
        block_size(b, cap, self.word)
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
/// smallest block.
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
        if let Some(rover) = allocator.rover {
            rover.take(b, requested, Claimed::Cell { shared });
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
#[derive(Clone, Copy)]
pub(super) struct SizeClasses {
    heads: DataId,
    word: usize,
    /// The count a block on a list holds.
    listed: u64,
    sizes: SizeWord,
    /// Gives every listed block back to the search, and answers whether
    /// there were any.
    flush: FunctionId,
    /// Where the heap grows, the last block freed too large for a list.
    freed: Option<Freed>,
}

impl SizeClasses {
    pub(super) fn append(
        p: &mut Program,
        word: usize,
        max: u64,
        sizes: SizeWord,
        heap: Heap,
        sweep: Option<FunctionId>,
    ) -> Self {
        let padding = (word - p.globals().len() % word) % word;
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        let classes = usize::try_from(SIZE_CLASSES).expect("a few classes");
        let heads = p.global(&vec![0; classes * word]);
        let freed = heap.is_requested().then(|| Freed(p.global(&vec![0; word])));
        let flush = Self::flushing(p, heads, word, sweep);
        Self {
            heads,
            word,
            listed: max - 1,
            sizes,
            flush,
            freed,
        }
    }

    pub(super) fn flush(self, b: &mut Builder<'_>) -> ValueId {
        b.call_one(self.flush, &[])
    }

    /// The routine giving every listed block back to the search, and
    /// every run of cells `sweep` finds empty.
    fn flushing(
        p: &mut Program,
        heads: DataId,
        word: usize,
        sweep: Option<FunctionId>,
    ) -> FunctionId {
        let flush = declare(p, "nat.flush", &[], &[W]);
        p.define(flush, |b, _| {
            let nil = number(b, 0);
            let given = b.loop_(&[nil, nil], &[W], |b, state| {
                let (class, any) = (state[0], state[1]);
                let all = number(b, SIZE_CLASSES);
                let done = eq(b, class, all);
                b.exit_if(done, |b| b.break_(&[any]));
                let slot = Self::slot(b, heads, class, word);
                let first = b.load(Width::Word, slot, Offset::Words(0));
                let nil = number(b, 0);
                b.store(Width::Word, slot, Offset::Words(0), nil);
                let any = b.loop_(&[first, any], &[W], |b, state| {
                    let (listed, any) = (state[0], state[1]);
                    let nil = number(b, 0);
                    let end = eq(b, listed, nil);
                    b.exit_if(end, |b| b.break_(&[any]));
                    let block = b.convert(A, listed);
                    let next = b.load(Width::Word, block, Offset::Words(2));
                    b.store(Width::Word, block, Offset::Words(1), nil);
                    let one = number(b, 1);
                    b.continue_(&[next, one]);
                })[0];
                let one = number(b, 1);
                let class = add(b, class, one);
                b.continue_(&[class, any]);
            })[0];
            let given = sweep.map_or(given, |sweep| {
                let swept = b.call_one(sweep, &[]);
                b.binary(Binary::Or, given, swept)
            });
            b.ret(&[given]);
        });
        flush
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

    /// Put the block at `block`, whose last claim is going, on its size's
    /// list, and return, where it has one. Where the heap grows, a block
    /// larger is remembered for the search to start at.
    pub(super) fn put(self, b: &mut Builder<'_>, block: ValueId, mapped: Option<Mapped>) {
        let size = b.load(Width::Word, block, Offset::Words(0));
        let size = self.sizes.cells().size(b, size);
        let class = self.class(b, size);
        b.exit_if(class.kept, |b| {
            if self.sizes != SizeWord::Whole {
                b.store(Width::Word, block, Offset::Words(0), size);
            }
            let slot = self.listed(b, &class);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            b.store(Width::Word, block, Offset::Words(2), first);
            let named = b.convert(W, block);
            b.store(Width::Word, slot, Offset::Words(0), named);
            let listed = number(b, self.listed);
            b.store(Width::Word, block, Offset::Words(1), listed);
            b.ret(&[]);
        });
        if let Some(mapped) = mapped {
            mapped.give(b, block, size);
        }
        // A buffer slot outside the heap counts its size as zero, which is
        // below the lists too.
        if let Some(freed) = self.freed {
            let smallest = number(b, SMALLEST_BLOCK * size64(self.word));
            let slot = lt(b, size, smallest);
            b.unless(slot, |b| freed.remember(b, block));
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
    /// large, so there is nothing to split. A size too large for a list
    /// passes to `larger`.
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
            |b| {
                larger(b);
                b.yield_(&[]);
            },
        );
    }
}

pub(super) fn coalescing(p: &mut Program) -> FunctionId {
    coalescing_for(p, SizeWord::Whole)
}

fn coalescing_for(p: &mut Program, sizes: SizeWord) -> FunctionId {
    let f = declare(p, "nat.coalesce", &[A, W, W], &[W]);
    p.define(f, |b, args| {
        let base = args[0];
        let offset = args[1];
        let pool = args[2];
        let at = address(b, base, offset);
        let size = b.load(Width::Word, at, Offset::Words(0));
        let merged = b.loop_(&[size], &[W], |b, state| {
            let size = state[0];
            let next = add(b, offset, size);
            let end = eq(b, next, pool);
            b.exit_if(end, |b| b.break_(&[size]));
            let after = address(b, base, next);
            let free = sizes.is_free(b, after, None);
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
    place: Place,
    sizes: SizeWord,
    word: usize,
    /// The count of an object no release frees.
    immortal: u64,
    /// The count of a free block on a size list, where there are lists.
    listed: Option<u64>,
    /// Where the program keeps cells in runs, the slots of their sizes.
    runs: Option<KeptRuns>,
    buffers: Option<KeptRuns>,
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

/// What runs of cells take from the heap: its allocator, the routine
/// giving empty runs back that the heap calls before it grows, the count
/// that marks a run, and the most bytes a run grows to.
#[derive(Clone, Copy, Debug)]
pub(in crate::ir) struct RunsHeap {
    pub allocate: FunctionId,
    pub sweep: FunctionId,
    pub run: u64,
    pub most_run: u64,
    pub start: Option<FunctionId>,
}

impl RunsHeap {
    /// The count that marks a block holding a run of cells: below a listed
    /// block's, which is below an immortal's.
    pub(in crate::ir) const fn run_count(max: u64) -> u64 {
        max - 2
    }

    pub(in crate::ir) const fn buffer_count(max: u64) -> u64 {
        max - 3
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

    pub(in crate::ir) const fn with_buffer_runs(self, runs: KeptRuns) -> Self {
        Self {
            buffers: Some(runs),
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
            buffers: None,
        }
    }

    /// Whether a block whose count is `count` holds a claim a release may
    /// give up.
    #[cfg(any(test, feature = "test-support"))]
    fn is_claimed(self, count: u64) -> bool {
        count != 0 && count != self.immortal && Some(count) != self.listed
    }
}

#[cfg_attr(
    not(any(test, feature = "test-support")),
    expect(dead_code, reason = "only a test reads where the blocks are")
)]
#[derive(Clone, Copy, Debug)]
pub(super) enum Place {
    /// One run in the globals, and the global whose second word is how
    /// many bytes of it are in use.
    Run { blocks: DataId, state: DataId },
    /// A ring of arenas whose first, in the globals, holds no blocks.
    Arenas { first: DataId },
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
    for runs in [&mut kept.runs, &mut kept.buffers].into_iter().flatten() {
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
        Place::Arenas { first } => memory.arenas(u64::from(program.datum(first).start))?,
        Place::Target => return None,
    };
    let mapped = evaluation
        .mappings
        .values()
        .filter(|mapping| {
            let count = mapping.get(kept.word..2 * kept.word).map(|bytes| {
                let mut value = [0; 8];
                value[..kept.word].copy_from_slice(bytes);
                u64::from_le_bytes(value)
            });
            count.is_some_and(|count| kept.is_claimed(count))
        })
        .count();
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

    /// Where each arena's blocks begin and end, following the ring from
    /// the first arena, at `first`, back to it.
    fn arenas(&self, first: u64) -> Option<Vec<(u64, u64)>> {
        let word = size64(self.word);
        let mut runs = Vec::new();
        let mut next = self.word(first)?;
        while next != 0 {
            let at = next.checked_sub(self.base)?;
            let end = self.word(at + word)?;
            runs.push((at + size64(ARENA_WORDS) * word, at + end));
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
            let first = self.word(at)?;
            let count = if matches!(kept.sizes, SizeWord::Packed { .. })
                && packed_buffer::is_packed(first)
            {
                first >> 32
            } else {
                self.word(at + word)?
            };
            let size = if count == 0 {
                first
            } else {
                kept.sizes.size_of(first)
            };
            if size == 0 || at + size > end {
                return None;
            }
            claimed += self.claimed_block(at, size, count, kept)?;
            at += size;
        }
        Some(claimed)
    }

    fn claimed_block(&self, at: u64, size: u64, count: u64, kept: KeptHeap) -> Option<usize> {
        if count == RunsHeap::run_count(kept.immortal)
            && let Some(runs) = kept.runs
        {
            return self.claimed_cells(at, size, runs, false);
        }
        if count == RunsHeap::buffer_count(kept.immortal)
            && let Some(runs) = kept.buffers
        {
            return self.claimed_cells(at, size, runs, true);
        }
        Some(usize::from(kept.is_claimed(count)))
    }

    /// How many cells of the run at `at`, `size` bytes, hold a claim: the
    /// newest run of its size is filled only to where its slot says.
    fn claimed_cells(&self, at: u64, size: u64, runs: KeptRuns, buffers: bool) -> Option<usize> {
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
        let (mut next, mut claimed) = (at + (4 + u64::from(buffers)) * word, 0);
        let immortal = u64::MAX >> if buffers { 32 } else { 64 - 8 * self.word };
        while cell > 0 && next + cell <= end {
            let count = self.word(next)? & immortal;
            claimed += usize::from(count != 0 && count != immortal);
            next += cell;
        }
        Some(claimed)
    }
}
