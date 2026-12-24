use super::large::Mapped;
use super::{
    A, Binary, Builder, DataId, FunctionId, Heap, Offset, Program, ValueId, W, Width, add, address,
    declare, eq, header, lt, number, set_length, size64, sub,
};
use crate::ir::Direction;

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

/// Words at the start of every arena: the next arena, and where its blocks
/// end. A next of zero is the first arena, the one in the globals.
const ARENA_WORDS: usize = 2;

/// The words of a growing heap's state after where its search starts: how
/// many bytes the heap is counted as, and how often the search under way
/// has reached the end of a round.
const TOTAL: u8 = 2;
const ROUNDS: u8 = 3;

/// A heap counted as no more bytes than this is searched whole before it
/// grows: its blocks are few enough to pass every time, and a small
/// program holds no more than it needs. Past it, a search goes round the
/// heap only for [`WORTH_A_ROUND`] of what the heap is counted as beyond
/// it, in bytes freed since a search last went round: with less to find,
/// passing every block in use costs more than the memory is worth, and
/// the heap grows instead.
const SEARCHED_WHOLE: u64 = 1 << 20;
/// The part of a heap that must have been freed for a search to go round
/// it, as a shift: a sixteenth. An eighth and a sixteenth saved the same
/// walks where they were measured, and a sixteenth leaves half as much
/// unseen.
const WORTH_A_ROUND: u16 = 4;

/// The allocator of a heap that grows: a ring of arenas, searched first-fit
/// from where the last allocation ended. The first is in the globals and
/// holds no blocks, so the image holds none of the heap: every other comes
/// from the target's `grow`, the first of them `first_bytes` large, which the
/// first allocation asks for. Where no arena has room, a new one at least as
/// large as the heap so far is asked for, so the heap doubles and a program
/// asks the target a number of times logarithmic in what it holds. Where the
/// target has not that much, it is asked for no more than is wanted.
///
/// Where the search starts is kept in the globals with the heap's size.
/// Every allocation moves it, so a search that coalesced blocks around it
/// never starts inside one.
///
/// A search goes on from arena to arena, older each time and then round to
/// the newest, whose end is where a round of the ring ends. There the heap
/// grows, unless going round again pays for passing every block in use:
/// see [`Rover::goes_round_again`].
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
    // offset in it; how large the heap is counted as, which is what the
    // first arena asked for is; and how often a search has reached the end
    // of a round, kept here rather than iterating with it so that a search
    // carries two values, as the narrowest target does.
    let mut state = vec![0; 4 * word];
    header(&mut state, 1, size64(start), word);
    header(&mut state, usize::from(TOTAL), size64(first_bytes), word);
    let kept_at = p.global(&state);
    let rover = Rover {
        heap,
        kept_at,
        word,
        freed: classes.and_then(|classes| classes.freed),
        mapped,
    };
    p.kept_heap = Some(KeptHeap {
        kept_pages: mapped.map(|mapped| mapped.kept().slots()),
        ..KeptHeap::new(Place::Arenas { first: heap }, arena, classes)
    });
    let grow = p.external("grow", &[W], crate::ir::Returns::Values(&[A]));
    let coalesce = coalescing(p);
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
        let named = b.load(Width::Word, kept, Offset::Words(0));
        let arena = arena_at(b, named);
        let offset = rover.furthest(b);
        if let Some(freed) = rover.freed {
            freed.set_furthest(b, nil);
        }
        b.store(Width::Word, kept, Offset::Words(i32::from(ROUNDS)), nil);
        let found = b.loop_(&[arena, offset], &[A, W], |b, state| {
            let (arena, offset) = (state[0], state[1]);
            let end = b.load(Width::Word, arena, Offset::Words(1));
            let at_end = eq(b, offset, end);
            b.exit_if(at_end, |b| {
                // The first arena comes before the newest, and is the
                // newest where there is no other.
                let first = b.address_of(heap);
                let newest = b.load(Width::Word, first, Offset::Words(0));
                let newest = arena_at(b, newest);
                let (here, newest) = (b.convert(W, arena), b.convert(W, newest));
                let round_ends = eq(b, here, newest);
                b.when(round_ends, |b| {
                    let again = rover.goes_round_again(b, classes);
                    b.exit_unless(again, |b| {
                        let nil = number(b, 0);
                        let first = b.address_of(heap);
                        b.break_(&[first, nil]);
                    });
                });
                let next = b.load(Width::Word, arena, Offset::Words(0));
                let next = arena_at(b, next);
                let start = number(b, size64(start));
                b.continue_(&[next, start]);
            });
            let at = address(b, arena, offset);
            let size = b.load(Width::Word, at, Offset::Words(0));
            let refs = b.load(Width::Word, at, Offset::Words(1));
            let nil = number(b, 0);
            let free = eq(b, refs, nil);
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
        if let Some(mapped) = mapped {
            mapped.kept().unmap_all(b);
        }
        // Nothing had room: a new arena, at least as large as the heap.
        let total = b.load(Width::Word, kept, Offset::Words(i32::from(TOTAL)));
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
        if let Some(mapped) = mapped {
            mapped.fill_fresh(b, page, chunk);
        }
        b.census_arena(page, chunk);
        let from = b.convert(W, page);
        let after_first = b.load(Width::Word, first, Offset::Words(0));
        let grown = add(b, total, chunk);
        b.store(Width::Word, kept, Offset::Words(i32::from(TOTAL)), grown);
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
            // A request for nothing, or one whose size wraps, comes to less
            // than the smallest block, so no size list answers either.
            let requested = block_size(b, cap, arena.word);
            let larger = |b: &mut Builder<'_>| {
                arena.answer_unusual(b, cap);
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
}

/// Three global words. The first is the last block too large for a size
/// list freed since the last search, or zero. A block may lie inside
/// another only once the search has joined it to the free block before it,
/// or a block grown where it lies has taken it: each forgets it. The second
/// is how many bytes have gone back to the heap, off the size lists, since
/// a search last went round it. The third is how far into its arena the
/// search had got when a freed block took its start back, or zero: what lies
/// between was passed already, so a request the freed block has no room for
/// is searched for from there.
#[derive(Clone, Copy, Debug)]
struct Freed(DataId);

impl Freed {
    fn load(self, b: &mut Builder<'_>) -> ValueId {
        let slot = b.address_of(self.0);
        b.load(Width::Word, slot, Offset::Words(0))
    }

    /// How many bytes have gone back to the heap since a search last went
    /// round it.
    fn bytes(self, b: &mut Builder<'_>) -> ValueId {
        let slot = b.address_of(self.0);
        b.load(Width::Word, slot, Offset::Words(1))
    }

    fn set_bytes(self, b: &mut Builder<'_>, bytes: ValueId) {
        let slot = b.address_of(self.0);
        b.store(Width::Word, slot, Offset::Words(1), bytes);
    }

    /// How far into its arena the search has got, past where it starts or
    /// not.
    fn furthest(self, b: &mut Builder<'_>, start: ValueId) -> ValueId {
        let slot = b.address_of(self.0);
        let passed = b.load(Width::Word, slot, Offset::Words(2));
        let ahead = b.binary(Binary::Monus, passed, start);
        add(b, start, ahead)
    }

    fn set_furthest(self, b: &mut Builder<'_>, offset: ValueId) {
        let slot = b.address_of(self.0);
        b.store(Width::Word, slot, Offset::Words(2), offset);
    }

    /// Count `bytes` more as gone back to the heap.
    fn count(self, b: &mut Builder<'_>, bytes: ValueId) {
        let before = self.bytes(b);
        let after = add(b, before, bytes);
        self.set_bytes(b, after);
    }

    /// Count `bytes` fewer, of a block taken again before a search passed
    /// it, where that many are counted.
    fn discount(self, b: &mut Builder<'_>, bytes: ValueId) {
        let before = self.bytes(b);
        let after = b.binary(Binary::Monus, before, bytes);
        self.set_bytes(b, after);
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
/// whether that is before an offset asked about.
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
                let refs = b.load(Width::Word, at, Offset::Words(1));
                let nil = number(b, 0);
                let free = eq(b, refs, nil);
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
            let size = size_held_alone(b, block);
            if let Some(mapped) = self.mapped {
                mapped.extend(b, block, size, requested);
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
            b.store(Width::Word, block, Offset::Words(0), size);
            let resumed = add(b, after.offset, taken);
            let kept = b.address_of(self.kept_at);
            b.store(Width::Word, kept, Offset::Words(1), resumed);
            self.forget_freed(b);
            let named = b.convert(W, block);
            b.ret(&[named]);
        });
        f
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
        let refs = b.load(Width::Word, at, Offset::Words(1));
        b.exit_if(refs, |b| b.ret(&[nil]));
        Start { at, offset, size }
    }

    /// Start the search at `block`, a block just freed, where it lies
    /// before where the search starts, in the same arena, and count its
    /// bytes as gone back to the heap.
    pub(super) fn resume_at(self, b: &mut Builder<'_>, block: ValueId) {
        if let Some(freed) = self.freed {
            let size = b.load(Width::Word, block, Offset::Words(0));
            freed.count(b, size);
        }
        let named = b.convert(W, block);
        let start = self.start(b);
        let Behind { offset, behind } = self.behind(b, named, start);
        b.when(behind, |b| self.go_back(b, offset));
    }

    /// How far into its arena the search starts.
    fn start(self, b: &mut Builder<'_>) -> ValueId {
        let kept = b.address_of(self.kept_at);
        b.load(Width::Word, kept, Offset::Words(1))
    }

    /// How far into its arena the search has got.
    fn furthest(self, b: &mut Builder<'_>) -> ValueId {
        let start = self.start(b);
        self.freed.map_or(start, |freed| freed.furthest(b, start))
    }

    /// Start the search at `offset`, where a block was freed, and keep how
    /// far it had got.
    fn go_back(self, b: &mut Builder<'_>, offset: ValueId) {
        if let Some(freed) = self.freed {
            let furthest = self.furthest(b);
            freed.set_furthest(b, furthest);
        }
        let kept = b.address_of(self.kept_at);
        b.store(Width::Word, kept, Offset::Words(1), offset);
    }

    fn forget_freed(self, b: &mut Builder<'_>) {
        if let Some(freed) = self.freed {
            freed.forget(b);
        }
    }

    /// Whether the search under way, at the end of a round, goes round the
    /// heap again, and not on to grow it.
    ///
    /// It goes round at most twice. First as the heap is, where what was
    /// freed into it since a search last went round pays for the round.
    /// Then once with the size lists given back, where they pay for it with
    /// what was freed and not yet gone round. Where they do not, the lists
    /// keep their blocks, and what was freed is counted on towards the next
    /// round.
    fn goes_round_again(self, b: &mut Builder<'_>, classes: Option<SizeClasses>) -> ValueId {
        let kept = b.address_of(self.kept_at);
        let rounds = b.load(Width::Word, kept, Offset::Words(i32::from(ROUNDS)));
        let nil = number(b, 0);
        let one = number(b, 1);
        let begun = eq(b, rounds, nil);
        let (Some(classes), Some(freed)) = (classes, self.freed) else {
            b.store(Width::Word, kept, Offset::Words(i32::from(ROUNDS)), one);
            return begun;
        };
        let price = self.price_of_a_round(b, classes);
        let unseen = freed.bytes(b);
        let lacking = lt(b, unseen, price);
        let pays = eq(b, lacking, nil);
        let as_it_is = b.binary(Binary::And, begun, pays);
        b.if_(
            as_it_is,
            &[W],
            |b| {
                // The round passes all that was freed.
                freed.set_bytes(b, nil);
                b.store(Width::Word, kept, Offset::Words(i32::from(ROUNDS)), one);
                b.yield_(&[one]);
            },
            |b| {
                let twice = number(b, 2);
                let more = lt(b, rounds, twice);
                b.store(Width::Word, kept, Offset::Words(i32::from(ROUNDS)), twice);
                let again = b.if_(
                    more,
                    &[W],
                    |b| {
                        let paid = classes.pay_for_a_round(b, freed, price);
                        b.yield_(&[paid]);
                    },
                    |b| b.yield_(&[nil]),
                )[0];
                b.yield_(&[again]);
            },
        )[0]
    }

    /// How many bytes must have been freed for a search to go round the
    /// heap: [`WORTH_A_ROUND`] of what it is counted as beyond
    /// [`SEARCHED_WHOLE`], so for a heap no larger, none.
    fn price_of_a_round(self, b: &mut Builder<'_>, classes: SizeClasses) -> ValueId {
        let kept = b.address_of(self.kept_at);
        let total = b.load(Width::Word, kept, Offset::Words(i32::from(TOTAL)));
        let whole = number(b, SEARCHED_WHOLE.min(classes.listed));
        let beyond = b.binary(Binary::Monus, total, whole);
        b.shift(W, Direction::Down, beyond, WORTH_A_ROUND)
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
            let furthest = self.furthest(b);
            let Behind { offset, behind } = self.behind(b, named, furthest);
            b.when(behind, |b| {
                let block = b.convert(A, named);
                let refs = b.load(Width::Word, block, Offset::Words(1));
                b.unless(refs, |b| {
                    let size = b.load(Width::Word, block, Offset::Words(0));
                    let short = number(b, SMALLEST_BLOCK * size64(self.word) - 1);
                    let short = add(b, requested, short);
                    let splits = lt(b, short, size);
                    b.if_(
                        splits,
                        &[],
                        |b| {
                            self.go_back(b, offset);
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
                                freed.discount(b, size);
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
    /// starts, and whether that is before `before`. The first arena, named
    /// zero, holds no blocks, and no block lies within its header's bytes
    /// past address zero.
    fn behind(self, b: &mut Builder<'_>, named: ValueId, before: ValueId) -> Behind {
        let kept = b.address_of(self.kept_at);
        let arena = b.load(Width::Word, kept, Offset::Words(0));
        let offset = sub(b, named, arena);
        let behind = lt(b, offset, before);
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
        self.cells.unwrap_or_default()
    }

    /// Return the one empty object for a request for no bytes, and fail for
    /// one too large to meet.
    fn answer_unusual(self, b: &mut Builder<'_>, cap: ValueId) {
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
    /// `nat.flush(least)`: gives the runs of cells found empty back to the
    /// search, and every listed block where the two come to `least` bytes,
    /// and answers how many bytes went back.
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
        let freed = heap
            .is_requested()
            .then(|| Freed(p.global(&vec![0; 3 * word])));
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

    /// Give the runs of cells found empty back to the search, and every
    /// listed block where the two come to at least `least` bytes. Returns
    /// how many bytes went back.
    pub(super) fn flush(self, b: &mut Builder<'_>, least: ValueId) -> ValueId {
        b.call_one(self.flush, &[least])
    }

    /// Give the lists and the empty runs of cells back to the search where,
    /// with the bytes `freed` counts, they come to `price`, and count none
    /// then; where they do not, count what did go back. Returns whether
    /// they did, and anything went back.
    fn pay_for_a_round(self, b: &mut Builder<'_>, freed: Freed, price: ValueId) -> ValueId {
        let nil = number(b, 0);
        let unseen = freed.bytes(b);
        let short = b.binary(Binary::Monus, price, unseen);
        let given = self.flush(b, short);
        let unseen = add(b, unseen, given);
        let lacking = lt(b, unseen, price);
        let none = eq(b, given, nil);
        let stays = b.binary(Binary::Or, lacking, none);
        let left = b.if_(stays, &[W], |b| b.yield_(&[unseen]), |b| b.yield_(&[nil]))[0];
        freed.set_bytes(b, left);
        eq(b, stays, nil)
    }

    /// The routine giving back every run of cells `sweep` finds empty, and
    /// every listed block where they come to enough.
    fn flushing(
        p: &mut Program,
        heads: DataId,
        word: usize,
        sweep: Option<FunctionId>,
    ) -> FunctionId {
        let flush = declare(p, "nat.flush", &[W], &[W]);
        p.define(flush, |b, args| {
            let least = args[0];
            let nil = number(b, 0);
            let swept = sweep.map_or(nil, |sweep| b.call_one(sweep, &[]));
            let listed = Self::listed_bytes(b, heads, word);
            let given = add(b, swept, listed);
            let short = lt(b, given, least);
            b.exit_if(short, |b| b.ret(&[swept]));
            b.loop_(&[nil], &[], |b, state| {
                let class = state[0];
                let all = number(b, SIZE_CLASSES);
                let done = eq(b, class, all);
                b.exit_if(done, |b| b.break_(&[]));
                let slot = Self::slot(b, heads, class, word);
                let first = b.load(Width::Word, slot, Offset::Words(0));
                let nil = number(b, 0);
                b.store(Width::Word, slot, Offset::Words(0), nil);
                b.loop_(&[first], &[], |b, state| {
                    let listed = state[0];
                    let nil = number(b, 0);
                    let end = eq(b, listed, nil);
                    b.exit_if(end, |b| b.break_(&[]));
                    let block = b.convert(A, listed);
                    let next = b.load(Width::Word, block, Offset::Words(2));
                    b.store(Width::Word, block, Offset::Words(1), nil);
                    b.continue_(&[next]);
                });
                let one = number(b, 1);
                let class = add(b, class, one);
                b.continue_(&[class]);
            });
            b.ret(&[given]);
        });
        flush
    }

    /// How many bytes the lists at `heads` hold: a list's blocks are one
    /// size.
    fn listed_bytes(b: &mut Builder<'_>, heads: DataId, word: usize) -> ValueId {
        let nil = number(b, 0);
        b.loop_(&[nil, nil], &[W], |b, state| {
            let (class, bytes) = (state[0], state[1]);
            let all = number(b, SIZE_CLASSES);
            let done = eq(b, class, all);
            b.exit_if(done, |b| b.break_(&[bytes]));
            let slot = Self::slot(b, heads, class, word);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            let width = number(b, size64(word));
            let past = b.binary(Binary::Mul, class, width);
            let smallest = number(b, SMALLEST_BLOCK * size64(word));
            let size = add(b, smallest, past);
            let bytes = b.loop_(&[first, bytes], &[W], |b, state| {
                let (listed, bytes) = (state[0], state[1]);
                let nil = number(b, 0);
                let end = eq(b, listed, nil);
                b.exit_if(end, |b| b.break_(&[bytes]));
                let block = b.convert(A, listed);
                let next = b.load(Width::Word, block, Offset::Words(2));
                let bytes = add(b, bytes, size);
                b.continue_(&[next, bytes]);
            })[0];
            let one = number(b, 1);
            let class = add(b, class, one);
            b.continue_(&[class, bytes]);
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

    /// Put the block at `block`, whose last claim is going, on its size's
    /// list, and return, where it has one. Where the heap grows, a block
    /// larger is remembered for the search to start at.
    pub(super) fn put(self, b: &mut Builder<'_>, block: ValueId, mapped: Option<Mapped>) {
        let size = b.load(Width::Word, block, Offset::Words(0));
        let size = self.sizes.size(b, size);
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
            b.unless(slot, |b| {
                freed.remember(b, block);
                freed.count(b, size);
            });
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
    place: Place,
    pub(in crate::ir) sizes: SizeWord,
    word: usize,
    /// The count of an object no release frees.
    immortal: u64,
    /// The count of a free block on a size list, where there are lists.
    listed: Option<u64>,
    /// Where the program keeps cells in runs, the slots of their sizes.
    pub(in crate::ir) runs: Option<KeptRuns>,
    /// The slots of the runs of pages kept for the next large blocks.
    kept_pages: Option<DataId>,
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
}

impl RunsHeap {
    /// The count that marks a block holding a run of cells: below a listed
    /// block's, which is below an immortal's.
    pub(in crate::ir) const fn run_count(max: u64) -> u64 {
        max - 2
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
        Place::Arenas { first } => memory.arenas(u64::from(program.datum(first).start))?,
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
