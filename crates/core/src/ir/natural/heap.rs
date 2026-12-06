use super::{
    A, Binary, Builder, Config, DataId, FunctionId, HeapGrowth, Offset, Program, ValueId, W, Width,
    add, address, declare, eq, header, lt, number, set_length, size64, sub,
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
}

struct ClassLookup {
    class: ValueId,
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
) {
    p.define(retain, |b, args| {
        let a = args[0];
        let refs = live_count(b, a, fail);
        let immortal = number(b, max);
        let static_ = eq(b, refs, immortal);
        b.unless(static_, |b| {
            let limit = number(b, max - 1);
            let full = eq(b, refs, limit);
            b.fail_if(full, fail);
            let one = number(b, 1);
            let next = add(b, refs, one);
            b.store(Width::Word, a, Offset::Words(1), next);
        });
        b.ret(&[a]);
    });
    p.define(release, |b, args| {
        let a = args[0];
        let refs = live_count(b, a, fail);
        let immortal = number(b, max);
        let static_ = eq(b, refs, immortal);
        b.unless(static_, |b| {
            let one = number(b, 1);
            let next = sub(b, refs, one);
            if let Some(classes) = classes {
                let nil = number(b, 0);
                let last = eq(b, next, nil);
                b.when(last, |b| classes.put(b, a));
            }
            b.store(Width::Word, a, Offset::Words(1), next);
        });
        b.ret(&[]);
    });
}

fn live_count(b: &mut Builder<'_>, object: ValueId, fail: FunctionId) -> ValueId {
    let refs = b.load(Width::Word, object, Offset::Words(1));
    let zero = number(b, 0);
    let freed = eq(b, refs, zero);
    b.fail_if(freed, fail);
    refs
}

// The request checks and first-fit scan stay together; nested work is
// generated separately to bound the narrow target's frame pressure.
#[expect(clippy::too_many_lines)]
fn allocator(
    p: &mut Program,
    config: Config,
    word: usize,
    zero: DataId,
    fail: FunctionId,
) -> Result<FunctionId, String> {
    let padding = (word - p.globals().len() % word) % word;
    if p.globals()
        .len()
        .checked_add(padding)
        .and_then(|n| n.checked_add(config.heap_bytes))
        .is_none_or(|n| u32::try_from(n).is_err())
    {
        return Err("natural heap exceeds the globals pool".to_owned());
    }
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
    let mut bytes = vec![0; config.heap_bytes];
    header(&mut bytes, 0, size64(config.heap_bytes), word);
    let heap = p.global(&bytes);
    let coalesce = coalescing(p);
    let claim = claiming(p, word);
    let allocate = declare(p, "nat.allocate", &[W], &[A]);
    p.define(allocate, |b, args| {
        let cap = args[0];
        let nil = number(b, 0);
        let empty = eq(b, cap, nil);
        b.exit_if(empty, |b| {
            let z = b.address_of(zero);
            b.ret(&[z]);
        });
        let limit = number(b, size64(config.heap_bytes - 3 * word));
        let huge = lt(b, limit, cap);
        b.fail_if(huge, fail);
        // The aligned pool fits a word, so even the rounding addition fits.
        let overhead = number(b, size64(4 * word - 1));
        let size = add(b, cap, overhead);
        let unit = number(b, size64(word));
        let units = b.binary(Binary::Div, size, unit);
        let requested = b.binary(Binary::Mul, units, unit);
        let base = b.address_of(heap);
        let pool = number(b, size64(config.heap_bytes));
        let result = b.loop_(&[nil], &[A], |b, state| {
            let offset = state[0];
            let end = eq(b, offset, pool);
            b.fail_if(end, fail);
            let at = address(b, base, offset);
            let size = b.load(Width::Word, at, Offset::Words(0));
            let refs = b.load(Width::Word, at, Offset::Words(1));
            let free = eq(b, refs, nil);
            b.if_(
                free,
                &[],
                |b| {
                    let merged = b.call_one(coalesce, &[base, offset, pool]);
                    b.store(Width::Word, at, Offset::Words(0), merged);
                    let small = lt(b, merged, requested);
                    b.if_(
                        small,
                        &[],
                        |b| {
                            let next = add(b, offset, merged);
                            b.continue_(&[next]);
                        },
                        |b| {
                            b.call(claim, &[at, requested, cap]);
                            b.break_(&[at]);
                        },
                    );
                },
                |b| {
                    let next = add(b, offset, size);
                    b.continue_(&[next]);
                },
            );
        })[0];
        b.ret(&[result]);
    });
    Ok(allocate)
}

/// The allocator the heap's configuration asks for.
pub(super) fn allocation(
    program: &mut Program,
    config: Config,
    arena: Arena,
    classes: Option<SizeClasses>,
) -> Result<FunctionId, String> {
    if config.growth == HeapGrowth::Dynamic {
        Ok(growing(program, config, arena, classes))
    } else {
        allocator(program, config, arena.word, arena.empty, arena.fail)
    }
}

/// Words at the start of every arena: the next arena, and where its blocks
/// end. A next of zero is the first arena, the one in the globals.
const ARENA_WORDS: usize = 2;

/// What a 16-bit heap grows by when it is full, as a part of what it has:
/// a quarter, so it holds at most about a quarter more than the program
/// has needed at once, and asks the target a number of times logarithmic in
/// that.
const NARROW_GROWTH: u64 = 4;

/// The allocator of a heap that grows: a ring of arenas, searched first-fit
/// from where the last allocation ended. The first is in the globals and
/// holds no blocks, so the image holds none of the heap: every other comes
/// from the target's `grow`, the first of them `heap_bytes` large, which the
/// first allocation asks for. Where no arena has room, a new one at least as
/// large as the heap so far is asked for, so the heap doubles and a program
/// asks the target a number of times logarithmic in what it holds; on a
/// 16-bit target, at least a quarter as large, so the heap grows by a
/// quarter. Where the target has not that much, it is asked for no more
/// than is wanted.
///
/// Where the search starts is kept in the globals with the number of
/// arenas and the heap's size. Every allocation moves it, so a search that
/// coalesced blocks around it never starts inside one.
#[expect(
    clippy::too_many_lines,
    reason = "the search and the growth share the state they keep"
)]
fn growing(
    p: &mut Program,
    config: Config,
    Arena {
        word,
        max,
        empty: zero,
        fail,
    }: Arena,
    classes: Option<SizeClasses>,
) -> FunctionId {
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
    header(&mut state, 3, size64(config.heap_bytes), word);
    let kept_at = p.global(&state);
    let grow = p.external("grow", &[W], crate::ir::Returns::Values(&[A]));
    let coalesce = coalescing(p);
    let claim = claiming(p, word);
    let allocate = declare(p, "nat.allocate", &[W], &[A]);
    p.define(allocate, |b, args| {
        let cap = args[0];
        let nil = number(b, 0);
        let empty = eq(b, cap, nil);
        b.exit_if(empty, |b| {
            let z = b.address_of(zero);
            b.ret(&[z]);
        });
        // Far below what could wrap: no request that large is met.
        let limit = number(b, max / 4);
        let huge = lt(b, limit, cap);
        b.fail_if(huge, fail);
        let overhead = number(b, size64(4 * word - 1));
        let size = add(b, cap, overhead);
        let unit = number(b, size64(word));
        let units = b.binary(Binary::Div, size, unit);
        let requested = b.binary(Binary::Mul, units, unit);
        if let Some(classes) = classes {
            classes.take(b, requested, cap, claim);
        }
        let first = b.address_of(heap);
        let kept = b.address_of(kept_at);
        // An arena named by a word, where zero is the first.
        let arena_at = |b: &mut Builder<'_>, named: ValueId| {
            let nil = number(b, 0);
            let is_first = eq(b, named, nil);
            b.if_(
                is_first,
                &[A],
                |b| {
                    let first = b.address_of(heap);
                    b.yield_(&[first]);
                },
                |b| {
                    let at = b.convert(A, named);
                    b.yield_(&[at]);
                },
            )[0]
        };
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
                let again = b.call_one(allocate, &[cap]);
                b.ret(&[again]);
            });
        }
        // Nothing had room: a new arena, at least as large as the heap.
        let total = b.load(Width::Word, kept, Offset::Words(3));
        let header_bytes = number(b, size64(start));
        let least = add(b, requested, header_bytes);
        // A 16-bit heap grows by a quarter of itself rather than doubling:
        // it searches on from its last allocation, so it writes through
        // all it has before coming back to what was freed, and on a
        // 64 KiB machine that is what it holds.
        let step = if word == 2 {
            // In whole words, as every block is.
            let by = number(b, NARROW_GROWTH * size64(word));
            let words = b.binary(Binary::Div, total, by);
            let unit = number(b, size64(word));
            b.binary(Binary::Mul, words, unit)
        } else {
            total
        };
        let smaller = lt(b, least, step);
        let chunk = b.if_(smaller, &[W], |b| b.yield_(&[step]), |b| b.yield_(&[least]))[0];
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
    });
    allocate
}

/// The size of the smallest block, in words: a header of three and a word
/// of digits or fields.
const SMALLEST_BLOCK: u64 = 4;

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
    /// Gives every listed block back to the search, and answers whether
    /// there were any.
    flush: FunctionId,
}

impl SizeClasses {
    pub(super) fn append(p: &mut Program, word: usize, max: u64) -> Self {
        let padding = (word - p.globals().len() % word) % word;
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        let classes = usize::try_from(SIZE_CLASSES).expect("a few classes");
        let heads = p.global(&vec![0; classes * word]);
        let flush = Self::flushing(p, heads, word);
        Self {
            heads,
            word,
            listed: max - 1,
            flush,
        }
    }

    /// The routine giving every listed block back to the search.
    fn flushing(p: &mut Program, heads: DataId, word: usize) -> FunctionId {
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
    /// on one: a size below the smallest wraps past the last class.
    fn class(self, b: &mut Builder<'_>, size: ValueId) -> ClassLookup {
        let unit = number(b, size64(self.word));
        let words = b.binary(Binary::Div, size, unit);
        let smallest = number(b, SMALLEST_BLOCK);
        let class = sub(b, words, smallest);
        let classes = number(b, SIZE_CLASSES);
        let kept = lt(b, class, classes);
        ClassLookup { class, kept }
    }

    /// Put the block at `block`, whose last claim is going, on its size's
    /// list, and return, where it has one.
    pub(super) fn put(self, b: &mut Builder<'_>, block: ValueId) {
        let size = b.load(Width::Word, block, Offset::Words(0));
        let ClassLookup { class, kept } = self.class(b, size);
        b.exit_if(kept, |b| {
            let slot = Self::slot(b, self.heads, class, self.word);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            b.store(Width::Word, block, Offset::Words(2), first);
            let named = b.convert(W, block);
            b.store(Width::Word, slot, Offset::Words(0), named);
            let listed = number(b, self.listed);
            b.store(Width::Word, block, Offset::Words(1), listed);
            b.ret(&[]);
        });
    }

    /// Answer a block of `requested` bytes from its size's list, claimed for
    /// `cap` bytes, where the list has one.
    pub(super) fn take(
        self,
        b: &mut Builder<'_>,
        requested: ValueId,
        cap: ValueId,
        claim: FunctionId,
    ) {
        let ClassLookup { class, kept } = self.class(b, requested);
        b.when(kept, |b| {
            let slot = Self::slot(b, self.heads, class, self.word);
            let first = b.load(Width::Word, slot, Offset::Words(0));
            let nil = number(b, 0);
            let any = lt(b, nil, first);
            b.exit_if(any, |b| {
                let block = b.convert(A, first);
                let next = b.load(Width::Word, block, Offset::Words(2));
                b.store(Width::Word, slot, Offset::Words(0), next);
                b.call(claim, &[block, requested, cap]);
                b.ret(&[block]);
            });
        });
    }
}

fn coalescing(p: &mut Program) -> FunctionId {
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

fn claiming(p: &mut Program, word: usize) -> FunctionId {
    let f = declare(p, "nat.claim", &[A, W, W], &[]);
    p.define(f, |b, args| {
        let at = args[0];
        let requested = args[1];
        let cap = args[2];
        let merged = b.load(Width::Word, at, Offset::Words(0));
        let rest = sub(b, merged, requested);
        let minimum = number(b, size64(4 * word));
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
