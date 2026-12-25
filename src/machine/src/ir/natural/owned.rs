//! A heap in one run of memory that belongs to the program from the start.
//!
//! A search starts at the last allocation. At the end of the part that is in
//! use, it continues from the beginning. It joins the free blocks that it
//! passes. If no block has room, the heap uses more of the run. It grows by at
//! least a quarter, so the number of searches that fail is logarithmic in the
//! memory the program needs.
//!
//! The heap doesn't use the whole run from the start, because a small program's
//! blocks would then be spread over all of it. That would leave no room between
//! them for a large block.

use super::heap::{
    Allocator, Arena, KeptHeap, Place, SizeClasses, SizeWord, block_size, claiming, coalescing,
};
use super::{
    A, Binary, Builder, DataId, FunctionId, Heap, Offset, Program, ValueId, W, Width, add, address,
    declare, eq, lt, number, size64, sub,
};

/// The heap grows by its size in use divided by this.
const GROWTH: u64 = 4;

/// The smallest block, in words.
const SMALLEST_BLOCK: usize = 4;

#[derive(Clone, Copy, Debug)]
enum Extent {
    Globals {
        data: DataId,
        bytes: usize,
    },
    Target {
        start: FunctionId,
        bytes: FunctionId,
    },
}

#[derive(Clone, Copy)]
struct Region {
    extent: Extent,
    /// A global of two words: the offset where the next search starts, and the
    /// number of bytes in use.
    state: DataId,
}

impl Region {
    fn append(p: &mut Program, heap: Heap, word: usize) -> Result<Self, String> {
        let extent = if let Heap::Globals { bytes } = heap {
            align_globals(p, word);
            if u32::try_from(p.globals().len() + bytes).is_err() {
                return Err("natural heap exceeds the globals pool".to_owned());
            }
            let data = p.global(&vec![0; bytes]);
            Extent::Globals { data, bytes }
        } else {
            Extent::Target {
                start: p.external("heap_start", &[], crate::ir::Returns::Values(&[A])),
                bytes: p.external("heap_bytes", &[], crate::ir::Returns::Values(&[W])),
            }
        };
        align_globals(p, word);
        let state = p.global(&vec![0; 2 * word]);
        Ok(Self { extent, state })
    }

    const fn place(self) -> Place {
        match self.extent {
            Extent::Globals { data, .. } => Place::Run {
                blocks: data,
                state: self.state,
            },
            Extent::Target { .. } => Place::Target,
        }
    }

    fn start(self, b: &mut Builder<'_>) -> ValueId {
        match self.extent {
            Extent::Globals { data, .. } => b.address_of(data),
            Extent::Target { start, .. } => b.call_one(start, &[]),
        }
    }

    fn bytes(self, b: &mut Builder<'_>) -> ValueId {
        match self.extent {
            Extent::Globals { bytes, .. } => number(b, size64(bytes)),
            Extent::Target { bytes, .. } => b.call_one(bytes, &[]),
        }
    }

    fn load(self, b: &mut Builder<'_>, at: i32) -> ValueId {
        let state = b.address_of(self.state);
        b.load(Width::Word, state, Offset::Words(at))
    }

    fn store(self, b: &mut Builder<'_>, at: i32, value: ValueId) {
        let state = b.address_of(self.state);
        b.store(Width::Word, state, Offset::Words(at), value);
    }

    fn next_search(self, b: &mut Builder<'_>) -> ValueId {
        self.load(b, 0)
    }

    fn set_next_search(self, b: &mut Builder<'_>, offset: ValueId) {
        self.store(b, 0, offset);
    }

    fn used(self, b: &mut Builder<'_>) -> ValueId {
        self.load(b, 1)
    }

    fn set_used(self, b: &mut Builder<'_>, bytes: ValueId) {
        self.store(b, 1, bytes);
    }
}

fn align_globals(p: &mut Program, word: usize) {
    let padding = p.globals().len().next_multiple_of(word) - p.globals().len();
    if padding != 0 {
        p.global(&vec![0; padding]);
    }
}

/// Defines the allocator of a heap that doesn't ask the target for memory.
///
/// # Errors
/// Reports a heap too large for the globals.
pub(super) fn allocator(
    p: &mut Program,
    heap: Heap,
    arena: Arena,
    classes: Option<SizeClasses>,
    sweep_cells: Option<FunctionId>,
) -> Result<Allocator, String> {
    let region = Region::append(p, heap, arena.word)?;
    p.kept_heap = Some(KeptHeap::new(region.place(), arena, classes));
    let search = Search {
        region,
        coalesce: coalescing(p),
        extend: extending(p, region, arena),
        flush: classes.map(|classes| flushing(p, classes, sweep_cells)),
        sizes: arena.sizes(),
    };
    let claim = claiming(p, arena.word);
    let found = |b: &mut Builder<'_>, requested: ValueId, cap: ValueId| {
        let base = region.start(b);
        let found = search.find(b, base, requested);
        let at = address(b, base, found);
        b.call(claim, &[at, requested, cap]);
        let taken = b.load(Width::Word, at, Offset::Words(0));
        let after = add(b, found, taken);
        region.set_next_search(b, after);
        b.ret(&[at]);
    };
    let allocate = declare(p, "nat.allocate", &[W], &[A]);
    let search = (classes.is_some() && arena.cells.is_some())
        .then(|| declare(p, "nat.search", &[W, W], &[A]));
    p.define(allocate, |b, args| {
        let requested = enter(b, arena, classes, args[0]);
        let Some(search) = search else {
            return found(b, requested, args[0]);
        };
        let block = b.call_one(search, &[args[0], requested]);
        b.ret(&[block]);
    });
    if let Some(search) = search {
        p.define(search, |b, args| found(b, args[1], args[0]));
    }
    Ok(Allocator {
        allocate,
        search,
        requested: None,
    })
}

/// Returns from the routine if the size's list has a block, or if the request
/// is for nothing. A request that is too large fails. Otherwise this returns
/// the size of the block to search for.
fn enter(b: &mut Builder<'_>, arena: Arena, classes: Option<SizeClasses>, cap: ValueId) -> ValueId {
    // If the request is for nothing or its size wraps, this is less than the
    // smallest block. No size list has a block for it, so it reaches
    // `answer_unusual`.
    let requested = block_size(b, cap, arena.word);
    match classes {
        Some(classes) => classes.take(b, requested, cap, |b| {
            arena.answer_unusual(b, cap);
            b.yield_(&[]);
        }),
        None => arena.answer_unusual(b, cap),
    }
    requested
}

/// Defines `nat.flush()`, which frees the runs of cells in which every cell is
/// free, and gives all listed blocks back to the search. It returns whether
/// there were any.
fn flushing(p: &mut Program, classes: SizeClasses, sweep_cells: Option<FunctionId>) -> FunctionId {
    let flush = declare(p, "nat.flush", &[], &[W]);
    p.define(flush, |b, _| {
        let swept = match sweep_cells {
            Some(sweep) => b.call_one(sweep, &[]),
            None => number(b, 0),
        };
        let listed = classes.flush(b);
        let given = b.binary(Binary::Or, swept, listed);
        b.ret(&[given]);
    });
    flush
}

#[derive(Clone, Copy)]
struct Search {
    region: Region,
    coalesce: FunctionId,
    extend: FunctionId,
    /// Runs [`flushing`]'s routine, if there are size lists.
    flush: Option<FunctionId>,
    sizes: SizeWord,
}

impl Search {
    /// Returns the offset from `base` of a free block of at least `requested`
    /// bytes.
    ///
    /// Searching again is another round of the loop. A recursive call would
    /// make every program that allocates look as if its own calls recur.
    fn find(self, b: &mut Builder<'_>, base: ValueId, requested: ValueId) -> ValueId {
        let nil = number(b, 0);
        let used = self.region.used(b);
        let from = self.region.next_search(b);
        b.loop_(&[from, nil, used], &[W], |b, state| {
            let (offset, wrapped, used) = (state[0], state[1], state[2]);
            let past = eq(b, offset, used);
            b.exit_if(past, |b| self.go_on(b, wrapped, used, requested));
            let at = address(b, base, offset);
            let refs = b.load(Width::Word, at, Offset::Words(1));
            let live = lt(b, nil, refs);
            b.exit_if(live, |b| {
                let size = b.load(Width::Word, at, Offset::Words(0));
                let size = self.sizes.size(b, size);
                let next = add(b, offset, size);
                b.continue_(&[next, wrapped, used]);
            });
            let merged = b.call_one(self.coalesce, &[base, offset, used]);
            b.store(Width::Word, at, Offset::Words(0), merged);
            let small = lt(b, merged, requested);
            b.exit_if(small, |b| {
                let next = add(b, offset, merged);
                b.continue_(&[next, wrapped, used]);
            });
            b.break_(&[offset]);
        })[0]
    }

    /// Handles reaching the end of the part in use. The search first continues
    /// from the start. If it has already done that, the heap uses more of the
    /// run.
    fn go_on(self, b: &mut Builder<'_>, wrapped: ValueId, used: ValueId, requested: ValueId) {
        let nil = number(b, 0);
        let one = number(b, 1);
        b.exit_unless(wrapped, |b| b.continue_(&[nil, one, used]));
        // First search again with the blocks from the size lists, so that
        // keeping lists never makes the heap larger.
        if let Some(flush) = self.flush {
            let given = b.call_one(flush, &[]);
            b.exit_if(given, |b| b.continue_(&[nil, one, used]));
        }
        // If the run has too little left, the new block may still have room
        // once it is joined to a free block before it. The search goes around
        // again to find out.
        let enough = b.call_one(self.extend, &[requested]);
        b.exit_if(enough, |b| b.break_(&[used]));
        let used = self.region.used(b);
        b.continue_(&[nil, one, used]);
    }
}

/// Defines a routine that uses more of the run.
///
/// It adds a quarter of the size in use or `requested` bytes, whichever is
/// more, or everything that is left. It returns whether the new block has room
/// for `requested`.
fn extending(p: &mut Program, region: Region, Arena { word, fail, .. }: Arena) -> FunctionId {
    let extend = declare(p, "nat.extend", &[W], &[W]);
    p.define(extend, |b, args| {
        let requested = args[0];
        let used = region.used(b);
        let bytes = region.bytes(b);
        let full = eq(b, used, bytes);
        b.fail_if(full, fail);
        let left = sub(b, bytes, used);
        let parts = number(b, GROWTH * size64(word));
        let quarter = b.binary(Binary::Div, used, parts);
        let unit = number(b, size64(word));
        let quarter = b.binary(Binary::Mul, quarter, unit);
        let more = lt(b, requested, quarter);
        let step = b.if_(
            more,
            &[W],
            |b| b.yield_(&[quarter]),
            |b| b.yield_(&[requested]),
        )[0];
        // If the rest would be too small to be a block, take it as well.
        let smallest = number(b, size64(SMALLEST_BLOCK * word));
        let kept = add(b, step, smallest);
        let last = lt(b, left, kept);
        let size = b.if_(last, &[W], |b| b.yield_(&[left]), |b| b.yield_(&[step]))[0];
        let base = region.start(b);
        let at = address(b, base, used);
        let nil = number(b, 0);
        b.store(Width::Word, at, Offset::Words(0), size);
        b.store(Width::Word, at, Offset::Words(1), nil);
        let used = add(b, used, size);
        region.set_used(b, used);
        let short = lt(b, size, requested);
        let enough = eq(b, short, nil);
        b.ret(&[enough]);
    });
    extend
}
