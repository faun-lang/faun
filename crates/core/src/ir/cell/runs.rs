//! Counted cells kept in runs of cells of one size. Enter through
//! [`Runs::append`].
//!
//! A cell is its count, then its fields; its size is known wherever it is
//! built or given up, so it keeps none. Cells of one size lie end to end in
//! runs, each an ordinary block of the heap whose count says it is a run:
//! its words are the block's size, that count, the size of its cells and
//! the next run of that size, then the cells. A cell's address, as the
//! program holds it, is one word before the cell, where a block's size
//! would be, so its count and fields lie where every cell's do. A free cell
//! counts zero and holds the next free cell of its size in its first word
//! of fields. Before the heap grows, runs whose cells are all free go back
//! to it.

use super::super::natural::RunsHeap;
use super::super::packing::Packed;
use super::super::{
    Binary, Builder, DataId, FunctionId, Offset, Program, Relation, ValueId, Width,
};
use super::{A, W, number};

/// The words of a size's slot in the globals.
const HEAD: i32 = 0;
const FILLED: i32 = 1;
const END: i32 = 2;
const NEWEST: i32 = 3;
const NEXT_BYTES: i32 = 4;
const SLOT_WORDS: u64 = 5;

/// The words before a run's first cell.
const RUN_WORDS: u64 = 4;

#[derive(Clone, Copy, Debug)]
enum Layout {
    Cell,
    Buffer { page: u64, aligned: FunctionId },
}

impl Layout {
    const fn offset(self) -> i32 {
        match self {
            Self::Cell => 0,
            Self::Buffer { .. } => 1,
        }
    }

    const fn words(self) -> u64 {
        match self {
            Self::Cell => RUN_WORDS,
            Self::Buffer { .. } => Runs::BUFFER_WORDS,
        }
    }
}

/// The cells of a program in runs: a slot in the globals for each size.
#[derive(Clone, Debug)]
pub(in crate::ir) struct Runs {
    slots: DataId,
    sizes: Vec<u64>,
    word: u64,
    take: FunctionId,
    layout: Layout,
}

impl Runs {
    pub(in crate::ir) const BUFFER_WORDS: u64 = RUN_WORDS + 1;

    /// Lay out a slot for each of `sizes`, in bytes, and define the routine
    /// taking a cell and `sweep`, declared before, giving back empty runs.
    /// `allocate` takes a block from the heap; `run` is the count that marks
    /// a run.
    pub(in crate::ir) fn append(
        program: &mut Program,
        sizes: Vec<u64>,
        word_bits: u16,
        heap: RunsHeap,
    ) -> Self {
        Self::with_layout(program, sizes, word_bits, heap, Layout::Cell)
    }

    pub(in crate::ir) fn buffers(
        program: &mut Program,
        sizes: Vec<u64>,
        word_bits: u16,
        heap: RunsHeap,
        (page, aligned): (u64, FunctionId),
    ) -> Self {
        Self::with_layout(
            program,
            sizes,
            word_bits,
            heap,
            Layout::Buffer { page, aligned },
        )
    }

    fn with_layout(
        program: &mut Program,
        sizes: Vec<u64>,
        word_bits: u16,
        heap: RunsHeap,
        layout: Layout,
    ) -> Self {
        let word = u64::from(word_bits / 8);
        let width = usize::from(word_bits / 8);
        let padding = program.globals().len().next_multiple_of(width) - program.globals().len();
        if padding != 0 {
            program.global(&vec![0; padding]);
        }
        let mut bytes = Vec::new();
        for &size in &sizes {
            let first = match layout {
                Layout::Cell => (RUN_WORDS * word + 16 * size).max(256),
                Layout::Buffer { .. } => 0,
            };
            for value in [0, 0, 0, 0, first] {
                bytes.extend_from_slice(&value.to_le_bytes()[..width]);
            }
        }
        let slots = program.global(&bytes);
        let name = match layout {
            Layout::Cell => "cell.take",
            Layout::Buffer { .. } => "buffer.take",
        };
        let take = program.declare(name, &[A, W], &[A]);
        let runs = Self {
            slots,
            sizes,
            word,
            take,
            layout,
        };
        runs.define_take(program, heap);
        runs.define_sweep(program, heap);
        runs
    }

    /// Where the slots lie, how many there are, and how wide each is, for
    /// a test walking the heap.
    pub(in crate::ir) const fn table(&self) -> (DataId, usize, u64) {
        (self.slots, self.sizes.len(), SLOT_WORDS * self.word)
    }

    pub(in crate::ir) fn take_buffer(
        &self,
        b: &mut Builder<'_>,
        index: ValueId,
        size: ValueId,
    ) -> ValueId {
        let base = b.address_of(self.slots);
        let stride = number(b, SLOT_WORDS * self.word);
        let bytes = b.binary(Binary::Mul, index, stride);
        let slot = byte_offset(b, base, bytes);
        b.call_one(self.take, &[slot, size])
    }

    pub(in crate::ir) fn free_buffer(b: &mut Builder<'_>, block: ValueId, slot: ValueId) {
        Self::put(b, block, slot, 1);
    }

    /// The bytes a cell of `fields` bytes of fields takes: its count and
    /// its fields, in whole words, and never less than two words, so that
    /// a free cell holds the next.
    pub(in crate::ir) const fn cell_bytes(fields: u64, word: u64) -> u64 {
        let bytes = (word + fields).div_ceil(word) * word;
        if bytes < 2 * word { 2 * word } else { bytes }
    }

    /// The bytes a cell of `packed` takes.
    pub(in crate::ir) const fn size_of(&self, packed: &Packed) -> u64 {
        Self::cell_bytes(packed.size, self.word)
    }

    /// A new cell of `size` bytes, counted once, as the program holds it.
    pub(in crate::ir) fn allocate(&self, b: &mut Builder<'_>, size: u64) -> ValueId {
        let slot = self.slot(b, size);
        let bytes = number(b, size);
        let cell = b.call_one(self.take, &[slot, bytes]);
        self.held_at(b, cell)
    }

    /// Give back the cell of `size` bytes the program holds as `object`,
    /// whose last claim is gone.
    pub(in crate::ir) fn free(&self, b: &mut Builder<'_>, object: ValueId, size: u64) {
        let cell = self.cell_at(b, object);
        let slot = self.slot(b, size);
        Self::put(b, cell, slot, 0);
    }

    fn put(b: &mut Builder<'_>, cell: ValueId, slot: ValueId, count: i32) {
        let head = b.load(Width::Word, slot, Offset::Words(HEAD));
        let nil = number(b, 0);
        b.store(Width::Word, cell, Offset::Words(count), nil);
        b.store(Width::Word, cell, Offset::Words(count + 1), head);
        let named = b.convert(W, cell);
        b.store(Width::Word, slot, Offset::Words(HEAD), named);
    }

    fn slot(&self, b: &mut Builder<'_>, size: u64) -> ValueId {
        let index = self
            .sizes
            .iter()
            .position(|&each| each == size)
            .expect("every size a cell is built at has a slot");
        let at = u64::try_from(index).expect("a few sizes") * SLOT_WORDS * self.word;
        let slots = b.address_of(self.slots);
        offset(b, slots, at)
    }

    /// The cell `object` names, one word past it.
    fn cell_at(&self, b: &mut Builder<'_>, object: ValueId) -> ValueId {
        offset(b, object, self.word)
    }

    /// The address the program holds a cell at, one word before it.
    fn held_at(&self, b: &mut Builder<'_>, cell: ValueId) -> ValueId {
        let at = b.convert(W, cell);
        let word = number(b, self.word);
        let held = b.binary(Binary::Sub, at, word);
        b.convert(A, held)
    }

    /// `cell.take(slot, size)`: the first free cell of the slot's size, or
    /// the next of the run being filled, or the first of a new run.
    fn define_take(&self, program: &mut Program, heap: RunsHeap) {
        let name = match self.layout {
            Layout::Cell => "cell.run",
            Layout::Buffer { .. } => "buffer.run",
        };
        let run = program.declare(name, &[A, W], &[A]);
        self.define_run(program, run, heap);
        let count = self.layout.offset();
        program.define(self.take, |b, args| {
            let (slot, size) = (args[0], args[1]);
            let one = number(b, 1);
            let free = b.load(Width::Word, slot, Offset::Words(HEAD));
            b.exit_if(free, |b| {
                let cell = b.convert(A, free);
                let next = b.load(Width::Word, cell, Offset::Words(count + 1));
                b.store(Width::Word, slot, Offset::Words(HEAD), next);
                b.store(Width::Word, cell, Offset::Words(count), one);
                b.ret(&[cell]);
            });
            let filled = b.load(Width::Word, slot, Offset::Words(FILLED));
            let end = b.load(Width::Word, slot, Offset::Words(END));
            let after = b.binary(Binary::Add, filled, size);
            let beyond = b.compare(Relation::Less, end, after);
            b.exit_unless(beyond, |b| {
                b.store(Width::Word, slot, Offset::Words(FILLED), after);
                let cell = b.convert(A, filled);
                b.store(Width::Word, cell, Offset::Words(count), one);
                b.ret(&[cell]);
            });
            let cell = b.call_one(run, &[slot, size]);
            b.ret(&[cell]);
        });
    }

    /// `cell.run(slot, size)`: the first cell of a new run of the slot's
    /// size, which the slot fills next.
    fn define_run(&self, program: &mut Program, run: FunctionId, heap: RunsHeap) {
        let word = self.word;
        program.define(run, |b, args| {
            let (slot, size) = (args[0], args[1]);
            let one = number(b, 1);
            let (block, bytes) = self.new_run(b, heap, slot);
            let marked = number(b, heap.run);
            b.store(Width::Word, block, Offset::Words(1), marked);
            b.store(Width::Word, block, Offset::Words(2), size);
            let newest = b.load(Width::Word, slot, Offset::Words(NEWEST));
            b.store(Width::Word, block, Offset::Words(3), newest);
            let named = b.convert(W, block);
            b.store(Width::Word, slot, Offset::Words(NEWEST), named);
            let granted = b.load(Width::Word, block, Offset::Words(0));
            let end = b.binary(Binary::Add, named, granted);
            b.store(Width::Word, slot, Offset::Words(END), end);
            let first = number(b, self.layout.words() * word);
            let first = b.binary(Binary::Add, named, first);
            let after = b.binary(Binary::Add, first, size);
            b.store(Width::Word, slot, Offset::Words(FILLED), after);
            if let Some(bytes) = bytes {
                Self::grow_next_run(b, heap, slot, bytes);
            }
            let cell = b.convert(A, first);
            b.store(Width::Word, cell, Offset::Words(self.layout.offset()), one);
            b.ret(&[cell]);
        });
    }

    fn new_run(
        &self,
        b: &mut Builder<'_>,
        heap: RunsHeap,
        slot: ValueId,
    ) -> (ValueId, Option<ValueId>) {
        if let Layout::Buffer { page, aligned } = self.layout {
            let bytes = number(b, page);
            let block = b.call_one(aligned, &[bytes]);
            let slot = b.convert(W, slot);
            b.store(Width::Word, block, Offset::Words(4), slot);
            return (block, None);
        }
        let bytes = b.load(Width::Word, slot, Offset::Words(NEXT_BYTES));
        let header = number(b, 3 * self.word);
        let capacity = b.binary(Binary::Sub, bytes, header);
        let block = b.call_one(heap.allocate, &[capacity]);
        (block, Some(bytes))
    }

    fn grow_next_run(b: &mut Builder<'_>, heap: RunsHeap, slot: ValueId, bytes: ValueId) {
        let doubled = b.binary(Binary::Add, bytes, bytes);
        let most = number(b, heap.most_run);
        let small = b.compare(Relation::Less, doubled, most);
        let next = b.if_(
            small,
            &[W],
            |b| b.yield_(&[doubled]),
            |b| b.yield_(&[bytes]),
        )[0];
        b.store(Width::Word, slot, Offset::Words(NEXT_BYTES), next);
    }

    /// `cell.sweep()`: give every run but the newest of each size whose
    /// cells are all free back to the heap, and list the free cells of the
    /// rest anew. Returns whether any run went back.
    fn define_sweep(&self, program: &mut Program, heap: RunsHeap) {
        let count = u64::try_from(self.sizes.len()).expect("a few sizes");
        let stride = SLOT_WORDS * self.word;
        let slots = self.slots;
        let word = self.word;
        let layout = self.layout;
        program.define(heap.sweep, |b, _| {
            let nil = number(b, 0);
            let given = b.loop_(&[nil, nil], &[W], |b, state| {
                let (index, any) = (state[0], state[1]);
                let all = number(b, count);
                let done = b.compare(Relation::Equal, index, all);
                b.exit_if(done, |b| b.break_(&[any]));
                let base = b.address_of(slots);
                let bytes = number(b, stride);
                let at = b.binary(Binary::Mul, index, bytes);
                let slot = byte_offset(b, base, at);
                let any = Sweep { slot, word, layout }.size(b, any);
                let one = number(b, 1);
                let index = b.binary(Binary::Add, index, one);
                b.continue_(&[index, any]);
            })[0];
            b.ret(&[given]);
        });
    }
}

/// The sweep of one size's runs, through the slot at `slot`.
#[derive(Clone, Copy)]
struct Sweep {
    slot: ValueId,
    word: u64,
    layout: Layout,
}

impl Sweep {
    /// Sweep the size's runs, and return whether any went back, or `any`
    /// already had.
    fn size(self, b: &mut Builder<'_>, any: ValueId) -> ValueId {
        let slot = self.slot;
        let newest = b.load(Width::Word, slot, Offset::Words(NEWEST));
        let link = offset(b, slot, 3 * self.word);
        let link = b.convert(W, link);
        let nil = number(b, 0);
        let state = b.loop_(&[newest, link, nil, any], &[W, W], |b, state| {
            let (run, link, head, any) = (state[0], state[1], state[2], state[3]);
            let nil = number(b, 0);
            let done = b.compare(Relation::Equal, run, nil);
            b.exit_if(done, |b| b.break_(&[head, any]));
            let at = b.convert(A, run);
            let next = b.load(Width::Word, at, Offset::Words(3));
            let (listed, live) = self.cells(b, at, newest, head);
            let link_at = b.convert(A, link);
            let is_newest = b.compare(Relation::Equal, run, newest);
            let kept = b.binary(Binary::Or, live, is_newest);
            b.exit_unless(kept, |b| {
                b.store(Width::Word, link_at, Offset::Words(0), next);
                let free = number(b, 0);
                b.store(Width::Word, at, Offset::Words(1), free);
                let one = number(b, 1);
                b.continue_(&[next, link, head, one]);
            });
            let three = number(b, 3 * self.word);
            let link = b.binary(Binary::Add, run, three);
            b.continue_(&[next, link, listed, any]);
        });
        b.store(Width::Word, slot, Offset::Words(HEAD), state[0]);
        state[1]
    }

    /// List the free cells of the run at `run` onto `head`, and say whether
    /// any is in use. The newest run is filled only to where the slot says.
    fn cells(
        self,
        b: &mut Builder<'_>,
        run: ValueId,
        newest: ValueId,
        head: ValueId,
    ) -> (ValueId, ValueId) {
        let size = b.load(Width::Word, run, Offset::Words(2));
        let named = b.convert(W, run);
        let end = self.filled_to(b, run, newest);
        let first = number(b, self.layout.words() * self.word);
        let first = b.binary(Binary::Add, named, first);
        let nil = number(b, 0);
        let found = b.loop_(&[first, head, nil], &[W, W], |b, state| {
            let (at, head, live) = (state[0], state[1], state[2]);
            let after = b.binary(Binary::Add, at, size);
            let beyond = b.compare(Relation::Less, end, after);
            b.exit_if(beyond, |b| b.break_(&[head, live]));
            let cell = b.convert(A, at);
            let count = b.load(Width::Word, cell, Offset::Words(self.layout.offset()));
            let nil = number(b, 0);
            let free = b.compare(Relation::Equal, count, nil);
            b.if_(
                free,
                &[],
                |b| {
                    b.store(
                        Width::Word,
                        cell,
                        Offset::Words(self.layout.offset() + 1),
                        head,
                    );
                    b.continue_(&[after, at, live]);
                },
                |b| {
                    let one = number(b, 1);
                    b.continue_(&[after, head, one]);
                },
            );
        });
        (found[0], found[1])
    }
}

impl Sweep {
    /// Where the cells of the run at `run` end: where the slot says, for
    /// the newest run, which is being filled.
    fn filled_to(self, b: &mut Builder<'_>, run: ValueId, newest: ValueId) -> ValueId {
        let slot = self.slot;
        let named = b.convert(W, run);
        let is_newest = b.compare(Relation::Equal, named, newest);
        b.if_(
            is_newest,
            &[W],
            |b| {
                let filled = b.load(Width::Word, slot, Offset::Words(FILLED));
                b.yield_(&[filled]);
            },
            |b| {
                let bytes = b.load(Width::Word, run, Offset::Words(0));
                let end = b.binary(Binary::Add, named, bytes);
                b.yield_(&[end]);
            },
        )[0]
    }
}

/// The address `bytes` bytes past `object`.
fn offset(b: &mut Builder<'_>, object: ValueId, bytes: u64) -> ValueId {
    let bytes = number(b, bytes);
    byte_offset(b, object, bytes)
}

fn byte_offset(b: &mut Builder<'_>, object: ValueId, bytes: ValueId) -> ValueId {
    let base = b.convert(W, object);
    let address = b.binary(Binary::Add, base, bytes);
    b.convert(A, address)
}
