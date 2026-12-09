//! Sequence blocks share the run free lists with counted cells. A buffer
//! starts in the first page of its run or mapping, so the allocator finds
//! the run's size and free list by rounding the address down to a page.

use super::super::cell::Runs;
use super::super::natural::{Config, Heap, Helper, KeptRuns, LARGE_BYTES, Library, RunsHeap};
use super::super::{Class, Direction, FunctionId};
use super::{
    A, Binary, Builder, Offset, Program, Relation, ValueId, W, Width, byte_offset, number,
};

// Aligned extents raise peak memory while buffers still carry the old header.
const GROUPED_BUFFERS: bool = option_env!("FAUN_GROUPED_BUFFERS").is_some();
const GROUPS_PER_DOUBLING: u64 = 4;
const _: () = assert!(GROUPS_PER_DOUBLING.is_power_of_two());
const PAGE: u64 = 4096;
// A larger buffer can grow into adjoining free space only in its own extent.
const POOLED_BYTES: u64 = 256;
const RUN_WORDS: u64 = Runs::BUFFER_WORDS;
const HEAP_WORDS: u64 = 3;
const SIZE: Offset = Offset::Words(2);
const SLOT: Offset = Offset::Words(4);

#[derive(Clone, Copy)]
pub(in crate::ir) struct Allocator {
    pub(in crate::ir) allocate: FunctionId,
    pub(in crate::ir) release: FunctionId,
    pub(in crate::ir) grow: Option<FunctionId>,
    pub(in crate::ir) size: FunctionId,
}

impl Allocator {
    pub(in crate::ir) const fn enabled(config: Config) -> bool {
        GROUPED_BUFFERS
            && config.word_bits >= 32
            && config.heap.is_requested()
            && config.size_classes
    }

    pub(in crate::ir) fn append(
        program: &mut Program,
        library: &Library,
        config: Config,
        sweep: FunctionId,
    ) -> Self {
        let word = u64::from(config.word_bits / 8);
        let max = (1 << (config.word_bits - 1)) - 1;
        let heap = HeapBlocks {
            word,
            allocate: library.require(Helper::Allocate),
            release: library.release,
            fail: library.fail,
            limit: max / 2 - 2 * PAGE,
            mapped: matches!(config.heap, Heap::Mapped { .. }),
        };
        let aligned = heap.define_aligned(program, library);
        let groups = Groups::append(program, config, sweep, heap, aligned);
        let size = define_size(program, word);
        let allocate = groups.define_allocate(program);
        let release = heap.define_release(program, 2 * max + 1);
        let mut allocator = Self {
            allocate,
            release,
            grow: None,
            size,
        };
        allocator.grow = library
            .define_extend(program)
            .map(|extend| heap.define_grow(program, extend, allocator.size));
        allocator
    }
}

struct Groups {
    runs: Runs,
    class: FunctionId,
    heap: HeapBlocks,
    aligned: FunctionId,
    largest: u64,
}

impl Groups {
    fn append(
        program: &mut Program,
        config: Config,
        sweep: FunctionId,
        heap: HeapBlocks,
        aligned: FunctionId,
    ) -> Self {
        let word = heap.word;
        let sizes = group_sizes(word);
        let pooled = sizes.partition_point(|&size| size <= POOLED_BYTES);
        let largest = sizes[pooled - 1];
        let class = define_class(program, &sizes);
        let runs_heap = RunsHeap {
            allocate: heap.allocate,
            sweep,
            run: RunsHeap::buffer_count(u64::MAX >> (64 - config.word_bits)),
            most_run: PAGE,
        };
        let runs = Runs::buffers(
            program,
            sizes[..pooled].to_vec(),
            config.word_bits,
            runs_heap,
            (PAGE, aligned),
        );
        let (slots, count, stride) = runs.table();
        program.kept_heap = program
            .kept_heap
            .map(|kept| kept.with_buffer_runs(KeptRuns::new(slots, count, stride)));
        Self {
            runs,
            class,
            heap,
            aligned,
            largest,
        }
    }

    fn define_allocate(&self, program: &mut Program) -> FunctionId {
        let allocate = program.declare("buffer.allocate", &[W], &[A]);
        program.define(allocate, |b, args| {
            let heap = self.heap;
            let limit = number(b, heap.limit - HEAP_WORDS * heap.word);
            let too_large = b.compare(Relation::Less, limit, args[0]);
            b.fail_if(too_large, heap.fail);
            let overhead = number(b, HEAP_WORDS * heap.word);
            let needed = b.binary(Binary::Add, args[0], overhead);
            let class = b.call(self.class, &[needed]);
            let [index, size] = [class[0], class[1]];
            let largest = number(b, self.largest);
            let direct = b.compare(Relation::Less, largest, size);
            let buffer = b.if_(
                direct,
                &[A],
                |b| {
                    let block = heap.take_direct(b, self.aligned, size);
                    b.yield_(&[block]);
                },
                |b| {
                    let block = self.runs.take_buffer(b, index, size);
                    b.yield_(&[block]);
                },
            )[0];
            let allocated = number(b, 1);
            b.store(Width::Word, buffer, Offset::Words(0), allocated);
            b.ret(&[buffer]);
        });
        allocate
    }
}

fn group_sizes(word: u64) -> Vec<u64> {
    let mut sizes = vec![4u64.max(GROUPS_PER_DOUBLING) * word];
    let mut band = sizes[0];
    while band < LARGE_BYTES {
        let step = band / GROUPS_PER_DOUBLING;
        sizes.extend((1..=band / step).map(|group| band + group * step));
        band *= 2;
    }
    sizes
}

fn define_class(program: &mut Program, sizes: &[u64]) -> FunctionId {
    let words: Vec<_> = sizes
        .iter()
        .flat_map(|&size| {
            u32::try_from(size)
                .expect("a group fits 32 bits")
                .to_le_bytes()
        })
        .collect();
    let table = program.intern(&words);
    let class = program.declare("buffer.class", &[W], &[W, W]);
    program.define(class, |b, args| {
        let needed = args[0];
        let zero = number(b, 0);
        let last = number(b, u64::try_from(sizes.len() - 1).expect("a few classes"));
        let largest = number(b, LARGE_BYTES);
        let large = b.compare(Relation::Less, largest, needed);
        b.exit_if(large, |b| b.ret(&[zero, needed]));
        let base = b.address_of(table);
        let found = b.loop_(&[zero, last], &[W], |b, state| {
            let (lo, hi) = (state[0], state[1]);
            let done = b.compare(Relation::Equal, lo, hi);
            b.exit_if(done, |b| b.break_(&[lo]));
            let sum = b.binary(Binary::Add, lo, hi);
            let mid = b.shift(W, Direction::Down, sum, 1);
            let size = size_at(b, base, mid);
            let short = b.compare(Relation::Less, size, needed);
            b.exit_if(short, |b| {
                let one = number(b, 1);
                let next = b.binary(Binary::Add, mid, one);
                b.continue_(&[next, hi]);
            });
            b.continue_(&[lo, mid]);
        })[0];
        let size = size_at(b, base, found);
        b.ret(&[found, size]);
    });
    class
}

fn size_at(b: &mut Builder<'_>, base: ValueId, index: ValueId) -> ValueId {
    let offset = b.shift(W, Direction::Up, index, 2);
    let address = byte_offset(b, base, offset);
    b.load(Width::Bits32, address, Offset::Bytes(0))
}

#[derive(Clone, Copy)]
struct HeapBlocks {
    word: u64,
    allocate: FunctionId,
    release: FunctionId,
    fail: FunctionId,
    limit: u64,
    mapped: bool,
}

impl HeapBlocks {
    fn define_aligned(self, program: &mut Program, library: &Library) -> FunctionId {
        let aligned = program.declare("buffer.extent", &[W], &[A]);
        program.define(aligned, |b, args| {
            let size = args[0];
            if self.mapped {
                self.map_large(b, size);
            }
            let raw = self.raw_block(b, size);
            let granted = b.load(Width::Word, raw, Offset::Words(0));
            let prefix = self.prefix(b, raw);
            let first = byte_offset(b, raw, prefix);
            let used = b.binary(Binary::Add, prefix, size);
            let suffix = b.binary(Binary::Sub, granted, used);
            let tail = byte_offset(b, first, size);
            b.when(prefix, |b| free_extent(b, raw, prefix));
            free_extent(b, tail, suffix);
            library.rejoin_remainder(b, tail);
            b.store(Width::Word, first, Offset::Words(0), size);
            let one = number(b, 1);
            b.store(Width::Word, first, Offset::Words(1), one);
            b.ret(&[first]);
        });
        aligned
    }

    fn prefix(self, b: &mut Builder<'_>, raw: ValueId) -> ValueId {
        let named = b.convert(W, raw);
        let up = number(b, PAGE - 1);
        let above = b.binary(Binary::Add, named, up);
        let base = round_down(b, above, PAGE, self.word);
        let prefix = b.binary(Binary::Sub, base, named);
        let next = b.both(prefix, |b| {
            let smallest = number(b, 4 * self.word);
            b.compare(Relation::Less, prefix, smallest)
        });
        let next = b.convert(Class::fixed(1), next);
        let page = number(b, PAGE);
        let later = b.binary(Binary::Add, prefix, page);
        b.select(next, later, prefix)
    }

    fn raw_block(self, b: &mut Builder<'_>, size: ValueId) -> ValueId {
        // Leave at least a smallest block on both sides of the aligned extent.
        let spare = number(b, PAGE + (8 - HEAP_WORDS) * self.word);
        let request = b.binary(Binary::Add, size, spare);
        b.call_one(self.allocate, &[request])
    }

    fn take_direct(self, b: &mut Builder<'_>, aligned: FunctionId, size: ValueId) -> ValueId {
        let header = number(b, RUN_WORDS * self.word);
        let requested = b.binary(Binary::Add, size, header);
        let up = number(b, self.word - 1);
        let up = b.binary(Binary::Add, requested, up);
        let requested = round_down(b, up, self.word, self.word);
        let base = b.call_one(aligned, &[requested]);
        let granted = b.load(Width::Word, base, Offset::Words(0));
        let bytes = b.binary(Binary::Sub, granted, header);
        b.store(Width::Word, base, SIZE, bytes);
        let zero = number(b, 0);
        b.store(Width::Word, base, SLOT, zero);
        let buffer = byte_offset(b, base, header);
        let one = number(b, 1);
        b.store(Width::Word, buffer, Offset::Words(1), one);
        buffer
    }

    fn map_large(self, b: &mut Builder<'_>, requested: ValueId) {
        let limit = number(b, LARGE_BYTES - PAGE - 16 * self.word);
        let below = b.compare(Relation::Less, requested, limit);
        b.exit_unless(below, |b| {
            let overhead = number(b, HEAP_WORDS * self.word);
            let cap = b.binary(Binary::Sub, requested, overhead);
            let least = number(b, LARGE_BYTES - HEAP_WORDS * self.word);
            let bigger = b.compare(Relation::Less, least, cap);
            let bigger = b.convert(Class::fixed(1), bigger);
            let cap = b.select(bigger, cap, least);
            let block = b.call_one(self.allocate, &[cap]);
            b.ret(&[block]);
        });
    }

    fn define_release(self, program: &mut Program, immortal: u64) -> FunctionId {
        let release = program.declare("buffer.release", &[A], &[]);
        program.define(release, |b, args| {
            let block = args[0];
            let managed = b.load(Width::Word, block, Offset::Words(0));
            b.exit_unless(managed, |b| {
                b.call(self.release, &[block]);
                b.ret(&[]);
            });
            let refs = b.load(Width::Word, block, Offset::Words(1));
            let zero = number(b, 0);
            let freed = b.compare(Relation::Equal, refs, zero);
            b.fail_if(freed, self.fail);
            let immortal = number(b, immortal);
            let permanent = b.compare(Relation::Equal, refs, immortal);
            b.exit_if(permanent, |b| b.ret(&[]));
            let one = number(b, 1);
            let last = b.compare(Relation::Equal, refs, one);
            b.exit_unless(last, |b| {
                let next = b.binary(Binary::Sub, refs, one);
                b.store(Width::Word, block, Offset::Words(1), next);
                b.ret(&[]);
            });
            let base = page_of(b, block, self.word);
            let listed = b.load(Width::Word, base, SLOT);
            b.exit_if(listed, |b| {
                let slot = b.convert(A, listed);
                Runs::free_buffer(b, block, slot);
                b.ret(&[]);
            });
            b.call(self.release, &[base]);
            b.ret(&[]);
        });
        release
    }

    fn define_grow(
        self,
        program: &mut Program,
        extend: FunctionId,
        size: FunctionId,
    ) -> FunctionId {
        let grow = program.declare("buffer.grow", &[A, W], &[W]);
        program.define(grow, |b, args| {
            let (block, capacity) = (args[0], args[1]);
            let nil = number(b, 0);
            let refs = b.load(Width::Word, block, Offset::Words(1));
            let one = number(b, 1);
            let alone = b.compare(Relation::Equal, refs, one);
            b.exit_unless(alone, |b| b.ret(&[nil]));
            let limit = number(b, self.limit - HEAP_WORDS * self.word);
            let too_big = b.compare(Relation::Less, limit, capacity);
            b.exit_if(too_big, |b| b.ret(&[nil]));
            let managed = b.load(Width::Word, block, Offset::Words(0));
            b.exit_unless(managed, |b| b.ret(&[nil]));
            let base = page_of(b, block, self.word);
            let old = b.call_one(size, &[block]);
            let add_header = number(b, HEAP_WORDS * self.word);
            let bytes = b.binary(Binary::Add, capacity, add_header);
            let short = b.compare(Relation::Less, old, bytes);
            b.exit_unless(short, |b| {
                let named = b.convert(W, block);
                b.ret(&[named]);
            });
            let listed = b.load(Width::Word, base, SLOT);
            b.exit_if(listed, |b| b.ret(&[nil]));
            let result = self.extend_direct(b, extend, base, bytes);
            b.ret(&[result]);
        });
        grow
    }

    fn extend_direct(
        self,
        b: &mut Builder<'_>,
        extend: FunctionId,
        base: ValueId,
        bytes: ValueId,
    ) -> ValueId {
        let limit = number(b, self.limit);
        let huge = b.compare(Relation::Less, limit, bytes);
        let nil = number(b, 0);
        b.exit_if(huge, |b| b.ret(&[nil]));
        let extra = number(b, (RUN_WORDS - HEAP_WORDS) * self.word);
        let cap = b.binary(Binary::Add, bytes, extra);
        let moved = b.call_one(extend, &[base, cap]);
        b.exit_unless(moved, |b| b.ret(&[nil]));
        let base = b.convert(A, moved);
        let granted = b.load(Width::Word, base, Offset::Words(0));
        let header = number(b, RUN_WORDS * self.word);
        let size = b.binary(Binary::Sub, granted, header);
        b.store(Width::Word, base, SIZE, size);
        b.binary(Binary::Add, moved, header)
    }
}

fn free_extent(b: &mut Builder<'_>, block: ValueId, size: ValueId) {
    let zero = number(b, 0);
    b.store(Width::Word, block, Offset::Words(0), size);
    b.store(Width::Word, block, Offset::Words(1), zero);
}

fn round_down(b: &mut Builder<'_>, bytes: ValueId, alignment: u64, word: u64) -> ValueId {
    let max = u64::MAX >> (64 - 8 * word);
    let mask = number(b, max & !(alignment - 1));
    b.binary(Binary::And, bytes, mask)
}

fn page_of(b: &mut Builder<'_>, block: ValueId, word: u64) -> ValueId {
    let bytes = b.convert(W, block);
    let page = round_down(b, bytes, PAGE, word);
    b.convert(A, page)
}

fn define_size(program: &mut Program, word: u64) -> FunctionId {
    let size = program.declare("buffer.size", &[A], &[W]);
    program.define(size, |b, args| {
        let base = page_of(b, args[0], word);
        let bytes = b.load(Width::Word, base, SIZE);
        b.ret(&[bytes]);
    });
    size
}

#[cfg(test)]
mod tests {
    use super::super::super::{evaluate, natural};
    use super::*;

    struct Fixture {
        program: Program,
        entry: FunctionId,
        blocks: Allocator,
    }

    fn fixture(heap: Heap) -> Fixture {
        let config = Config {
            word_bits: 64,
            heap,
            inline_small: true,
            reference_counts: natural::ReferenceCounts::Inline,
            join_routines: true,
            digit_runs: false,
            size_classes: true,
            word_access: natural::WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
        };
        let (mut program, entry) = Program::new("test");
        let sweep = program.declare("buffer.sweep", &[], &[W]);
        let mut needs = natural::Needs::default();
        needs.insert(Helper::Allocate);
        let library = natural::append(&mut program, config, needs, None, Some(sweep)).unwrap();
        let blocks = Allocator::append(&mut program, &library, config, sweep);
        Fixture {
            program,
            entry,
            blocks,
        }
    }

    fn run(program: &Program, entry: FunctionId) -> evaluate::Evaluation {
        crate::ir::validate(program).unwrap();
        evaluate::evaluate(
            program,
            entry,
            &[],
            evaluate::Config::default(),
            &mut evaluate::RejectHost,
        )
        .unwrap()
    }

    #[test]
    fn finds_size_and_reuses_freed_blocks_in_one_group() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Requested { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let small = number(b, 9);
            let buffer = b.call_one(blocks.allocate, &[small]);
            let size = b.call_one(blocks.size, &[buffer]);
            b.call(blocks.release, &[buffer]);
            let same_group = number(b, 16);
            let reused = b.call_one(blocks.allocate, &[same_group]);
            let original = b.convert(W, buffer);
            let address = b.convert(W, reused);
            let same = b.compare(Relation::Equal, original, address);
            let one = number(b, 1);
            let expected = number(b, 40);
            let correct = b.compare(Relation::Equal, size, expected);
            let both = b.binary(Binary::And, same, correct);
            let larger = number(b, 17);
            let different = b.call_one(blocks.allocate, &[larger]);
            let different_size = b.call_one(blocks.size, &[different]);
            let not_same = b.compare(Relation::Less, size, different_size);
            let both = b.binary(Binary::And, both, not_same);
            b.call(blocks.release, &[different]);
            b.call(blocks.release, &[reused]);
            let status = b.binary(Binary::Sub, one, both);
            b.ret(&[status]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], 0u8.into());
        assert_eq!(natural::live_objects(&program, &result), Some(0));
    }

    #[test]
    fn finds_size_after_moving_a_mapping_and_counts_it_as_live() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Mapped { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let bytes = number(b, 128 * 1024);
            let object = b.call_one(blocks.allocate, &[bytes]);
            let old_size = b.call_one(blocks.size, &[object]);
            let requested = number(b, 256 * 1024);
            let moved = b.call_one(blocks.grow.unwrap(), &[object, requested]);
            let moved = b.convert(Class::Address, moved);
            let new_size = b.call_one(blocks.size, &[moved]);
            let grew = b.compare(Relation::Less, old_size, new_size);
            let one = number(b, 1);
            let status = b.binary(Binary::Sub, one, grew);
            b.ret(&[status]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], 0u8.into());
        assert_eq!(natural::live_objects(&program, &result), Some(1));
    }

    #[test]
    fn a_claim_to_the_buffer_prevents_moving_its_mapping() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Mapped { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let bytes = number(b, 128 * 1024);
            let buffer = b.call_one(blocks.allocate, &[bytes]);
            let two = number(b, 2);
            b.store(Width::Word, buffer, Offset::Words(1), two);
            let requested = number(b, 256 * 1024);
            let moved = b.call_one(blocks.grow.unwrap(), &[buffer, requested]);
            b.call(blocks.release, &[buffer]);
            b.call(blocks.release, &[buffer]);
            b.ret(&[moved]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], 0u8.into());
        assert_eq!(natural::live_objects(&program, &result), Some(0));
    }
}
