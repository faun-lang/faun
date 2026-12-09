//! Sequence blocks share the run free lists with counted cells. A buffer
//! names its group's size and free list in its legacy allocator word.
//! Larger blocks use the general heap.

use super::super::cell::Runs;
use super::super::natural::{Config, Helper, KeptRuns, Library, RunsHeap, SizeWord};
use super::super::{Direction, FunctionId};
use super::{
    A, Binary, Builder, Offset, Program, Relation, ValueId, W, Width, byte_offset, number,
};

const GROUPS_PER_DOUBLING: u64 = 4;
const _: () = assert!(GROUPS_PER_DOUBLING.is_power_of_two());
const MOST_RUN: u64 = 8192;
// A larger buffer can grow into adjoining free space only in its own extent.
const POOLED_BYTES: u64 = 64;
const HEAP_WORDS: u64 = 3;

#[derive(Clone, Copy)]
pub(in crate::ir) struct Hooks {
    pub sweep: FunctionId,
    pub free: FunctionId,
}

impl Hooks {
    pub(in crate::ir) fn declare(program: &mut Program) -> Self {
        Self {
            sweep: program.declare("buffer.sweep", &[], &[W]),
            free: program.declare("buffer.free", &[A, W], &[]),
        }
    }
}

#[derive(Clone, Copy)]
pub(in crate::ir) struct Allocator {
    pub(in crate::ir) allocate: FunctionId,
    pub(in crate::ir) release: FunctionId,
    pub(in crate::ir) grow: Option<FunctionId>,
    pub(in crate::ir) size: FunctionId,
}

impl Allocator {
    pub(in crate::ir) fn append(
        program: &mut Program,
        library: &Library,
        config: Config,
        hooks: Hooks,
    ) -> Self {
        let word = u64::from(config.word_bits / 8);
        let heap = HeapBlocks {
            word,
            allocate: library.require(Helper::Allocate),
        };
        let groups = Groups::append(program, config, hooks.sweep, heap);
        let size = define_size(program);
        let allocate = groups.define_allocate(program);
        define_free(program, hooks.free);
        let mut allocator = Self {
            allocate,
            release: library.release,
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
    classes: ClassTable,
    heap: HeapBlocks,
}

impl Groups {
    fn append(program: &mut Program, config: Config, sweep: FunctionId, heap: HeapBlocks) -> Self {
        let word = heap.word;
        let sizes = group_sizes(word);
        let classes = ClassTable::append(program, &sizes, word);
        let runs_heap = RunsHeap {
            allocate: heap.allocate,
            sweep,
            run: RunsHeap::buffer_count(u64::MAX >> (64 - config.word_bits)),
            most_run: MOST_RUN,
        };
        let runs = Runs::buffers(program, sizes, config.word_bits, runs_heap);
        let (slots, count, stride) = runs.table();
        program.kept_heap = program
            .kept_heap
            .map(|kept| kept.with_buffer_runs(KeptRuns::new(slots, count, stride)));
        Self {
            runs,
            classes,
            heap,
        }
    }

    fn define_allocate(&self, program: &mut Program) -> FunctionId {
        let allocate = program.declare("buffer.allocate", &[W], &[A]);
        program.define(allocate, |b, args| {
            let heap = self.heap;
            let most = number(b, POOLED_BYTES - HEAP_WORDS * heap.word);
            let direct = b.compare(Relation::Less, most, args[0]);
            b.exit_if(direct, |b| {
                let block = b.call_one(heap.allocate, args);
                b.ret(&[block]);
            });
            let overhead = number(b, HEAP_WORDS * heap.word);
            let needed = b.binary(Binary::Add, args[0], overhead);
            let class = self.classes.find(b, needed);
            let buffer = self.runs.take_buffer(b, class.index, class.size);
            b.ret(&[buffer]);
        });
        allocate
    }
}

fn group_sizes(word: u64) -> Vec<u64> {
    let mut sizes = vec![4u64.max(GROUPS_PER_DOUBLING) * word];
    let mut band = sizes[0];
    while band < POOLED_BYTES {
        let step = band / GROUPS_PER_DOUBLING;
        sizes.extend((1..=band / step).map(|group| band + group * step));
        band *= 2;
    }
    sizes
}

struct ClassTable {
    entries: super::super::DataId,
    word: u64,
}

struct Group {
    index: ValueId,
    size: ValueId,
}

impl ClassTable {
    fn append(program: &mut Program, sizes: &[u64], word: u64) -> Self {
        let entries: Vec<_> = (0..=POOLED_BYTES / word)
            .flat_map(|words| {
                let bytes = words * word;
                let index = sizes.partition_point(|&size| size < bytes);
                [
                    u8::try_from(index).expect("a few groups"),
                    u8::try_from(sizes[index]).expect("a small group"),
                ]
            })
            .collect();
        Self {
            entries: program.intern(&entries),
            word,
        }
    }

    fn find(&self, b: &mut Builder<'_>, needed: ValueId) -> Group {
        let up = number(b, self.word - 1);
        let up = b.binary(Binary::Add, needed, up);
        let shift = u16::try_from(self.word.ilog2() - 1).expect("a word holds at least two bytes");
        let offset = b.shift(W, Direction::Down, up, shift);
        let max = u64::MAX >> (64 - 8 * self.word);
        let even = number(b, max & !1);
        let offset = b.binary(Binary::And, offset, even);
        let base = b.address_of(self.entries);
        let entry = byte_offset(b, base, offset);
        let index = b.load(Width::Byte, entry, Offset::Bytes(0));
        let size = b.load(Width::Byte, entry, Offset::Bytes(1));
        Group { index, size }
    }
}

#[derive(Clone, Copy)]
struct HeapBlocks {
    word: u64,
    allocate: FunctionId,
}

impl HeapBlocks {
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
            let marker = b.load(Width::Word, block, Offset::Words(0));
            let grouped = is_grouped(b, marker);
            b.exit_unless(grouped, |b| {
                let grown = b.call_one(extend, &[block, capacity]);
                b.ret(&[grown]);
            });
            let refs = b.load(Width::Word, block, Offset::Words(1));
            let one = number(b, 1);
            let alone = b.compare(Relation::Equal, refs, one);
            b.exit_unless(alone, |b| b.ret(&[nil]));
            let old = b.call_one(size, &[block]);
            let header = number(b, HEAP_WORDS * self.word);
            let room = b.binary(Binary::Sub, old, header);
            let short = b.compare(Relation::Less, room, capacity);
            b.exit_if(short, |b| b.ret(&[nil]));
            let named = b.convert(W, block);
            b.ret(&[named]);
        });
        grow
    }
}

fn is_grouped(b: &mut Builder<'_>, marker: ValueId) -> ValueId {
    let tag = number(b, SizeWord::BUFFER_TAG);
    b.binary(Binary::And, marker, tag)
}

fn group_slot(b: &mut Builder<'_>, marker: ValueId) -> ValueId {
    let tag = number(b, SizeWord::BUFFER_TAG);
    let address = b.binary(Binary::Sub, marker, tag);
    b.convert(A, address)
}

fn define_free(program: &mut Program, free: FunctionId) {
    program.define(free, |b, args| {
        let slot = group_slot(b, args[1]);
        Runs::free_buffer(b, args[0], slot);
        b.ret(&[]);
    });
}

fn define_size(program: &mut Program) -> FunctionId {
    let size = program.declare("buffer.size", &[A], &[W]);
    program.define(size, |b, args| {
        let marker = b.load(Width::Word, args[0], Offset::Words(0));
        let grouped = is_grouped(b, marker);
        b.exit_unless(grouped, |b| b.ret(&[marker]));
        let slot = group_slot(b, marker);
        let bytes = Runs::buffer_size(b, slot);
        b.ret(&[bytes]);
    });
    size
}

#[cfg(test)]
mod tests {
    use super::super::super::{Class, evaluate, natural};
    use super::*;
    use natural::Heap;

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
        let hooks = Hooks::declare(&mut program);
        let mut needs = natural::Needs::default();
        needs.insert(Helper::Allocate);
        let maintenance = natural::Maintenance {
            sweep: Some(hooks.sweep),
            free_buffer: Some(hooks.free),
        };
        let library = natural::append(&mut program, config, needs, None, maintenance).unwrap();
        let blocks = Allocator::append(&mut program, &library, config, hooks);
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
    fn growth_keeps_the_buffer_only_while_it_fits_the_slot() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Requested { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let small = number(b, 9);
            let buffer = b.call_one(blocks.allocate, &[small]);
            let within = number(b, 16);
            let extend = blocks.grow.unwrap();
            let grown = b.call_one(extend, &[buffer, within]);
            let original = b.convert(W, buffer);
            let same = b.compare(Relation::Equal, original, grown);
            let beyond = number(b, 17);
            let too_large = b.call_one(extend, &[buffer, beyond]);
            b.call(blocks.release, &[buffer]);
            let zero = number(b, 0);
            let refused = b.compare(Relation::Equal, too_large, zero);
            let correct = b.binary(Binary::And, same, refused);
            b.ret(&[correct]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], 1u8.into());
        assert_eq!(natural::live_objects(&program, &result), Some(0));
    }

    #[test]
    fn counts_live_buffers_across_successive_runs() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Requested { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let count = number(b, 60);
            let one = number(b, 1);
            let zero = number(b, 0);
            let size = number(b, 16);
            b.loop_(&[count], &[], |b, left| {
                b.exit_unless(left[0], |b| b.break_(&[]));
                b.call_one(blocks.allocate, &[size]);
                let next = b.binary(Binary::Sub, left[0], one);
                b.continue_(&[next]);
            });
            b.ret(&[zero]);
        });
        let result = run(&program, entry);
        assert_eq!(natural::live_objects(&program, &result), Some(60));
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

    #[test]
    fn a_request_past_the_last_group_uses_the_ordinary_heap_size() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Requested { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let requested = number(b, POOLED_BYTES - 24 + 1);
            let buffer = b.call_one(blocks.allocate, &[requested]);
            let size = b.call_one(blocks.size, &[buffer]);
            b.call(blocks.release, &[buffer]);
            b.ret(&[size]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], (POOLED_BYTES + 8).into());
        assert_eq!(natural::live_objects(&program, &result), Some(0));
    }
}
