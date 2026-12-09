//! Buffers share the counted cell runs. A slot reserves its last byte
//! for the next slot's group number. A block starts at its count, and
//! the allocator reads its group in the preceding byte. Larger blocks
//! use the general heap, whose own words precede the buffer.

use super::super::cell::Runs;
use super::super::data_layout::BufferRequests;
use super::super::natural::{Config, Helper, KeptRuns, Library, RunsHeap};
use super::super::{Direction, FunctionId};
use super::BufferClaims;
use super::{
    A, Binary, Builder, Offset, Program, Relation, ValueId, W, Width, byte_offset, number,
};

const GROUPS_PER_DOUBLING: u64 = 4;
const _: () = assert!(GROUPS_PER_DOUBLING.is_power_of_two());
const MOST_RUN: u64 = 8192;
pub(in crate::ir) const POOLED_BYTES: u64 = 128;
const HEAP_WORDS: u64 = 3;
const GROUP_MASK: u64 = 127;
const DESCRIBED: u64 = 128;
pub(super) const WORKSPACE: u64 = 127;

#[derive(Clone, Copy)]
pub(in crate::ir) struct Allocator {
    pub(in crate::ir) allocate: FunctionId,
    pub(in crate::ir) claims: BufferClaims,
    pub(in crate::ir) grow: Option<FunctionId>,
    pub(in crate::ir) size: FunctionId,
}

impl Allocator {
    pub(in crate::ir) fn append(
        program: &mut Program,
        library: &Library,
        config: Config,
        (sweep, start, requests): (Option<FunctionId>, Option<FunctionId>, BufferRequests),
    ) -> Self {
        let word = u64::from(config.word_bits / 8);
        let heap = HeapBlocks {
            word,
            allocate: library.require(Helper::Allocate),
            release: library.release,
        };
        let pool = sweep.map(|sweep| Pool::append(program, config, sweep, heap, requests, start));
        let groups = Groups {
            workspace: word == 8 && requests == BufferRequests::Variable,
            pool,
            heap,
        };
        let size = groups.define_size(program);
        let free = groups.define_free(program);
        let grow = if requests == BufferRequests::Variable {
            library
                .define_extend(program)
                .map(|extend| heap.define_grow(program, extend, size))
        } else {
            None
        };
        Self {
            allocate: groups.define_allocate(program),
            claims: BufferClaims::append(program, library, free),
            grow,
            size,
        }
    }
}

enum Classes {
    One(u64),
    Variable(ClassTable),
}

struct Pool {
    runs: Runs,
    classes: Classes,
}

impl Pool {
    fn append(
        program: &mut Program,
        config: Config,
        sweep: FunctionId,
        heap: HeapBlocks,
        requests: BufferRequests,
        start: Option<FunctionId>,
    ) -> Self {
        let word = heap.word;
        let mut sizes = group_sizes(word);
        let classes = if let BufferRequests::OneSize(bytes) = requests {
            let selected = sizes[sizes.partition_point(|&size| size <= bytes)];
            sizes = vec![selected];
            Classes::One(selected)
        } else {
            Classes::Variable(ClassTable::append(program, &sizes, word))
        };
        let runs_heap = RunsHeap {
            allocate: heap.allocate,
            sweep,
            run: RunsHeap::buffer_count(u64::MAX >> (64 - config.word_bits)),
            most_run: MOST_RUN,
            start,
        };
        let runs = Runs::buffers(program, sizes, config.word_bits, runs_heap);
        let (slots, count, stride) = runs.table();
        program.kept_heap = program
            .kept_heap
            .map(|kept| kept.with_buffer_runs(KeptRuns::new(slots, count, stride)));
        Self { runs, classes }
    }

    fn take(&self, b: &mut Builder<'_>, bytes: ValueId, heap: HeapBlocks) {
        let class = match &self.classes {
            Classes::One(size) => Group {
                index: number(b, 0),
                size: number(b, *size),
            },
            Classes::Variable(table) => {
                let limit = number(b, POOLED_BYTES);
                let fits = b.compare(Relation::Less, bytes, limit);
                b.exit_unless(fits, |b| heap.fresh(b, bytes));
                let one = number(b, 1);
                let needed = b.binary(Binary::Add, bytes, one);
                table.find(b, needed)
            }
        };
        let block = self.runs.take_buffer(b, class.index, class.size);
        let one = number(b, 1);
        let which = b.binary(Binary::Add, class.index, one);
        let at = preceding(b, block);
        b.store(Width::Byte, at, Offset::Bytes(0), which);
        b.ret(&[block]);
    }

    fn slot(&self, b: &mut Builder<'_>, group: ValueId) -> ValueId {
        let one = number(b, 1);
        let index = b.binary(Binary::Sub, group, one);
        self.runs.buffer_slot(b, index)
    }
}

struct Groups {
    pool: Option<Pool>,
    heap: HeapBlocks,
    workspace: bool,
}

impl Groups {
    fn define_allocate(&self, program: &mut Program) -> FunctionId {
        let allocate = program.declare("buffer.allocate", &[W], &[A]);
        program.define(allocate, |b, args| match &self.pool {
            Some(pool) => pool.take(b, args[0], self.heap),
            None => self.heap.fresh(b, args[0]),
        });
        allocate
    }

    fn define_size(&self, program: &mut Program) -> FunctionId {
        let size = program.declare("buffer.size", &[A], &[W]);
        program.define(size, |b, args| {
            let block = args[0];
            let refs = b.load(Width::Bits32, block, Offset::Words(0));
            let constant = number(b, super::count::CONSTANT);
            let fixed = b.compare(Relation::Equal, refs, constant);
            b.exit_if(fixed, |b| {
                let nil = number(b, 0);
                b.ret(&[nil]);
            });
            let Some(pool) = &self.pool else {
                if self.workspace {
                    let group = group(b, block);
                    workspace_size(b, group);
                }
                self.heap.size(b, block);
                return;
            };
            if let Classes::One(bytes) = pool.classes {
                let room = number(b, bytes - 1);
                b.ret(&[room]);
                return;
            }
            let group = group(b, block);
            b.exit_unless(group, |b| self.heap.size(b, block));
            if self.workspace {
                workspace_size(b, group);
            }
            let slot = pool.slot(b, group);
            let physical = Runs::buffer_size(b, slot);
            let one = number(b, 1);
            let bytes = b.binary(Binary::Sub, physical, one);
            b.ret(&[bytes]);
        });
        size
    }

    fn define_free(&self, program: &mut Program) -> FunctionId {
        let free = program.declare("buffer.free", &[A], &[]);
        program.define(free, |b, args| {
            let block = args[0];
            let Some(pool) = &self.pool else {
                if self.workspace {
                    let group = group(b, block);
                    free_workspace(b, block, group);
                }
                self.heap.free(b, block);
                return;
            };
            if let Classes::One(_) = pool.classes {
                let zero = number(b, 0);
                let slot = pool.runs.buffer_slot(b, zero);
                Runs::free_buffer(b, block, slot);
                b.ret(&[]);
                return;
            }
            let group = group(b, block);
            b.exit_unless(group, |b| self.heap.free(b, block));
            if self.workspace {
                free_workspace(b, block, group);
            }
            let slot = pool.slot(b, group);
            Runs::free_buffer(b, block, slot);
            b.ret(&[]);
        });
        free
    }
}

fn workspace_size(b: &mut Builder<'_>, group: ValueId) {
    let workspace = number(b, WORKSPACE);
    let fixed = b.compare(Relation::Equal, group, workspace);
    b.exit_if(fixed, |b| {
        let bytes = number(b, 8 + super::runtime::SMALL_BYTES);
        b.ret(&[bytes]);
    });
}

fn free_workspace(b: &mut Builder<'_>, block: ValueId, group: ValueId) {
    let workspace = number(b, WORKSPACE);
    let fixed = b.compare(Relation::Equal, group, workspace);
    b.exit_if(fixed, |b| {
        let zero = number(b, 0);
        b.store(Width::Bits32, block, Offset::Words(0), zero);
        b.ret(&[]);
    });
}

fn group_sizes(word: u64) -> Vec<u64> {
    let mut sizes = vec![16];
    let mut band = sizes[0];
    while band < POOLED_BYTES {
        let step = (band / GROUPS_PER_DOUBLING).max(word);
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
    release: FunctionId,
}

impl HeapBlocks {
    fn raw(self, b: &mut Builder<'_>, block: ValueId) -> ValueId {
        let at = b.convert(W, block);
        let prefix = number(b, HEAP_WORDS * self.word);
        let raw = b.binary(Binary::Sub, at, prefix);
        b.convert(A, raw)
    }

    fn size(self, b: &mut Builder<'_>, block: ValueId) {
        let raw = self.raw(b, block);
        let physical = b.load(Width::Word, raw, Offset::Words(0));
        let prefix = number(b, HEAP_WORDS * self.word);
        let bytes = b.binary(Binary::Sub, physical, prefix);
        b.ret(&[bytes]);
    }

    fn free(self, b: &mut Builder<'_>, block: ValueId) {
        let raw = self.raw(b, block);
        b.call(self.release, &[raw]);
        b.ret(&[]);
    }

    fn fresh(self, b: &mut Builder<'_>, bytes: ValueId) {
        let raw = b.call_one(self.allocate, &[bytes]);
        let prefix = number(b, HEAP_WORDS * self.word);
        let block = byte_offset(b, raw, prefix);
        let zero = number(b, 0);
        let one = number(b, 1);
        b.store(Width::Word, raw, Offset::Words(2), zero);
        b.store(Width::Bits32, block, Offset::Words(0), one);
        b.ret(&[block]);
    }

    fn define_grow(
        self,
        program: &mut Program,
        extend: FunctionId,
        size: FunctionId,
    ) -> FunctionId {
        let grow = program.declare("buffer.grow", &[A, W], &[W]);
        program.define(grow, |b, args| {
            let (block, needed) = (args[0], args[1]);
            let nil = number(b, 0);
            let refs = b.load(Width::Bits32, block, Offset::Words(0));
            let one = number(b, 1);
            let alone = b.compare(Relation::Equal, refs, one);
            b.exit_unless(alone, |b| b.ret(&[nil]));
            let group = group(b, block);
            b.exit_unless(group, |b| self.extend(b, block, needed, extend));
            let room = b.call_one(size, &[block]);
            let short = b.compare(Relation::Less, room, needed);
            b.exit_if(short, |b| b.ret(&[nil]));
            let named = b.convert(W, block);
            b.ret(&[named]);
        });
        grow
    }

    fn extend(self, b: &mut Builder<'_>, block: ValueId, needed: ValueId, extend: FunctionId) {
        let raw = self.raw(b, block);
        let grown = b.call_one(extend, &[raw, needed]);
        b.exit_if(grown, |b| {
            let prefix = number(b, HEAP_WORDS * self.word);
            let front = b.binary(Binary::Add, grown, prefix);
            b.ret(&[front]);
        });
        b.ret(&[grown]);
    }
}

fn preceding(b: &mut Builder<'_>, block: ValueId) -> ValueId {
    let address = b.convert(W, block);
    let one = number(b, 1);
    let preceding = b.binary(Binary::Sub, address, one);
    b.convert(A, preceding)
}

fn group(b: &mut Builder<'_>, block: ValueId) -> ValueId {
    let at = preceding(b, block);
    let marker = b.load(Width::Byte, at, Offset::Bytes(0));
    let mask = number(b, GROUP_MASK);
    b.binary(Binary::And, marker, mask)
}

pub(super) fn described(b: &mut Builder<'_>, block: ValueId) -> ValueId {
    let at = preceding(b, block);
    let marker = b.load(Width::Byte, at, Offset::Bytes(0));
    let flag = number(b, DESCRIBED);
    b.binary(Binary::And, marker, flag)
}

pub(super) fn describe(b: &mut Builder<'_>, block: ValueId) {
    let at = preceding(b, block);
    let marker = b.load(Width::Byte, at, Offset::Bytes(0));
    let flag = number(b, DESCRIBED);
    let flags = b.binary(Binary::Or, marker, flag);
    b.store(Width::Byte, at, Offset::Bytes(0), flags);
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
        let sweep = program.declare("buffer.sweep", &[], &[W]);
        let mut needs = natural::Needs::default();
        needs.insert(Helper::Allocate);
        let library = natural::append(&mut program, config, needs, None, Some(sweep)).unwrap();
        let blocks = Allocator::append(
            &mut program,
            &library,
            config,
            (Some(sweep), None, BufferRequests::Variable),
        );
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
    fn stores_a_capacity_without_overwriting_the_reference_count() {
        use super::super::{Header, LARGE_CAPACITY};

        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Requested { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let bytes = number(b, 32);
            let buffer = b.call_one(blocks.allocate, &[bytes]);
            let header = Header::StoredScalar(8);
            let mut correct = number(b, 1);
            for (capacity, expected) in [(17, 17), (LARGE_CAPACITY + 6, LARGE_CAPACITY)] {
                let requested = number(b, capacity);
                header.store_capacity(b, buffer, requested, 64);
                let stored = header.load_capacity(b, buffer);
                let expected = number(b, expected);
                let matches = b.compare(Relation::Equal, stored, expected);
                correct = b.binary(Binary::And, correct, matches);
            }
            b.call(blocks.claims.release, &[buffer]);
            b.ret(&[correct]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap(), &[1u8.into()]);
        assert_eq!(natural::live_objects(&program, &result), Some(0));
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
            b.call(blocks.claims.release, &[buffer]);
            let same_group = number(b, 15);
            let reused = b.call_one(blocks.allocate, &[same_group]);
            let original = b.convert(W, buffer);
            let address = b.convert(W, reused);
            let same = b.compare(Relation::Equal, original, address);
            let one = number(b, 1);
            let expected = number(b, 15);
            let correct = b.compare(Relation::Equal, size, expected);
            let both = b.binary(Binary::And, same, correct);
            let larger = number(b, 16);
            let different = b.call_one(blocks.allocate, &[larger]);
            let different_size = b.call_one(blocks.size, &[different]);
            let not_same = b.compare(Relation::Less, size, different_size);
            let both = b.binary(Binary::And, both, not_same);
            b.call(blocks.claims.release, &[different]);
            b.call(blocks.claims.release, &[reused]);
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
            let within = number(b, 15);
            let extend = blocks.grow.unwrap();
            let grown = b.call_one(extend, &[buffer, within]);
            let original = b.convert(W, buffer);
            let same = b.compare(Relation::Equal, original, grown);
            let beyond = number(b, 16);
            let too_large = b.call_one(extend, &[buffer, beyond]);
            b.call(blocks.claims.release, &[buffer]);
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
    fn a_blocks_last_byte_and_free_link_leave_the_next_group_intact() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Requested { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let requested = number(b, 15);
            let first = b.call_one(blocks.allocate, &[requested]);
            let next = b.call_one(blocks.allocate, &[requested]);
            let full = number(b, 255);
            b.store(Width::Byte, first, Offset::Bytes(14), full);
            b.call(blocks.claims.release, &[first]);
            let size = b.call_one(blocks.size, &[next]);
            b.call(blocks.claims.release, &[next]);
            b.ret(&[size]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], 15u8.into());
        assert_eq!(natural::live_objects(&program, &result), Some(0));
    }

    #[test]
    fn the_largest_buffer_count_is_sticky() {
        let Fixture {
            mut program,
            entry,
            blocks,
        } = fixture(Heap::Requested { first_bytes: 65536 });
        program.define(entry, |b, _| {
            let requested = number(b, 15);
            let buffer = b.call_one(blocks.allocate, &[requested]);
            let near = number(b, 0xffff_fffc);
            b.store(Width::Bits32, buffer, Offset::Words(0), near);
            blocks.claims.take(b, buffer);
            blocks.claims.take(b, buffer);
            blocks.claims.give(b, buffer, blocks.claims.release);
            let count = b.load(Width::Bits32, buffer, Offset::Words(0));
            let one = number(b, 1);
            b.store(Width::Bits32, buffer, Offset::Words(0), one);
            b.call(blocks.claims.release, &[buffer]);
            b.ret(&[count]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], 0xffff_fffdu32.into());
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
            b.store(Width::Bits32, buffer, Offset::Words(0), two);
            let requested = number(b, 256 * 1024);
            let moved = b.call_one(blocks.grow.unwrap(), &[buffer, requested]);
            b.call(blocks.claims.release, &[buffer]);
            b.call(blocks.claims.release, &[buffer]);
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
            let requested = number(b, POOLED_BYTES);
            let buffer = b.call_one(blocks.allocate, &[requested]);
            let size = b.call_one(blocks.size, &[buffer]);
            b.call(blocks.claims.release, &[buffer]);
            b.ret(&[size]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap()[0], POOLED_BYTES.into());
        assert_eq!(natural::live_objects(&program, &result), Some(0));
    }
}
