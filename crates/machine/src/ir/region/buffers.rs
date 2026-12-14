//! Buffer chunks grow forwards so extending the last reservation keeps its
//! address. A buffer's high-water mark protects older views from writes.

use super::destination::DESCRIPTOR;
use super::{A, CAPACITY, Helper, Library, W};
use crate::ir::block::{Block, BlockKind, Overlap};
use crate::ir::cell::byte_offset;
use crate::ir::{
    Binary, BufferSlice, Builder, Class, DataId, FunctionId, Offset, Program, Relation, ValueId,
    Width,
};

const HEAD: Offset = Offset::Words(1);
const CURSOR: Offset = Offset::Words(2);
const LIMIT: Offset = Offset::Words(3);
const COUNT: Offset = Offset::Words(1);
const NEXT: Offset = Offset::Words(3);
const ROOM: Offset = Offset::Words(2);
const END: Offset = Offset::Words(3);
const SCRATCH: Offset = Offset::Words(4);
const PAYLOAD: u64 = 32;
const PREFIX: u64 = 8;

/// Keep word zero virtual, as for a cell, so a reservation starts at count.
const fn bytes(capacity: u64) -> u64 {
    PAYLOAD - PREFIX + 8 * capacity
}

#[derive(Clone, Copy)]
pub(in crate::ir) struct Buffers {
    grow: FunctionId,
    pub(in crate::ir) empty: DataId,
    pub(in crate::ir) scratch: Option<FunctionId>,
    pub(in crate::ir) reset: FunctionId,
}

impl Buffers {
    pub(super) fn append(p: &mut Program, library: &Library, with_scratch: bool) -> Self {
        let allocate = p.declare("destination.buffer", &[DESCRIPTOR, W], &[A]);
        let chunk = p.declare("destination.buffer.chunk", &[DESCRIPTOR, W], &[A]);
        let grow = p.declare("destination.buffer.grow", &[DESCRIPTOR, A, W, W], &[A, W]);
        let reset = p.declare("destination.buffer.reset", &[DESCRIPTOR], &[]);
        p.mark_cold(chunk);
        p.mark_cold(grow);
        define_chunk(p, chunk, library.require(Helper::Allocate));
        define_allocate(p, allocate, chunk);
        define_grow(p, grow, allocate);
        define_reset(p, reset, library, with_scratch);
        let scratch = with_scratch.then(|| define_scratch(p, allocate));
        let header = [0, u64::MAX, 0, 0];
        let empty = p.intern(
            &header
                .into_iter()
                .flat_map(u64::to_le_bytes)
                .collect::<Vec<_>>(),
        );
        Self {
            grow,
            empty,
            scratch,
            reset,
        }
    }

    pub(in crate::ir) fn field(b: &mut Builder, buffer: ValueId, index: ValueId) -> ValueId {
        element(b, buffer, index)
    }

    pub(in crate::ir) fn append_cell(
        self,
        b: &mut Builder,
        descriptor: ValueId,
        slice: BufferSlice,
        cell: ValueId,
    ) -> [ValueId; 2] {
        let BufferSlice { buffer, start, len } = slice;
        let end = b.binary(Binary::Add, start, len);
        let capacity = capacity(b, buffer);
        let spare = b.compare(Relation::Less, end, capacity);
        let available = b.both(spare, |b| {
            let initialized = b.load(Width::Word, buffer, END);
            b.compare(Relation::Equal, end, initialized)
        });
        let pair = b.if_(
            available,
            &[A, W],
            |b| b.yield_(&[buffer, start]),
            |b| {
                let grown = b.call(self.grow, &[descriptor, buffer, start, len]);
                b.yield_(&grown);
            },
        );
        let [buffer, start] = [pair[0], pair[1]];
        let index = b.binary(Binary::Add, start, len);
        let one = b.constant(W, 1);
        let next = b.binary(Binary::Add, index, one);
        b.store(Width::Word, buffer, END, next);
        let destination = element(b, buffer, index);
        let cell = b.convert(W, cell);
        b.store(Width::Word, destination, Offset::Words(0), cell);
        [buffer, start]
    }
}

pub(super) fn initialize(b: &mut Builder, descriptor: ValueId, zero: ValueId, with_scratch: bool) {
    for field in [HEAD, CURSOR, LIMIT] {
        b.store(Width::Word, descriptor, field, zero);
    }
    if with_scratch {
        b.store(Width::Word, descriptor, SCRATCH, zero);
    }
}

fn define_allocate(p: &mut Program, allocate: FunctionId, chunk: FunctionId) {
    p.define(allocate, |b, args| {
        let [descriptor, bytes] = [args[0], args[1]];
        let cursor = b.load(Width::Word, descriptor, CURSOR);
        let end = b.binary(Binary::Add, cursor, bytes);
        let limit = b.load(Width::Word, descriptor, LIMIT);
        let short = b.compare(Relation::Less, limit, end);
        b.exit_unless(short, |b| {
            b.store(Width::Word, descriptor, CURSOR, end);
            let address = b.convert(A, cursor);
            b.ret(&[address]);
        });
        b.tail_call(chunk, args);
    });
}

fn define_chunk(p: &mut Program, chunk: FunctionId, allocate: FunctionId) {
    p.define(chunk, |b, args| {
        let [descriptor, bytes] = [args[0], args[1]];
        let standard = b.constant(W, CAPACITY);
        let smaller = b.compare(Relation::Less, bytes, standard);
        let smaller = b.convert(Class::fixed(1), smaller);
        let extent = b.select(smaller, standard, bytes);
        let extra = b.constant(W, 8);
        let requested = b.binary(Binary::Add, extent, extra);
        let block = b.call_one(allocate, &[requested]);
        let previous = b.load(Width::Word, descriptor, HEAD);
        b.store(Width::Word, block, NEXT, previous);
        let named = b.convert(W, block);
        b.store(Width::Word, descriptor, HEAD, named);
        let prefix = b.constant(W, 24);
        let first = b.binary(Binary::Add, named, prefix);
        let end = b.binary(Binary::Add, first, extent);
        let next = b.binary(Binary::Add, first, bytes);
        b.store(Width::Word, descriptor, LIMIT, end);
        b.store(Width::Word, descriptor, CURSOR, next);
        let address = b.convert(A, first);
        b.ret(&[address]);
    });
}

fn define_grow(p: &mut Program, grow: FunctionId, allocate: FunctionId) {
    p.define(grow, |b, args| {
        let slice = BufferSlice::new(args[1], args[2], args[3]);
        let descriptor = args[0];
        let capacity = capacity(b, slice.buffer);
        // Known empty buffers can have the shorter scalar header.
        b.when(capacity, |b| {
            try_extend(b, descriptor, slice, capacity);
        });
        copy_buffer(b, descriptor, slice, allocate);
    });
}

fn try_extend(b: &mut Builder, descriptor: ValueId, slice: BufferSlice, capacity: ValueId) {
    let end = b.binary(Binary::Add, slice.start, slice.len);
    let full = b.compare(Relation::Equal, end, capacity);
    b.when(full, |b| {
        let high = b.load(Width::Word, slice.buffer, END);
        let newest = b.compare(Relation::Equal, high, end);
        b.when(newest, |b| extend_at_cursor(b, descriptor, slice, capacity));
    });
}

fn extend_at_cursor(b: &mut Builder, descriptor: ValueId, slice: BufferSlice, capacity: ValueId) {
    let old_end = extent_end(b, slice.buffer, capacity);
    let cursor = b.load(Width::Word, descriptor, CURSOR);
    let latest = b.compare(Relation::Equal, old_end, cursor);
    b.when(latest, |b| {
        let next = capacity_for(b, capacity);
        let new_end = extent_end(b, slice.buffer, next);
        let limit = b.load(Width::Word, descriptor, LIMIT);
        let short = b.compare(Relation::Less, limit, new_end);
        b.exit_unless(short, |b| {
            b.store(Width::Word, descriptor, CURSOR, new_end);
            b.store(Width::Word, slice.buffer, ROOM, next);
            b.ret(&[slice.buffer, slice.start]);
        });
    });
}

fn copy_buffer(b: &mut Builder, descriptor: ValueId, slice: BufferSlice, allocate: FunctionId) {
    let capacity = capacity_for(b, slice.len);
    let bytes = extent(b, capacity);
    let fresh = b.call_one(allocate, &[descriptor, bytes]);
    let marker = b.constant(W, u64::MAX);
    b.store(Width::Word, fresh, COUNT, marker);
    b.store(Width::Word, fresh, ROOM, capacity);
    let zero = b.constant(W, 0);
    let read = element(b, slice.buffer, slice.start);
    let write = element(b, fresh, zero);
    let word = b.constant(W, 8);
    let payload = b.binary(Binary::Mul, slice.len, word);
    b.block(
        Block {
            kind: BlockKind::Copy(Overlap::Disjoint),
            unit: Width::Word,
        },
        &[read, write, payload],
    );
    b.ret(&[fresh, zero]);
}

fn capacity(b: &mut Builder, buffer: ValueId) -> ValueId {
    b.load(Width::Word, buffer, ROOM)
}

fn capacity_for(b: &mut Builder, len: ValueId) -> ValueId {
    // By the target's address limit, a live buffer of words holds less
    // than 2^44 elements. Doubling and the word-to-byte conversion fit.
    let one = b.constant(W, 1);
    let past = b.binary(Binary::Add, len, one);
    let double = b.binary(Binary::Add, past, past);
    let minimum = b.constant(W, 8);
    let small = b.compare(Relation::Less, double, minimum);
    let small = b.convert(Class::fixed(1), small);
    b.select(small, minimum, double)
}

fn extent(b: &mut Builder, capacity: ValueId) -> ValueId {
    let word = b.constant(W, 8);
    let header = b.constant(W, bytes(0));
    let data = b.binary(Binary::Mul, capacity, word);
    b.binary(Binary::Add, header, data)
}

fn extent_end(b: &mut Builder, buffer: ValueId, capacity: ValueId) -> ValueId {
    let bytes = extent(b, capacity);
    let start = b.convert(W, buffer);
    b.binary(Binary::Add, start, bytes)
}

fn element(b: &mut Builder, buffer: ValueId, index: ValueId) -> ValueId {
    let word = b.constant(W, 8);
    let skip = b.binary(Binary::Mul, index, word);
    let header = b.constant(W, PAYLOAD);
    let offset = b.binary(Binary::Add, skip, header);
    byte_offset(b, buffer, offset)
}

fn define_scratch(p: &mut Program, allocate: FunctionId) -> FunctionId {
    let scratch = p.declare("destination.scratch", &[DESCRIPTOR], &[A]);
    p.define(scratch, |b, args| {
        let old = b.load(Width::Word, args[0], SCRATCH);
        b.exit_if(old, |b| {
            let address = b.convert(A, old);
            b.ret(&[address]);
        });
        let bytes = b.constant(W, 48);
        let buffer = b.call_one(allocate, &[args[0], bytes]);
        let marker = b.constant(W, u64::MAX);
        let capacity = b.constant(W, 32);
        b.store(Width::Word, buffer, COUNT, marker);
        b.store(Width::Word, buffer, ROOM, capacity);
        let named = b.convert(W, buffer);
        b.store(Width::Word, args[0], SCRATCH, named);
        b.ret(&[buffer]);
    });
    scratch
}

fn define_reset(p: &mut Program, reset: FunctionId, library: &Library, with_scratch: bool) {
    p.define(reset, |b, args| {
        let first = b.load(Width::Word, args[0], HEAD);
        let zero = b.constant(W, 0);
        initialize(b, args[0], zero, with_scratch);
        b.loop_(&[first], &[], |b, state| {
            b.exit_unless(state[0], |b| b.ret(&[]));
            let block = b.convert(A, state[0]);
            let next = b.load(Width::Word, block, NEXT);
            b.census_free(block);
            b.store(Width::Word, block, COUNT, zero);
            library.resume_at(b, block);
            b.continue_(&[next]);
        });
    });
}
