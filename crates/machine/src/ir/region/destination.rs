//! A caller's chunk list. A node gives its counted fields to the chunk.
//! In the old count word it keeps the extent and three bits of address tag,
//! so reset can walk the nodes without following any pointers into them.

use super::buffers::{self, Buffers};
use super::{A, CAPACITY, CHUNK_WORDS, Forest, Helper, Library, W, request_chunk};
use crate::ir::cell::byte_offset;
use crate::ir::{
    Alignment, Binary, Builder, FunctionId, Offset, Program, Relation, ValueId, Width,
};

pub(super) const DESCRIPTOR: crate::ir::Class = crate::ir::Class::Frame(crate::ir::Slot::Borrowed);
const COUNT: Offset = Offset::Words(1);
const HEAD: Offset = Offset::Words(0);
// With an eight-byte virtual prefix the biased head points at the link.
const ROOM: Offset = Offset::Bytes(-8);
const NEXT: Offset = Offset::Bytes(0);
const BIAS: u64 = (CHUNK_WORDS - 1) * 8;

#[derive(Clone, Copy)]
pub(in crate::ir) struct Destination {
    pub(in crate::ir) allocate: FunctionId,
    pub(in crate::ir) reset: FunctionId,
    pub(in crate::ir) buffers: Option<Buffers>,
}

impl Destination {
    pub(in crate::ir) fn append(
        p: &mut Program,
        library: &Library,
        finalize: FunctionId,
        forest: &Forest,
    ) -> Self {
        let allocate = p.declare("destination.bump", &[DESCRIPTOR, W], &[A]);
        let grow = p.declare("destination.grow", &[DESCRIPTOR, W], &[A]);
        let reset = p.declare("destination.reset", &[DESCRIPTOR], &[]);
        p.mark_cold(grow);
        define_grow(p, grow, library.require(Helper::Allocate));
        define_bump(p, allocate, grow);
        let buffers = forest
            .regional_buffers
            .then(|| Buffers::append(p, library, !forest.scratch.starts.is_empty()));
        define_reset(p, reset, library, finalize, buffers);
        Self {
            allocate,
            reset,
            buffers,
        }
    }

    pub(in crate::ir) fn open(self, b: &mut Builder) -> ValueId {
        let bytes = self
            .buffers
            .map_or(8, |buffers| if buffers.scratch.is_some() { 40 } else { 32 });
        let at = b.frame(bytes, Alignment::new(8).expect("a word alignment"));
        let zero = b.constant(W, 0);
        b.store(Width::Word, at, HEAD, zero);
        if let Some(buffers) = self.buffers {
            buffers::initialize(b, at, zero, buffers.scratch.is_some());
        }
        at
    }
}

fn define_bump(p: &mut Program, allocate: FunctionId, grow: FunctionId) {
    p.define(allocate, |b, args| {
        let current = b.load(Width::Word, args[0], HEAD);
        b.when(current, |b| {
            let head = b.convert(A, current);
            let room = b.load(Width::Word, head, ROOM);
            let short = b.compare(Relation::Less, room, args[1]);
            b.exit_unless(short, |b| reserve(b, head, room, args[1]));
        });
        b.tail_call(grow, args);
    });
}

fn define_grow(p: &mut Program, grow: FunctionId, request: FunctionId) {
    p.define(grow, |b, args| {
        let block = request_chunk(b, request, 8);
        let bias = b.constant(W, BIAS);
        let head = byte_offset(b, block, bias);
        let previous = b.load(Width::Word, args[0], HEAD);
        b.store(Width::Word, head, NEXT, previous);
        let word = b.convert(W, head);
        b.store(Width::Word, args[0], HEAD, word);
        let room = b.constant(W, CAPACITY);
        reserve(b, head, room, args[1]);
    });
}

fn reserve(b: &mut Builder, head: ValueId, room: ValueId, bytes: ValueId) {
    let left = b.binary(Binary::Sub, room, bytes);
    b.store(Width::Word, head, ROOM, left);
    let node = byte_offset(b, head, left);
    b.ret(&[node]);
}

fn define_reset(
    p: &mut Program,
    reset: FunctionId,
    library: &Library,
    finalize: FunctionId,
    buffers: Option<Buffers>,
) {
    p.define(reset, |b, args| {
        if let Some(buffers) = buffers {
            b.call(buffers.reset, args);
        }
        let first = b.load(Width::Word, args[0], HEAD);
        let zero = b.constant(W, 0);
        b.store(Width::Word, args[0], HEAD, zero);
        b.loop_(&[first], &[], |b, state| {
            b.exit_unless(state[0], |b| b.ret(&[]));
            let head = b.convert(A, state[0]);
            let next = b.load(Width::Word, head, NEXT);
            finish_nodes(b, state[0], head, finalize);
            let bias = b.constant(W, BIAS);
            let block = b.binary(Binary::Sub, state[0], bias);
            let block = b.convert(A, block);
            b.census_free(block);
            b.store(Width::Word, block, COUNT, zero);
            library.resume_at(b, block);
            b.continue_(&[next]);
        });
    });
}

fn finish_nodes(b: &mut Builder, named: ValueId, head: ValueId, finalize: FunctionId) {
    let room = b.load(Width::Word, head, ROOM);
    let first = b.binary(Binary::Add, named, room);
    let capacity = b.constant(W, CAPACITY);
    let end = b.binary(Binary::Add, named, capacity);
    b.loop_(&[first], &[], |b, state| {
        let at = state[0];
        let last = b.compare(Relation::Equal, at, end);
        b.exit_if(last, |b| b.break_(&[]));
        let node = b.convert(A, at);
        let metadata = b.load(Width::Word, node, COUNT);
        let mask = b.constant(W, 7);
        let code = b.binary(Binary::And, metadata, mask);
        let tagged = b.binary(Binary::Or, at, code);
        let tagged = b.convert(A, tagged);
        b.call(finalize, &[tagged]);
        let bytes = b.binary(Binary::Xor, metadata, code);
        let next = b.binary(Binary::Add, at, bytes);
        b.continue_(&[next]);
    });
}
