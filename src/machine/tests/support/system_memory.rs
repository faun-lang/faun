//! A program that uses every memory routine. The interpreter and each target
//! that provides them must get the same result.

use super::ir::{Binary, Builder, Class, FunctionId, Offset, Program, Returns, ValueId, Width};

const PAGE: u64 = 4096;
const GROWN: u64 = 1 << 20;
const ADDRESS: Class = Class::Address;
const WORD: Class = Class::Word;

/// The exit status if every routine works as specified.
pub(super) const KEPT_PROMISES: u64 = 9 + 30 + 1 + 16;

struct Mappings {
    map: FunctionId,
    remap: FunctionId,
    unmap: FunctionId,
}

/// Builds a program that returns the sum of [`mapped`] and [`heap`].
pub(super) fn every_memory_routine() -> Program {
    let (mut program, main) = Program::new("main");
    let mappings = Mappings {
        map: program.external("map", &[WORD], Returns::Values(&[ADDRESS])),
        remap: program.external("remap", &[ADDRESS, WORD, WORD], Returns::Values(&[ADDRESS])),
        unmap: program.external("unmap", &[ADDRESS, WORD], Returns::Values(&[])),
    };
    let heap_end = program.external("set_heap_end", &[ADDRESS], Returns::Values(&[ADDRESS]));
    program.define(main, |b, _| {
        let read = [mapped(b, &mappings), heap(b, heap_end)];
        let total = read.into_iter().reduce(|sum, value| add(b, sum, value));
        b.ret(&[total.expect("two sums")]);
    });
    program
}

/// Maps a little over four pages, writes to both ends, and remaps them to one
/// MiB.
///
/// Returns the two numbers read back, 9 and 30, plus the last byte, which must
/// first be zero and then hold the 1 written to it.
fn mapped(b: &mut Builder<'_>, mappings: &Mappings) -> ValueId {
    let bytes = b.constant(WORD, 4 * PAGE + 1);
    let mapped = b.call_one(mappings.map, &[bytes]);
    let nine = b.constant(WORD, 9);
    let thirty = b.constant(WORD, 30);
    let last = offset(4 * PAGE);
    b.store(Width::Byte, mapped, last, nine);
    b.store(Width::Word, mapped, Offset::Bytes(8), thirty);
    let grown = b.constant(WORD, GROWN);
    let moved = b.call_one(mappings.remap, &[mapped, bytes, grown]);
    let end = offset(GROWN - 1);
    let kept_byte = byte(b, moved, last);
    let kept_word = b.load(Width::Word, moved, Offset::Bytes(8));
    let fresh = byte(b, moved, end);
    let one = b.constant(WORD, 1);
    b.store(Width::Byte, moved, end, one);
    let written = byte(b, moved, end);
    b.call(mappings.unmap, &[moved, grown]);
    [kept_word, fresh, written]
        .into_iter()
        .fold(kept_byte, |sum, value| add(b, sum, value))
}

/// Moves the heap's end up by sixteen pages, uses the last byte, and moves the
/// end back.
///
/// Returns the number of pages added, which must be 16, plus the last byte
/// before it was written and the distance from the old end, which must both be
/// zero.
fn heap(b: &mut Builder<'_>, heap_end: FunctionId) -> ValueId {
    let zero = b.constant(WORD, 0);
    let asked = b.convert(ADDRESS, zero);
    let start = b.call_one(heap_end, &[asked]);
    let start_word = b.convert(WORD, start);
    let more = b.constant(WORD, 16 * PAGE);
    let wanted = add(b, start_word, more);
    let wanted = b.convert(ADDRESS, wanted);
    let end_now = b.call_one(heap_end, &[wanted]);
    let top = offset(16 * PAGE - 1);
    let fresh = byte(b, start, top);
    let one = b.constant(WORD, 1);
    b.store(Width::Byte, start, top, one);
    let back = b.call_one(heap_end, &[start]);
    let grew = difference(b, end_now, start_word);
    let page_bits = b.constant(WORD, 12);
    let pages = b.binary(Binary::ShiftDown, grew, page_bits);
    let shrank = difference(b, back, start_word);
    let sum = add(b, pages, fresh);
    add(b, sum, shrank)
}

fn offset(bytes: u64) -> Offset {
    Offset::Bytes(i32::try_from(bytes).expect("a small offset"))
}

fn byte(b: &mut Builder<'_>, at: ValueId, offset: Offset) -> ValueId {
    let read = b.load(Width::Byte, at, offset);
    b.convert(WORD, read)
}

fn add(b: &mut Builder<'_>, left: ValueId, right: ValueId) -> ValueId {
    b.binary(Binary::Add, left, right)
}

fn difference(b: &mut Builder<'_>, address: ValueId, from: ValueId) -> ValueId {
    let at = b.convert(WORD, address);
    b.binary(Binary::Sub, at, from)
}
