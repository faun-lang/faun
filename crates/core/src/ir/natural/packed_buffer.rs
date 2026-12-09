//! Shared header for Slice buffers in the ordinary 64-bit heap.
//!
//! Arena sizes are aligned. The low bits distinguish compact buffers
//! from old blocks and shared cell headers. A wide mapping keeps its
//! full size immediately before the compact header.

use super::{
    A, Binary, Builder, FunctionId, Offset, ValueId, W, Width, add, address, eq, lt, number, sub,
};

pub(in crate::ir) const COUNT: Offset = Offset::Bytes(4);
pub(in crate::ir) const PLAIN: u64 = 7;
pub(in crate::ir) const DESCRIBED: u64 = 3;
const WORKSPACE: u64 = 5;
const WIDE: u64 = 0xffff_fff8;
const NEAR_WIDE: u64 = 0xffff_f000;
const ONE_CLAIM: u64 = 1 << 32;
const SATURATED: u64 = 0xffff_fffd;

pub(in crate::ir) fn marker(b: &mut Builder<'_>, low: ValueId) -> ValueId {
    let mask = number(b, 7);
    b.binary(Binary::And, low, mask)
}

pub(super) fn is_buffer(b: &mut Builder<'_>, first: ValueId) -> ValueId {
    let marker = marker(b, first);
    let cell = number(b, 1);
    lt(b, cell, marker)
}

pub(super) fn is_arena_buffer(b: &mut Builder<'_>, first: ValueId) -> ValueId {
    let bit = number(b, 2);
    b.binary(Binary::And, first, bit)
}

#[cfg(any(test, feature = "test-support"))]
pub(super) const fn is_packed(first: u64) -> bool {
    first & 7 > 1
}

#[cfg(any(test, feature = "test-support"))]
pub(super) const fn arena_size(first: u64) -> u64 {
    ((first & 0xffff_fff8) + 8) & 0xffff_ffff
}

pub(in crate::ir) fn low(b: &mut Builder<'_>, object: ValueId) -> ValueId {
    b.load(Width::Bits32, object, Offset::Words(0))
}

pub(in crate::ir) fn refs(b: &mut Builder<'_>, object: ValueId) -> ValueId {
    b.load(Width::Bits32, object, COUNT)
}

pub(super) fn size_from(b: &mut Builder<'_>, first: ValueId) -> ValueId {
    let mask = number(b, 0xffff_fff8);
    let base = b.binary(Binary::And, first, mask);
    let word = number(b, 8);
    add(b, base, word)
}

pub(in crate::ir) fn size(b: &mut Builder<'_>, object: ValueId) -> ValueId {
    let low = low(b, object);
    let wide = is_wide(b, low);
    b.if_(
        wide,
        &[W],
        |b| {
            let raw = prefix(b, object);
            let size = b.load(Width::Word, raw, Offset::Words(0));
            b.yield_(&[size]);
        },
        |b| {
            let size = size_from(b, low);
            b.yield_(&[size]);
        },
    )[0]
}

fn is_wide(b: &mut Builder<'_>, low: ValueId) -> ValueId {
    let below = number(b, WIDE - 1);
    lt(b, below, low)
}

fn prefix(b: &mut Builder<'_>, object: ValueId) -> ValueId {
    let at = b.convert(W, object);
    let word = number(b, 8);
    let raw = sub(b, at, word);
    b.convert(A, raw)
}

pub(in crate::ir) fn requested(b: &mut Builder<'_>, bytes: ValueId) -> ValueId {
    let bytes = if crate::ir::data_layout::PACKED_HEAP_GROUPS {
        groups(b, bytes)
    } else {
        bytes
    };
    let below = number(b, NEAR_WIDE - 1);
    let wide = lt(b, below, bytes);
    let scale = number(b, 8);
    let prefix = b.binary(Binary::Mul, wide, scale);
    let total = add(b, bytes, prefix);
    let backing_and_one = number(b, 25);
    let excess = b.binary(Binary::Monus, total, backing_and_one);
    let one = number(b, 1);
    add(b, excess, one)
}

fn groups(b: &mut Builder<'_>, bytes: ValueId) -> ValueId {
    // Through 64 bytes, word alignment already yields the available
    // classes. The next band shares four of the existing free lists.
    let first = number(b, 65);
    let offset = sub(b, bytes, first);
    let count = number(b, 64);
    let in_band = lt(b, offset, count);
    b.if_(
        in_band,
        &[W],
        |b| {
            let round = number(b, 15);
            let up = add(b, bytes, round);
            let mask = number(b, !15);
            let grouped = b.binary(Binary::And, up, mask);
            b.yield_(&[grouped]);
        },
        |b| b.yield_(&[bytes]),
    )[0]
}

pub(in crate::ir) fn initialize(b: &mut Builder<'_>, raw: ValueId, described: bool) -> ValueId {
    let size = b.load(Width::Word, raw, Offset::Words(0));
    let wide = is_wide(b, size);
    let mark = if described { DESCRIBED } else { PLAIN };
    b.if_(
        wide,
        &[A],
        |b| {
            let word = number(b, 8);
            let buffer = address(b, raw, word);
            let first = number(b, ONE_CLAIM | WIDE | mark);
            b.store(Width::Word, buffer, Offset::Words(0), first);
            b.yield_(&[buffer]);
        },
        |b| {
            pack(b, raw, size, mark);
            b.yield_(&[raw]);
        },
    )[0]
}

fn pack(b: &mut Builder<'_>, raw: ValueId, size: ValueId, marker: u64) {
    let marker = number(b, marker);
    write_size(b, raw, size, Some(marker));
}

pub(super) fn write_size(
    b: &mut Builder<'_>,
    block: ValueId,
    bytes: ValueId,
    marker: Option<ValueId>,
) {
    let Some(marker) = marker else {
        b.store(Width::Word, block, Offset::Words(0), bytes);
        return;
    };
    let word = number(b, 8);
    let base = sub(b, bytes, word);
    let held = number(b, ONE_CLAIM);
    let first = b.binary(Binary::Or, base, held);
    let first = b.binary(Binary::Or, first, marker);
    b.store(Width::Word, block, Offset::Words(0), first);
}

pub(in crate::ir) fn workspace(b: &mut Builder<'_>, buffer: ValueId, size: u64) {
    let first = number(b, ONE_CLAIM | (size - 8) | WORKSPACE);
    b.store(Width::Word, buffer, Offset::Words(0), first);
}

pub(in crate::ir) fn described(b: &mut Builder<'_>, buffer: ValueId) -> ValueId {
    let first = low(b, buffer);
    let kind = marker(b, first);
    let described = number(b, DESCRIBED);
    eq(b, kind, described)
}

pub(super) fn retain(b: &mut Builder<'_>, buffer: ValueId, fail: FunctionId) {
    let refs = changing(b, buffer, fail, &[buffer]);
    let one = number(b, 1);
    let more = add(b, refs, one);
    b.store(Width::Bits32, buffer, COUNT, more);
    b.ret(&[buffer]);
}

pub(super) fn release(b: &mut Builder<'_>, buffer: ValueId, fail: FunctionId) -> ValueId {
    let refs = changing(b, buffer, fail, &[]);
    let one = number(b, 1);
    let more = lt(b, one, refs);
    b.exit_if(more, |b| {
        let fewer = sub(b, refs, one);
        b.store(Width::Bits32, buffer, COUNT, fewer);
        b.ret(&[]);
    });
    let low = low(b, buffer);
    let kind = marker(b, low);
    let fixed = number(b, WORKSPACE);
    let workspace = eq(b, kind, fixed);
    b.exit_if(workspace, |b| {
        let zero = number(b, 0);
        b.store(Width::Bits32, buffer, COUNT, zero);
        b.ret(&[]);
    });
    normalize(b, buffer, low)
}

fn changing(b: &mut Builder<'_>, buffer: ValueId, fail: FunctionId, result: &[ValueId]) -> ValueId {
    let refs = refs(b, buffer);
    let zero = number(b, 0);
    let freed = eq(b, refs, zero);
    b.fail_if(freed, fail);
    let saturated = number(b, SATURATED);
    let changes = lt(b, refs, saturated);
    b.exit_unless(changes, |b| b.ret(result));
    refs
}

fn normalize(b: &mut Builder<'_>, buffer: ValueId, low: ValueId) -> ValueId {
    let wide = is_wide(b, low);
    b.if_(
        wide,
        &[A],
        |b| {
            let raw = prefix(b, buffer);
            b.yield_(&[raw]);
        },
        |b| {
            let size = size_from(b, low);
            b.store(Width::Word, buffer, Offset::Words(0), size);
            b.yield_(&[buffer]);
        },
    )[0]
}

pub(super) fn extending(
    b: &mut Builder<'_>,
    buffer: ValueId,
    needed: ValueId,
) -> (ValueId, ValueId) {
    let refs = refs(b, buffer);
    let one = number(b, 1);
    let nil = number(b, 0);
    let alone = eq(b, refs, one);
    b.exit_unless(alone, |b| b.ret(&[nil]));
    let low = low(b, buffer);
    let marker = marker(b, low);
    let fixed = number(b, WORKSPACE);
    let workspace = eq(b, marker, fixed);
    b.exit_if(workspace, |b| b.ret(&[nil]));
    let wide = is_wide(b, low);
    b.exit_if(wide, |b| b.ret(&[nil]));
    // A new wide mapping needs room for a prefix before the buffer.
    let limit = number(b, NEAR_WIDE);
    let fits = lt(b, needed, limit);
    b.exit_unless(fits, |b| b.ret(&[nil]));
    (size_from(b, low), marker)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Program;
    use crate::ir::evaluate;
    use crate::ir::natural::{
        Config, Heap, Helper, Library, ReferenceCounts, SizeWord, WordAccess, append, live_objects,
    };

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

    fn library(program: &mut Program) -> Library {
        let config = Config {
            word_bits: 64,
            heap: Heap::Mapped { first_bytes: 1024 },
            inline_small: true,
            reference_counts: ReferenceCounts::Inline,
            join_routines: true,
            digit_runs: false,
            size_classes: true,
            word_access: WordAccess::Anywhere,
            blocks: crate::ir::block::Native::Nothing,
        };
        append(
            program,
            config,
            [Helper::Allocate].into(),
            Some(SizeWord::with_buffers(None)),
            None,
        )
        .unwrap()
    }

    #[test]
    fn arena_growth_keeps_the_payload_and_checks_ownership() {
        let (mut program, entry) = Program::new("test");
        let library = library(&mut program);
        let grow = library.define_extend(&mut program).unwrap();
        let allocate = library.require(Helper::Allocate);
        program.define(entry, |b, _| {
            let bytes = number(b, 18);
            let requested = requested(b, bytes);
            let raw = b.call_one(allocate, &[requested]);
            let buffer = initialize(b, raw, false);
            let payload = number(b, 4267);
            b.store(Width::Word, buffer, Offset::Words(1), payload);
            let more = number(b, 64);
            let grown = b.call_one(grow, &[buffer, more]);
            let grown = b.convert(A, grown);
            let read = b.load(Width::Word, grown, Offset::Words(1));
            b.call(library.retain, &[grown]);
            let more = number(b, 128);
            let blocked = b.call_one(grow, &[grown, more]);
            b.call(library.release, &[grown]);
            b.call(library.release, &[grown]);
            let status = add(b, read, blocked);
            b.ret(&[status]);
        });
        let result = run(&program, entry);
        assert_eq!(result.returned().unwrap(), &[4267u16.into()]);
        assert_eq!(live_objects(&program, &result), Some(0));
    }

    #[test]
    fn wide_header_reads_the_prefix_size() {
        let (mut program, entry) = Program::new("test");
        let bytes = (1u64 << 32) + 4096;
        let mut storage = [0; 32];
        storage[..8].copy_from_slice(&bytes.to_le_bytes());
        let storage = program.global(&storage);
        program.define(entry, |b, _| {
            let raw = b.address_of(storage);
            let buffer = initialize(b, raw, true);
            let bytes = size(b, buffer);
            b.ret(&[bytes]);
        });
        assert_eq!(run(&program, entry).returned().unwrap(), &[bytes.into()]);
    }
}
