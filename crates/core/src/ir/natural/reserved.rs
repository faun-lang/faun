//! The heap's memory, one run of addresses reserved ahead.
//!
//! The first growth reserves [`RESERVED_BYTES`] of addresses, and each growth
//! commits the pages it needs at the end of what is committed, so the heap
//! stays one run however large it grows. Where the system will not reserve
//! that much, as under an address-space limit, the heap's end moves instead.
//! Why: `notes/machine/system-memory.md`.

use super::{
    A, Binary, Builder, DataId, FunctionId, Program, ValueId, W, Width, add, declare, eq, lt,
    number, sub,
};
use crate::ir::{Offset, Returns};

/// The addresses reserved: far more than a machine holds, a sliver of what a
/// process may address, and no more than Valgrind lets a program reserve.
const RESERVED_BYTES: u64 = 32 << 30;
/// Commits are whole pages of this many bytes, or of a system's larger ones.
const PAGE: u64 = 4096;

/// The words of the reservation's state in the globals: where the heap
/// ends, and where the reservation ends, or zero where the heap moves its
/// end. The pages up to the first page boundary at or past the heap's end
/// are committed.
const TOP: i32 = 0;
const LIMIT: i32 = 1;

#[derive(Clone, Copy, Debug)]
pub(super) struct Reserved {
    /// `nat.more(bytes)`: `bytes` more at the end of the heap, or the
    /// system's failure.
    more: FunctionId,
}

impl Reserved {
    pub(super) fn append(p: &mut Program, word: usize, max: u64) -> Self {
        let padding = p.globals().len().next_multiple_of(word) - p.globals().len();
        if padding != 0 {
            p.global(&vec![0; padding]);
        }
        let system = System {
            reserve: p.external("reserve", &[W], Returns::Values(&[A])),
            commit: p.external("commit", &[A, W], Returns::Values(&[W])),
            heap_end: p.external("set_heap_end", &[A], Returns::Values(&[A])),
            state: p.global(&vec![0; 2 * word]),
            max,
        };
        let more = declare(p, "nat.more", &[W], &[A]);
        p.define(more, |b, args| {
            let bytes = args[0];
            let top = system.load(b, TOP);
            let nil = number(b, 0);
            let first = eq(b, top, nil);
            b.when(first, |b| system.start(b));
            let top = system.load(b, TOP);
            let end = add(b, top, bytes);
            let limit = system.load(b, LIMIT);
            let unreserved = eq(b, limit, nil);
            b.if_(
                unreserved,
                &[],
                |b| {
                    system.move_end(b, end);
                    b.yield_(&[]);
                },
                |b| {
                    system.commit(b, top, end, limit);
                    b.yield_(&[]);
                },
            );
            system.store(b, TOP, end);
            let at = b.convert(A, top);
            b.ret(&[at]);
        });
        Self { more }
    }

    /// `bytes` more at the end of the heap, or the system's failure, as
    /// `grow` returns it.
    pub(super) fn more(self, b: &mut Builder<'_>, bytes: ValueId) -> ValueId {
        b.call_one(self.more, &[bytes])
    }
}

#[derive(Clone, Copy)]
struct System {
    reserve: FunctionId,
    commit: FunctionId,
    heap_end: FunctionId,
    state: DataId,
    /// The greatest word, near which the system's failures lie.
    max: u64,
}

impl System {
    /// Reserve the heap's addresses, or where none are given, start it at
    /// the heap's end.
    fn start(self, b: &mut Builder<'_>) {
        let reserved = number(b, RESERVED_BYTES);
        let at = b.call_one(self.reserve, &[reserved]);
        let last = number(b, self.max - RESERVED_BYTES);
        let start = b.convert(W, at);
        let failed = lt(b, last, start);
        let start = b.if_(
            failed,
            &[W],
            |b| {
                let nil = number(b, 0);
                let ask = b.convert(A, nil);
                let end = b.call_one(self.heap_end, &[ask]);
                let end = b.convert(W, end);
                b.yield_(&[end]);
            },
            |b| {
                let limit = add(b, start, reserved);
                self.store(b, LIMIT, limit);
                b.yield_(&[start]);
            },
        )[0];
        self.store(b, TOP, start);
    }

    /// Move the heap's end to `end`, or return the system's failure.
    fn move_end(self, b: &mut Builder<'_>, end: ValueId) {
        let wanted = b.convert(A, end);
        let now = b.call_one(self.heap_end, &[wanted]);
        let now = b.convert(W, now);
        let reached = eq(b, now, end);
        b.exit_unless(reached, |b| self.fail(b));
    }

    /// Commit the pages a heap grown from `top` to `end` needs, within a
    /// reservation ending at `limit`, or return the system's failure.
    fn commit(self, b: &mut Builder<'_>, top: ValueId, end: ValueId, limit: ValueId) {
        let past = lt(b, limit, end);
        b.exit_if(past, |b| self.fail(b));
        let committed = whole_pages(b, top);
        let upto = whole_pages(b, end);
        let short = lt(b, committed, upto);
        b.when(short, |b| {
            let pages = sub(b, upto, committed);
            let from = b.convert(A, committed);
            let refused = b.call_one(self.commit, &[from, pages]);
            b.exit_if(refused, |b| self.fail(b));
        });
    }

    /// Return an address no block fits above.
    fn fail(self, b: &mut Builder<'_>) {
        let none = b.constant(A, self.max);
        b.ret(&[none]);
    }

    fn load(self, b: &mut Builder<'_>, at: i32) -> ValueId {
        let state = b.address_of(self.state);
        b.load(Width::Word, state, Offset::Words(at))
    }

    fn store(self, b: &mut Builder<'_>, at: i32, value: ValueId) {
        let state = b.address_of(self.state);
        b.store(Width::Word, state, Offset::Words(at), value);
    }
}

/// `bytes` rounded up to whole pages: where the committed pages end, for
/// a heap whose last byte in use is `bytes` from address zero.
fn whole_pages(b: &mut Builder<'_>, bytes: ValueId) -> ValueId {
    let less = number(b, PAGE - 1);
    let up = add(b, bytes, less);
    let whole = number(b, !(PAGE - 1));
    b.binary(Binary::And, up, whole)
}
