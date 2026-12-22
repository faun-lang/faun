use crate::ir::block::{Block, BlockKind, Overlap, Placement, is_short};
use crate::ir::natural::WordAccess;
use crate::ir::packing::BUFFER;
use crate::ir::{Class, DataId, Direction, Slot};

use super::{
    A, Binary, BufferMove, BufferSlice, Builder, CAPACITY, Claims, Copies, Element, FunctionId,
    HIGH, Header, LOW, Offset, Packed, Placed, Program, Relation, VARIANT, ValueId, W, Width,
    byte_offset, element_at, minimum_capacity, number,
};

#[derive(Clone, Copy)]
pub(super) struct Runtime {
    pub(super) claims: Claims,
    pub(super) block: FunctionId,
    pub(super) allocate: FunctionId,
    pub(super) small: Option<FunctionId>,
    /// `nat.extend(block, cap)`, where the heap grows.
    pub(super) extend: Option<FunctionId>,
    pub(super) moving: Mover,
    pub(super) inline_small: bool,
    pub(super) word_bits: u16,
}

/// The routines that walk the claims the elements of one layout hold.
#[derive(Clone, Copy)]
pub(super) struct Walkers {
    /// `seq.give.n(object, from, to)`.
    pub(super) give: FunctionId,
    /// `seq.claim.n(dest, count)`.
    pub(super) claim: FunctionId,
    /// `seq.carry.n(buffer, start, dest, count)`.
    carry: FunctionId,
    /// `seq.stale.n(object, from, to)`.
    stale: FunctionId,
}

/// Below this, a buffer grows by a copy without asking to grow where it
/// lies: a block this small is seldom the last made, and its size's list
/// takes it back. Asking for every buffer cost Goose `respond` 2% more.
const IN_PLACE_BYTES: u64 = 256;

#[derive(Clone, Copy)]
pub(super) struct ElementLayout<'a> {
    pub(super) element: Element<'a>,
    /// What walks the claims the elements hold, where they hold any.
    pub(super) walkers: Option<Walkers>,
}

/// How many elements a grown buffer holds, and how many it has room for.
#[derive(Clone, Copy)]
pub(super) struct Room {
    pub(super) total: ValueId,
    pub(super) capacity: ValueId,
}

pub(super) struct Destination {
    pub(super) fresh: ValueId,
    pub(super) capacity: ValueId,
}

#[derive(Clone, Copy)]
enum ClaimAction {
    Retain,
    Release,
}

#[derive(Clone, Copy)]
struct ElementCopy {
    source: ValueId,
    destination: ValueId,
    stride: ValueId,
}

#[derive(Clone, Copy)]
struct Exchange {
    low: ValueId,
    high: ValueId,
}

struct Chunk {
    width: Width,
    bytes: u64,
}

#[derive(Clone, Copy)]
struct Span {
    from: ValueId,
    to: ValueId,
}

/// Which end of a sequence grows.
#[derive(Clone, Copy)]
enum End {
    First,
    Last,
}

impl Chunk {
    const fn new(width: Width, bytes: u64) -> Self {
        Self { width, bytes }
    }
}

impl Span {
    const fn new(from: ValueId, to: ValueId) -> Self {
        Self { from, to }
    }
}

impl Runtime {
    // Compact targets omit the queue move and keep the single-result
    // extension helper. Only a moved suffix needs a new start in place.
    pub(super) const fn slides(self, layout: ElementLayout<'_>) -> bool {
        self.inline_small && layout.walkers.is_some()
    }

    pub(super) const fn word_bits(self) -> u16 {
        self.word_bits
    }

    /// Count elements `from` up to `to` of `object` as holding claims from
    /// now on, giving up what any of them held before.
    ///
    /// Slots beside those counted held nothing, so growing a sequence at
    /// the `grown` end it was last grown at, which is nearly every time,
    /// only moves that end.
    fn claim_slots(b: &mut Builder<'_>, walkers: Walkers, object: ValueId, span: Span, grown: End) {
        let (counted, beside, to) = match grown {
            End::Last => (HIGH, span.from, span.to),
            End::First => (LOW, span.to, span.from),
        };
        let end = b.load(Width::Word, object, Offset::Words(counted));
        let adjoining = b.compare(Relation::Equal, beside, end);
        b.if_(
            adjoining,
            &[],
            |b| {
                b.store(Width::Word, object, Offset::Words(counted), to);
                b.yield_(&[]);
            },
            |b| {
                b.call(walkers.stale, &[object, span.from, span.to]);
                b.yield_(&[]);
            },
        );
    }

    /// A buffer of `layout` with room for `capacity` elements. Scalar
    /// layouts can use a fixed slot before asking the arena to grow.
    pub(super) fn destination(
        self,
        b: &mut Builder,
        capacity: ValueId,
        ElementLayout { element, walkers }: ElementLayout<'_>,
    ) -> Destination {
        let Element {
            form,
            packed: element,
            held,
        } = element;
        let stride = number(b, element.size);
        let word_bytes = u64::from(self.word_bits() / 8);
        let header = form.header(element);
        let bytes = buffer_bytes(b, capacity, stride, header, word_bytes);
        let (fresh, capacity) = if let Some(small) = self.small
            && walkers.is_none()
            && header == Header::Scalar
            && matches!(element.size, 1 | 2 | 4 | 8)
        {
            let maximum = number(b, SMALL_BYTES / element.size);
            let result = b.call(small, &[bytes, capacity, maximum]);
            (result[0], result[1])
        } else {
            (b.call_one(self.allocate, &[bytes]), capacity)
        };
        header.store_capacity(b, fresh, capacity, self.word_bits());
        if let Some(variant) = held.variant {
            let variant = number(b, variant);
            b.store(Width::Word, fresh, Offset::Words(VARIANT), variant);
        }
        Destination { fresh, capacity }
    }

    pub(super) fn byte_destination(self, b: &mut Builder<'_>, count: ValueId) -> ValueId {
        let (fresh, capacity) = if let Some(small) = self.small {
            let maximum = number(b, SMALL_BYTES);
            let result = b.call(small, &[count, count, maximum]);
            (result[0], result[1])
        } else {
            (b.call_one(self.allocate, &[count]), count)
        };
        Header::Scalar.store_capacity(b, fresh, capacity, self.word_bits);
        fresh
    }

    /// Make `object` larger without copying its elements, where nothing
    /// else holds it, its sequence starts at its first element, and it is
    /// the heap's last block or a mapping of its own, and return it where it
    /// now lies: with room for `total` elements as a new buffer would have,
    /// and the slots past the sequence counted as holding claims.
    fn grow_in_place(
        self,
        b: &mut Builder<'_>,
        BufferSlice {
            buffer: object,
            start,
            len,
        }: BufferSlice,
        Room { total, capacity }: Room,
        ElementLayout { element, walkers }: ElementLayout<'_>,
        extend: FunctionId,
    ) {
        let header = element.header();
        let element = element.packed;
        let word_bits = self.word_bits();
        let stride = number(b, element.size);
        let bytes = buffer_bytes(b, capacity, stride, header, u64::from(word_bits / 8));
        let fewer = number(b, IN_PLACE_BYTES.div_ceil(element.size.max(1)) - 1);
        let large = b.compare(Relation::Less, fewer, total);
        let first = b.both(large, |b| {
            let zero = number(b, 0);
            b.compare(Relation::Equal, start, zero)
        });
        b.when(first, |b| {
            let grown = b.call_one(extend, &[object, bytes]);
            b.exit_if(grown, |b| {
                let object = b.convert(A, grown);
                header.store_capacity(b, object, capacity, word_bits);
                if let Some(walkers) = walkers {
                    Self::claim_slots(b, walkers, object, Span::new(len, total), End::Last);
                }
                b.ret(&[object]);
            });
        });
    }

    /// A buffer of `layout` with `room` whose sequence of `len` elements,
    /// not yet written, lies where `placed` says, and where that starts.
    pub(super) fn placed(
        self,
        b: &mut Builder<'_>,
        Room { total, capacity }: Room,
        len: ValueId,
        layout: ElementLayout<'_>,
        placed: Placed,
    ) -> [ValueId; 2] {
        let Destination { fresh, capacity } = self.destination(b, capacity, layout);
        // Use the buffer end or element count directly to avoid recomputing the
        // end.
        let (first, at, high) = match placed {
            Placed::AtEnd => {
                let first = b.binary(Binary::Sub, capacity, total);
                (first, b.binary(Binary::Sub, capacity, len), capacity)
            }
            Placed::AtStart => {
                let zero = number(b, 0);
                (zero, zero, total)
            }
        };
        if layout.walkers.is_some() {
            b.store(Width::Word, fresh, Offset::Words(LOW), first);
            b.store(Width::Word, fresh, Offset::Words(HIGH), high);
        }
        [fresh, at]
    }

    /// A buffer of `layout` with room for `total` elements and as many
    /// again, and at least [`MINIMUM_CAPACITY`], holding the `len` elements
    /// from `start` of `object` where `placed` says, with claims to what
    /// they hold; the `total` less `len` beside them are counted as holding
    /// claims and free to write. `object` is given up.
    fn grown(
        self,
        b: &mut Builder<'_>,
        BufferSlice {
            buffer: object,
            start,
            len,
        }: BufferSlice,
        room: Room,
        layout: ElementLayout<'_>,
        placed: Placed,
    ) -> ValueId {
        let [fresh, at] = self.placed(b, room, len, layout, placed);
        let element = layout.element.packed;
        let stride = number(b, element.size);
        // Removed elements may still have claims, even when no live
        // elements remain to copy. Always release the original buffer.
        let header = layout.element.header();
        let from = element_at(b, object, header, stride, start, self.word_bits());
        let to = element_at(b, fresh, header, stride, at, self.word_bits());
        let bytes = b.binary(Binary::Mul, len, stride);
        self.moving
            .copy(b, BufferMove::new(from, bytes, to), Overlap::Disjoint);
        if let Some(walkers) = layout.walkers {
            b.call(walkers.carry, &[object, start, to, len]);
        }
        b.call(layout.element.held.buffer, &[object]);
        fresh
    }
}

/// The caller borrows each (address, length) until all pieces have been
/// copied. At least one piece is nonempty, so the result needs a real buffer.
pub(super) fn define_concat(
    program: &mut Program,
    runtime: Runtime,
    fail: Option<FunctionId>,
    decimal: Option<u64>,
) -> FunctionId {
    let frame = Class::Frame(Slot::Borrowed);
    let params = [frame, W, W];
    let arity = if fail.is_some() { 2 } else { 3 };
    let id = program.declare("seq.concat_bytes", &params[..arity], &[A]);
    program.define(id, |b, args| {
        let (first, bytes) = (args[0], args[1]);
        let word_bytes = u64::from(runtime.word_bits / 8);
        let stride = number(b, 2 * word_bytes);
        let table = Table {
            first,
            bytes,
            stride,
        };
        let total = fail.map_or_else(|| args[2], |fail| concat_length(b, table, fail, decimal));
        let fresh = runtime.byte_destination(b, total);
        let header = number(b, Header::Scalar.words() * word_bytes);
        let start = byte_offset(b, fresh, header);
        let zero = number(b, 0);
        b.loop_(&[first, bytes, start], &[], |b, state| {
            let (piece, left, cursor) = (state[0], state[1], state[2]);
            let len = write_piece(b, runtime.moving, piece, cursor, decimal);
            let left = b.binary(Binary::Sub, left, stride);
            let done = b.compare(Relation::Equal, left, zero);
            b.exit_if(done, |b| b.break_(&[]));
            let piece = b.binary(Binary::Add, piece, stride);
            let cursor = byte_offset(b, cursor, len);
            b.continue_(&[piece, left, cursor]);
        });
        b.ret(&[fresh]);
    });
    id
}

fn write_piece(
    b: &mut Builder<'_>,
    mover: Mover,
    piece: ValueId,
    cursor: ValueId,
    decimal: Option<u64>,
) -> ValueId {
    let data = b.load(Width::Word, piece, Offset::Words(0));
    let raw = b.load(Width::Word, piece, Offset::Words(1));
    let full = unmarked(b, raw, decimal);
    let (cursor, len) = if decimal == Some(super::DECIMAL_FLAGS) {
        write_sign(b, cursor, raw, full)
    } else {
        (cursor, full)
    };
    let copy = |b: &mut Builder<'_>| {
        let address = b.convert(A, data);
        // The writer is itself shared. Emit one native copy here
        // instead of calling another routine for each piece.
        let mover = match mover {
            Mover::Shared { .. } => Mover::Block,
            other => other,
        };
        mover.copy(b, BufferMove::new(address, len, cursor), Overlap::Disjoint);
    };
    if decimal.is_some() {
        let tag = number(b, super::DECIMAL_TAG);
        let borrowed = b.compare(Relation::Less, raw, tag);
        b.if_(
            borrowed,
            &[],
            |b| {
                copy(b);
                b.yield_(&[]);
            },
            |b| {
                write_decimal(b, cursor, len, data);
                b.yield_(&[]);
            },
        );
    } else {
        copy(b);
    }
    full
}

fn write_sign(
    b: &mut Builder<'_>,
    cursor: ValueId,
    raw: ValueId,
    len: ValueId,
) -> (ValueId, ValueId) {
    let shift = b.shift(W, Direction::Down, raw, 62);
    let one = number(b, 1);
    let negative = b.binary(Binary::And, shift, one);
    b.when(negative, |b| {
        let minus = number(b, u64::from(b'-'));
        b.store(Width::Byte, cursor, Offset::Bytes(0), minus);
    });
    (
        byte_offset(b, cursor, negative),
        b.binary(Binary::Sub, len, negative),
    )
}

pub(super) fn write_decimal(b: &mut Builder<'_>, cursor: ValueId, len: ValueId, value: ValueId) {
    let end = byte_offset(b, cursor, len);
    let one = number(b, 1);
    let ten = number(b, 10);
    let zero = number(b, u64::from(b'0'));
    b.loop_(&[end, value], &[], |b, state| {
        let [at, n] = [state[0], state[1]];
        let done = b.compare(Relation::Equal, at, cursor);
        b.exit_if(done, |b| b.break_(&[]));
        let quotient = b.binary_at(W, Binary::Div, n, ten);
        let tens = b.binary(Binary::Mul, quotient, ten);
        let digit = b.binary_at(W, Binary::Sub, n, tens);
        let byte = b.binary(Binary::Add, digit, zero);
        let address = b.convert(W, at);
        let previous = b.binary(Binary::Sub, address, one);
        let previous = b.convert(A, previous);
        b.store(Width::Byte, previous, Offset::Bytes(0), byte);
        let quotient = b.convert(b.class(n), quotient);
        b.continue_(&[previous, quotient]);
    });
}

pub(super) fn unmarked(b: &mut Builder<'_>, len: ValueId, tag: Option<u64>) -> ValueId {
    tag.map_or(len, |tag| {
        let mask = number(b, !tag);
        b.binary(Binary::And, len, mask)
    })
}

struct Table {
    first: ValueId,
    bytes: ValueId,
    stride: ValueId,
}

fn concat_length(
    b: &mut Builder<'_>,
    Table {
        first,
        bytes,
        stride,
    }: Table,
    fail: FunctionId,
    decimal: Option<u64>,
) -> ValueId {
    let zero = number(b, 0);
    b.loop_(&[first, bytes, zero], &[W], |b, state| {
        let (piece, left, total) = (state[0], state[1], state[2]);
        let raw = b.load(Width::Word, piece, Offset::Words(1));
        let len = unmarked(b, raw, decimal);
        let sum = b.binary(Binary::Add, total, len);
        let wrapped = b.compare(Relation::Less, sum, total);
        b.fail_if(wrapped, fail);
        let left = b.binary(Binary::Sub, left, stride);
        let done = b.compare(Relation::Equal, left, zero);
        b.exit_if(done, |b| b.break_(&[sum]));
        let piece = b.binary(Binary::Add, piece, stride);
        b.continue_(&[piece, left, sum]);
    })[0]
}

/// The width a scalar `size` bytes wide is read and written as, where it
/// is one.
pub(super) fn scalar_width(size: u64, word_bits: u16) -> Option<Width> {
    match size {
        1 => Some(Width::Byte),
        2 => Some(Width::Bits16),
        4 => Some(Width::Bits32),
        _ if size == u64::from(word_bits / 8) => Some(Width::Word),
        _ => None,
    }
}

/// Copy `count` elements, each one scalar of `width` and `stride` bytes
/// apart, from `read` to `write`, front to back where they are written:
/// read last first where `backward`, and otherwise in order, which a run
/// moved towards its front within one buffer may be, each read before it
/// is written over.
#[derive(Clone, Copy)]
pub(super) enum CopyOrder {
    Forward,
    Reverse,
}

pub(super) fn copy_run(
    b: &mut Builder<'_>,
    width: Width,
    stride: u64,
    BufferMove {
        from: read,
        count,
        to: write,
    }: BufferMove,
    order: CopyOrder,
) {
    let step = number(b, stride);
    let bytes = b.binary(Binary::Mul, count, step);
    let start = b.convert(W, write);
    let end = b.binary(Binary::Add, start, bytes);
    b.loop_(&[read, write], &[], |b, state| {
        let (from, to) = (b.convert(W, state[0]), b.convert(W, state[1]));
        let done = b.compare(Relation::Equal, to, end);
        b.exit_if(done, |b| b.break_(&[]));
        let value = b.load(width, state[0], Offset::Words(0));
        b.store(width, state[1], Offset::Words(0), value);
        let from = match order {
            CopyOrder::Reverse => b.binary(Binary::Sub, from, step),
            CopyOrder::Forward => b.binary(Binary::Add, from, step),
        };
        let to = b.binary(Binary::Add, to, step);
        let next = [b.convert(A, from), b.convert(A, to)];
        b.continue_(&next);
    });
}

/// Room for `total` elements and as many again, and at least
/// [`MINIMUM_CAPACITY`].
pub(super) fn room_for(b: &mut Builder<'_>, total: ValueId, element: &Packed) -> ValueId {
    let two = number(b, 2);
    let doubled = b.binary(Binary::Mul, total, two);
    least_room(b, doubled, element)
}

/// `capacity`, or what the smallest buffer has room for where that is more.
pub(super) fn least_room(b: &mut Builder<'_>, capacity: ValueId, element: &Packed) -> ValueId {
    let least = number(b, minimum_capacity(element.size));
    greater(b, capacity, least)
}

fn greater(b: &mut Builder<'_>, left: ValueId, right: ValueId) -> ValueId {
    let less = b.compare(Relation::Less, left, right);
    b.if_(less, &[W], |b| b.yield_(&[right]), |b| b.yield_(&[left]))[0]
}

/// Whether `count` elements from `from_start` of `from`, reversed before the
/// `len` from `start` of `buffer`, are turned round where they lie: where
/// the other is empty and nothing else holds `from`, or where they are the
/// very elements in front of the other in the same buffer, which nothing
/// but the two holds, as a list's own front turned round before its rest
/// is: `p.take(n).reverse().concat(p.drop(n))`.
pub(super) fn in_place(
    b: &mut Builder<'_>,
    BufferSlice { buffer, start, len }: BufferSlice,
    BufferSlice {
        buffer: from,
        start: from_start,
        len: count,
    }: BufferSlice,
) -> ValueId {
    let zero = number(b, 0);
    let nothing = b.compare(Relation::Equal, len, zero);
    b.if_(
        nothing,
        &[W],
        |b| {
            let refs = b.load(Width::Word, from, Offset::Words(1));
            let one = number(b, 1);
            let alone = b.compare(Relation::Equal, refs, one);
            b.yield_(&[alone]);
        },
        |b| {
            let (known, other) = (b.convert(W, from), b.convert(W, buffer));
            let same = b.compare(Relation::Equal, known, other);
            let ahead = b.both(same, |b| {
                let past = b.binary(Binary::Add, from_start, count);
                let adjoining = b.compare(Relation::Equal, past, start);
                b.both(adjoining, |b| {
                    let refs = b.load(Width::Word, from, Offset::Words(1));
                    let two = number(b, 2);
                    b.compare(Relation::Equal, refs, two)
                })
            });
            b.yield_(&[ahead]);
        },
    )[0]
}

pub(super) const SMALL_BYTES: u64 = 256;
const SCALAR_BUFFERS: u64 = 3;

/// A bounded alternative to arena growth for short scalar sequences.
/// Slots share the regular buffer header and are outside the heap arena ring. A
/// claim of
/// zero makes a slot available. Every other count has its normal ownership
/// meaning, including in-place writes when only one sequence holds the slot.
pub(super) fn scalar_workspace(p: &mut Program, heap: FunctionId) -> FunctionId {
    let slot_bytes = Header::Scalar.words() * 8 + SMALL_BYTES;
    let data = p.global(&vec![
        0;
        usize::try_from(slot_bytes * SCALAR_BUFFERS)
            .expect("small buffer storage")
    ]);
    let acquire = p.declare("seq.small", &[W, W, W], &[A, W]);
    p.define(acquire, |b, args| {
        let (bytes, capacity, maximum) = (args[0], args[1], args[2]);
        let large = b.compare(Relation::Less, maximum, capacity);
        b.unless(large, |b| {
            let base = b.address_of(data);
            let zero = number(b, 0);
            for slot in 0..SCALAR_BUFFERS {
                let offset = number(b, slot * slot_bytes);
                let at = byte_offset(b, base, offset);
                let refs = b.load(Width::Word, at, Offset::Words(1));
                let free = b.compare(Relation::Equal, refs, zero);
                b.exit_if(free, |b| {
                    let one = number(b, 1);
                    b.store(Width::Word, at, Offset::Words(1), one);
                    b.ret(&[at, maximum]);
                });
            }
        });
        let other = b.call_one(heap, &[bytes]);
        b.ret(&[other, capacity]);
    });
    acquire
}

/// Two independent read destinations let a stream retain a tail from the
/// preceding read. The kernel supplies their zeroed headers and payloads.
pub(in crate::ir) fn input_storage(p: &mut Program, capacity: u64) -> DataId {
    let bytes = (Header::Scalar.words() * 8 + capacity).next_multiple_of(8);
    p.global(&vec![
        0;
        usize::try_from(2 * bytes).expect("bounded input size")
    ])
}

/// A slot is free when its last sequence or slice has released it. Like the
/// scalar workspace, these objects lie outside the heap's scanned arenas.
pub(in crate::ir) fn acquire_input(
    b: &mut Builder<'_>,
    storage: DataId,
    limit: u64,
    fresh: impl FnOnce(&mut Builder) -> ValueId,
) -> ValueId {
    let first = b.address_of(storage);
    let offset = number(b, (Header::Scalar.words() * 8 + limit).next_multiple_of(8));
    let second = byte_offset(b, first, offset);
    let object = |b: &mut Builder, at: ValueId| {
        let one = number(b, 1);
        let capacity = number(b, limit);
        b.store(Width::Word, at, Offset::Words(1), one);
        b.store(Width::Word, at, Offset::Words(CAPACITY), capacity);
        b.yield_(&[at]);
    };
    let zero = number(b, 0);
    let refs = b.load(Width::Word, first, Offset::Words(1));
    let free = b.compare(Relation::Equal, refs, zero);
    b.if_(
        free,
        &[A],
        |b| object(b, first),
        |b| {
            let refs = b.load(Width::Word, second, Offset::Words(1));
            let free = b.compare(Relation::Equal, refs, zero);
            let other = b.if_(
                free,
                &[A],
                |b| object(b, second),
                |b| {
                    let room = fresh(b);
                    b.yield_(&[room]);
                },
            )[0];
            b.yield_(&[other]);
        },
    )[0]
}

fn allocated_stride(b: &mut Builder<'_>, stride: ValueId) -> ValueId {
    let zero = number(b, 0);
    let none = b.compare(Relation::Equal, stride, zero);
    b.binary(Binary::Add, stride, none)
}

/// The words of a block the allocator counts itself.
const BLOCK_WORDS: u64 = 3;

/// The bytes a buffer asks the allocator for: its elements, and what its
/// header has beyond the allocator's own words.
fn buffer_bytes(
    b: &mut Builder,
    capacity: ValueId,
    stride: ValueId,
    header: Header,
    word_bytes: u64,
) -> ValueId {
    let each = allocated_stride(b, stride);
    let elements = b.binary(Binary::Mul, capacity, each);
    let fixed = (header.words() - BLOCK_WORDS) * word_bytes;
    if fixed == 0 {
        return elements;
    }
    let fixed = number(b, fixed);
    b.binary(Binary::Add, elements, fixed)
}

/// Allocate a buffer with room for `capacity` scalars one `stride` apart,
/// holding none of them yet.
pub(in crate::ir) fn allocate(
    b: &mut Builder<'_>,
    allocate: FunctionId,
    stride: ValueId,
    capacity: ValueId,
    word_bytes: u64,
) -> ValueId {
    let bytes = buffer_bytes(b, capacity, stride, Header::Scalar, word_bytes);
    let object = b.call_one(allocate, &[bytes]);
    b.store(Width::Word, object, Offset::Words(CAPACITY), capacity);
    object
}

/// How the runtime copies a run of bytes: a block copy where the target
/// selects one, in place or in a routine of one block copy for each way
/// the runs may lie, and otherwise a call to `seq.move`'s loops.
#[derive(Clone, Copy)]
pub(super) enum Mover {
    Block,
    Shared {
        disjoint: FunctionId,
        downward: FunctionId,
        word_bits: u16,
    },
    Routine(FunctionId),
}

impl Mover {
    pub(super) fn of(program: &mut Program, config: crate::ir::natural::Config) -> Self {
        match config.blocks.moves() {
            Some(Placement::Inline) => Self::Block,
            Some(Placement::Shared) => Self::Shared {
                disjoint: define_block_move(program, "seq.move", Overlap::Disjoint),
                downward: define_block_move(program, "seq.move_down", Overlap::Downward),
                word_bits: config.word_bits,
            },
            None => Self::Routine(define_move(program, config.word_bits, config.word_access)),
        }
    }

    /// Copy the `count` bytes from `from` to `to`.
    pub(super) fn copy(self, b: &mut Builder<'_>, run: BufferMove, overlap: Overlap) {
        let BufferMove { from, count, to } = run;
        let routine = match self {
            Self::Shared { word_bits, .. }
                if b.constant_value(count)
                    .is_some_and(|bytes| is_short(bytes, word_bits)) =>
            {
                None
            }
            Self::Block => None,
            Self::Shared { disjoint, .. } if overlap == Overlap::Disjoint => Some(disjoint),
            Self::Shared { downward, .. } => Some(downward),
            Self::Routine(routine) => Some(routine),
        };
        match routine {
            Some(routine) => {
                b.call(routine, &[from, to, count]);
            }
            None => {
                b.block(Block::new(BlockKind::Copy(overlap)), &[from, to, count]);
            }
        }
    }
}

/// `name(source, dest, bytes)`: one block copy whose runs lie as `overlap`
/// says.
fn define_block_move(program: &mut Program, name: &str, overlap: Overlap) -> FunctionId {
    let id = program.declare(name, &[A, A, W], &[]);
    program.define(id, |b, args| {
        b.block(Block::new(BlockKind::Copy(overlap)), args);
        b.ret(&[]);
    });
    id
}

/// `seq.move(source, dest, bytes)`: copy a run of bytes, a word at a time
/// while a word is left and a byte at a time after. A sequence of bytes can
/// start anywhere, so a processor that loads only aligned words copies one
/// by bytes.
fn define_move(program: &mut Program, word_bits: u16, access: WordAccess) -> FunctionId {
    let word = u64::from(word_bits / 8);
    let id = program.declare("seq.move", &[A, A, W], &[]);
    program.define(id, |b, args| {
        let (source, dest, bytes) = (args[0], args[1], args[2]);
        let zero = number(b, 0);
        let whole = number(b, word);
        let tail = b.binary(Binary::Mod, bytes, whole);
        let words = b.binary(Binary::Sub, bytes, tail);
        let words = match access {
            WordAccess::Anywhere => words,
            WordAccess::Aligned => {
                let aligned = are_aligned(b, [source, dest], word);
                b.if_(aligned, &[W], |b| b.yield_(&[words]), |b| b.yield_(&[zero]))[0]
            }
        };
        let copy = |b: &mut Builder<'_>, Span { from, to }: Span, width, step| {
            b.loop_(&[from], &[], |b, state| {
                let at = state[0];
                let done = b.compare(Relation::Equal, at, to);
                b.exit_if(done, |b| b.break_(&[]));
                let read = byte_offset(b, source, at);
                let value = b.load(width, read, Offset::Words(0));
                let write = byte_offset(b, dest, at);
                b.store(width, write, Offset::Words(0), value);
                let step = number(b, step);
                let next = b.binary(Binary::Add, at, step);
                b.continue_(&[next]);
            });
        };
        copy(b, Span::new(zero, words), Width::Word, word);
        copy(b, Span::new(words, bytes), Width::Byte, 1);
        b.ret(&[]);
    });
    id
}

fn are_aligned(b: &mut Builder<'_>, addresses: [ValueId; 2], word: u64) -> ValueId {
    let [first, second] = addresses.map(|address| b.convert(W, address));
    let either = b.binary(Binary::Or, first, second);
    let mask = number(b, word - 1);
    let past = b.binary(Binary::And, either, mask);
    let zero = number(b, 0);
    b.compare(Relation::Equal, past, zero)
}

/// Define `release`, which gives up a buffer that is one of `elements`,
/// each with what gives up the claims it holds: where this is the last
/// claim, every element the buffer holds claims for, then the block. A
/// buffer that may be one of several says which in its header.
pub(super) fn define_release(
    program: &mut Program,
    runtime: Runtime,
    release: FunctionId,
    (elements, scalars): (&[(Option<u64>, Walkers)], bool),
) {
    program.define(release, |b, args| {
        let object = args[0];
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = number(b, 1);
        let last = b.compare(Relation::Equal, refs, one);
        let give = |b: &mut Builder<'_>| {
            let low = b.load(Width::Word, object, Offset::Words(LOW));
            let high = b.load(Width::Word, object, Offset::Words(HIGH));
            let variant =
                (elements.len() > 1).then(|| b.load(Width::Word, object, Offset::Words(VARIANT)));
            give_one_of(b, elements, variant, &[object, low, high]);
        };
        b.when(last, |b| {
            if scalars {
                let described = Header::is_described(b, object, runtime.word_bits());
                b.when(described, give);
            } else {
                give(b);
            }
        });
        b.call(runtime.block, &[object]);
        b.ret(&[]);
    });
}

/// Call the routine of the first of `elements` whose variant the buffer
/// holds. It holds one of them, so the last is not tested.
fn give_one_of(
    b: &mut Builder<'_>,
    elements: &[(Option<u64>, Walkers)],
    variant: Option<ValueId>,
    args: &[ValueId],
) {
    let Some((&(expected, walkers), rest)) = elements.split_first() else {
        return;
    };
    if rest.is_empty() {
        b.call(walkers.give, args);
        return;
    }
    let read = variant.expect("a buffer of several elements says which");
    let expected = number(b, expected.expect("each of several elements has a variant"));
    let is = b.compare(Relation::Equal, read, expected);
    b.if_(
        is,
        &[],
        |b| {
            b.call(walkers.give, args);
            b.yield_(&[]);
        },
        |b| {
            give_one_of(b, rest, variant, args);
            b.yield_(&[]);
        },
    );
}

/// The returned buffer must be unshared with space before the sequence.
pub(super) fn define_reserve(
    program: &mut Program,
    id: FunctionId,
    layout: ElementLayout<'_>,
    word_bits: u16,
    grow: FunctionId,
) {
    program.define(id, |b, args| {
        let (object, start, len) = (args[0], args[1], args[2]);
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        let both = b.both(alone, |b| {
            let zero = number(b, 0);
            b.compare(Relation::Less, zero, start)
        });
        let result = b.if_(
            both,
            &[A],
            |b| {
                // The unshared buffer can still own a claim left by a longer
                // sequence.
                if let Some(walkers) = layout.walkers {
                    let slot = b.binary(Binary::Sub, start, one);
                    if naturals_only(layout.element) {
                        claim_small_slot(b, walkers, layout.element, object, slot, word_bits);
                    } else {
                        let span = Span::new(slot, start);
                        Runtime::claim_slots(b, walkers, object, span, End::First);
                    }
                }
                b.yield_(&[object]);
            },
            |b| {
                // Copy when the buffer is shared or lacks space at the front.

                let total = b.binary(Binary::Add, len, one);
                let fresh = b.call_one(grow, &[object, start, len, total]);
                b.yield_(&[fresh]);
            },
        );
        b.ret(&result);
    });
}

/// Whether every leaf of `element` holding a claim is a natural, of an
/// element its buffer's family holds alone.
fn naturals_only(element: Element<'_>) -> bool {
    element.held.variant.is_none()
        && element.claims().next().is_some()
        && element
            .claims()
            .all(|((_, kind), _)| kind == super::super::packing::NATURAL)
}

/// Count `slot`, just before a sequence of `element`s whose every claim
/// is a natural, as holding claims, giving up what it held, as
/// [`Runtime::claim_slots`] does. A slot already counted that holds only
/// naturals small enough to hold no claim has nothing to give up, and
/// nearly every push onto a list popped before finds one so, so it is
/// written without walking it.
fn claim_small_slot(
    b: &mut Builder<'_>,
    walkers: Walkers,
    element: Element<'_>,
    object: ValueId,
    slot: ValueId,
    word_bits: u16,
) {
    let one = number(b, 1);
    let beside = b.binary(Binary::Add, slot, one);
    let low = b.load(Width::Word, object, Offset::Words(LOW));
    let adjoining = b.compare(Relation::Equal, beside, low);
    b.if_(
        adjoining,
        &[],
        |b| {
            b.store(Width::Word, object, Offset::Words(LOW), slot);
            b.yield_(&[]);
        },
        |b| {
            let high = b.load(Width::Word, object, Offset::Words(HIGH));
            let past = b.binary(Binary::Sub, slot, low);
            let counted = b.binary(Binary::Sub, high, low);
            let within = b.compare(Relation::Less, past, counted);
            let small = b.both(within, |b| {
                immediate_at(b, element, object, slot, word_bits)
            });
            b.if_(
                small,
                &[],
                |b| b.yield_(&[]),
                |b| {
                    b.call(walkers.stale, &[object, slot, beside]);
                    b.yield_(&[]);
                },
            );
            b.yield_(&[]);
        },
    );
}

/// Whether every natural `slot` of `object` holds is immediate.
fn immediate_at(
    b: &mut Builder<'_>,
    element: Element<'_>,
    object: ValueId,
    slot: ValueId,
    word_bits: u16,
) -> ValueId {
    let place = element.address(b, object, slot, word_bits);
    let mut immediate = number(b, 1);
    for ((offset, _), _) in element.claims() {
        let bytes = number(b, offset);
        let leaf = byte_offset(b, place, bytes);
        let value = b.load(Width::Word, leaf, Offset::Words(0));
        let tag = b.convert(Class::fixed(1), value);
        let zero = number(b, 0);
        let clear = b.compare(Relation::Equal, tag, zero);
        immediate = b.both(immediate, |_| clear);
    }
    immediate
}

pub(super) fn define_copies(program: &mut Program, runtime: Runtime, reversed: &[u64]) -> Copies {
    let copy_reversed = program.declare("seq.copy_reversed", &[A, A, W, W], &[]);
    define_copy_reversed(program, copy_reversed, runtime, reversed);
    let reverse = program.declare("seq.reverse", &[A, W, W], &[]);
    define_reverse(program, reverse, runtime.word_bits());
    Copies {
        copy_reversed,
        reverse,
    }
}

/// `seq.room.n(target, start, len, count)`: a buffer nothing else holds with
/// room for `count` elements of `element` before the sequence of `len` from
/// `start` of `target`, whose claim this takes, and those elements counted
/// as holding claims and free to write.
///
/// One nothing else holds with that room is written in place, giving up
/// whatever claims a longer sequence left there. Otherwise its elements are
/// copied to the end of one with as much room again, and at least
/// [`MINIMUM_CAPACITY`], as a push would.
pub(super) fn define_room(
    program: &mut Program,
    id: FunctionId,
    layout: ElementLayout<'_>,
    grow: FunctionId,
) {
    program.define(id, |b, args| {
        let (target, start, len, count) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = b.load(Width::Word, target, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        b.exit_if(alone, |b| {
            let short = b.compare(Relation::Less, start, count);
            b.exit_unless(short, |b| {
                let first = b.binary(Binary::Sub, start, count);
                if let Some(walkers) = layout.walkers {
                    Runtime::claim_slots(b, walkers, target, Span::new(first, start), End::First);
                }
                b.ret(&[target]);
            });
            b.yield_(&[]);
        });

        let total = b.binary(Binary::Add, len, count);
        let fresh = b.call_one(grow, &[target, start, len, total]);
        b.ret(&[fresh]);
    });
}

fn reuse_front(
    b: &mut Builder,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    slice: BufferSlice,
    count: ValueId,
    end: ValueId,
    capacity: ValueId,
) {
    let BufferSlice {
        buffer: object,
        start,
        len,
    } = slice;
    let header = layout.element.form.header(layout.element.packed);
    // A queue can run out of room at the back while the front
    // holds discarded elements. Move a live suffix only when
    // the discarded prefix is at least as long, paying for the
    // move and keeping source and destination disjoint.
    if runtime.inline_small
        && let Some(walkers) = layout.walkers
    {
        let total = b.binary(Binary::Add, len, count);
        let too_long = b.compare(Relation::Less, capacity, total);
        let overlap = b.compare(Relation::Less, start, len);
        let skip = b.binary(Binary::Or, too_long, overlap);
        b.exit_unless(skip, |b| {
            let zero = number(b, 0);
            let low = b.load(Width::Word, object, Offset::Words(LOW));
            let high = b.load(Width::Word, object, Offset::Words(HIGH));
            let tail = b.compare(Relation::Equal, end, high);
            b.exit_if(tail, |b| {
                let stale = b.compare(Relation::Less, low, start);
                b.when(stale, |b| {
                    b.call(walkers.give, &[object, low, start]);
                });
                let stride = number(b, layout.element.packed.size);
                let from = element_at(b, object, header, stride, start, runtime.word_bits());
                let to = element_at(b, object, header, stride, zero, runtime.word_bits());
                let bytes = b.binary(Binary::Mul, len, stride);
                b.when(len, |b| {
                    runtime
                        .moving
                        .copy(b, BufferMove::new(from, bytes, to), Overlap::Disjoint);
                });
                b.store(Width::Word, object, Offset::Words(LOW), zero);
                b.store(Width::Word, object, Offset::Words(HIGH), total);
                b.ret(&[object, zero]);
            });
            b.yield_(&[]);
        });
    }
}

/// `seq.after.n(object, start, len, count)`: a buffer nothing else holds
/// with room for `count` elements of `element` after the sequence of `len`
/// from `start` of `object`, whose claim this takes, and those elements
/// counted as holding claims and free to write.
///
/// One nothing else holds with that room is written in place, giving up
/// whatever claims a longer sequence left there. Otherwise its elements are
/// moved to the front if a discarded prefix can hold them, or copied
/// to the start of one with as much room again after, and at least
/// [`MINIMUM_CAPACITY`], so a run of appends copies each element a bounded
/// number of times.
pub(super) fn define_after(
    program: &mut Program,
    id: FunctionId,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    grow: FunctionId,
) {
    program.define(id, |b, args| {
        let (object, start, len, count) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let end = b.binary(Binary::Add, start, len);
        let past = b.binary(Binary::Add, end, count);
        b.exit_if(alone, |b| {
            let header = layout.element.form.header(layout.element.packed);
            let capacity = header.capacity(b, object, runtime.word_bits());
            let short = b.compare(Relation::Less, capacity, past);
            b.exit_unless(short, |b| {
                if let Some(walkers) = layout.walkers {
                    Runtime::claim_slots(b, walkers, object, Span::new(end, past), End::Last);
                }
                if runtime.slides(layout) {
                    b.ret(&[object, start]);
                } else {
                    b.ret(&[object]);
                }
            });
            let slice = BufferSlice::new(object, start, len);
            reuse_front(b, layout, runtime, slice, count, end, capacity);
            b.yield_(&[]);
        });

        let total = b.binary(Binary::Add, len, count);
        let fresh = b.call_one(grow, &[object, start, len, total]);
        if runtime.slides(layout) {
            let zero = number(b, 0);
            b.ret(&[fresh, zero]);
        } else {
            b.ret(&[fresh]);
        }
    });
}

/// Copy before replacing an element if another sequence shares the buffer.
pub(super) fn define_own(
    program: &mut Program,
    id: FunctionId,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    grow: FunctionId,
) {
    program.define(id, |b, args| {
        let (object, start, len, index) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let (owned, first) = {
            let result = b.if_(
                alone,
                &[A, W],
                |b| b.yield_(&[object, start]),
                |b| {
                    let fresh = b.call_one(grow, &[object, start, len, len]);
                    let header = layout.element.form.header(layout.element.packed);
                    let capacity = header.capacity(b, fresh, runtime.word_bits());
                    let first = b.binary(Binary::Sub, capacity, len);
                    b.yield_(&[fresh, first]);
                },
            );
            (result[0], result[1])
        };
        if let Some(walkers) = layout.walkers {
            let at = b.binary(Binary::Add, first, index);
            let past = b.binary(Binary::Add, at, one);
            b.call(walkers.give, &[owned, at, past]);
        }
        b.ret(&[owned]);
    });
}

/// `seq.copy_reversed(last, dest, count, stride)`: copy `count` elements
/// `stride` bytes apart ending with the one at `last`, last first. No claim
/// is taken.
fn define_copy_reversed(program: &mut Program, id: FunctionId, runtime: Runtime, strides: &[u64]) {
    program.define(id, |b, args| {
        let (last, dest, count, stride) = (args[0], args[1], args[2], args[3]);
        let zero = number(b, 0);
        b.loop_(&[zero], &[], |b, state| {
            let at = state[0];
            let done = b.compare(Relation::Equal, at, count);
            b.exit_if(done, |b| b.break_(&[]));
            let distance = b.binary(Binary::Mul, at, stride);
            let read = b.convert(W, last);
            let read = b.binary(Binary::Sub, read, distance);
            let read = b.convert(A, read);
            let write = byte_offset(b, dest, distance);
            moved(
                b,
                runtime,
                ElementCopy {
                    source: read,
                    destination: write,
                    stride,
                },
                strides,
            );
            let one = number(b, 1);
            let next = b.binary(Binary::Add, at, one);
            b.continue_(&[next]);
        });
        b.ret(&[]);
    });
}

/// `seq.reverse(first, count, stride)`: turn round, where they lie, the
/// `count` elements `stride` bytes apart from `first`: the first and last
/// exchanged, then the second and the one before the last, until they meet.
/// Nothing is claimed or given up, since every element is still held once.
/// One element of `stride` bytes moved from `read` to `write`: an element
/// one, two, four or a word's bytes wide, of the widths `strides` says
/// elements copied so have, is read and written as one, and any other moved
/// by a call.
fn moved(b: &mut Builder<'_>, runtime: Runtime, copy: ElementCopy, strides: &[u64]) {
    // On a 16-bit target, the call is smaller than the width tests it replaces.
    let widths: Vec<Chunk> = [
        Chunk {
            bytes: 1,
            width: Width::Byte,
        },
        Chunk {
            bytes: 2,
            width: Width::Bits16,
        },
        Chunk {
            bytes: 4,
            width: Width::Bits32,
        },
        Chunk {
            bytes: 8,
            width: Width::Word,
        },
    ]
    .into_iter()
    .filter(|&Chunk { bytes, .. }| {
        runtime.word_bits() >= 32
            && bytes * 8 <= u64::from(runtime.word_bits())
            && strides.contains(&bytes)
    })
    .collect();
    each(b, runtime, copy, &widths);
}

/// `moved` by the first of `widths` from the last, and by a call where
/// none is as wide as an element.
fn each(b: &mut Builder<'_>, runtime: Runtime, copy: ElementCopy, widths: &[Chunk]) {
    let ElementCopy {
        source: read,
        destination: write,
        stride,
    } = copy;
    let Some((&Chunk { bytes, width }, rest)) = widths.split_last() else {
        let run = BufferMove::new(read, stride, write);
        runtime.moving.copy(b, run, Overlap::Disjoint);
        return;
    };
    let wide = number(b, bytes);
    let wide = b.compare(Relation::Equal, stride, wide);
    b.if_(
        wide,
        &[],
        |b| {
            let value = b.load(width, read, Offset::Words(0));
            b.store(width, write, Offset::Words(0), value);
            b.yield_(&[]);
        },
        |b| {
            each(b, runtime, copy, rest);
            b.yield_(&[]);
        },
    );
}

fn define_reverse(program: &mut Program, id: FunctionId, word_bits: u16) {
    let word = u64::from(word_bits / 8);
    program.define(id, |b, args| {
        let (first, count, stride) = (args[0], args[1], args[2]);
        let zero = number(b, 0);
        let empty = b.compare(Relation::Equal, count, zero);
        b.exit_if(empty, |b| b.ret(&[]));
        let one = number(b, 1);
        let before = b.binary(Binary::Sub, count, one);
        let distance = b.binary(Binary::Mul, before, stride);
        let last = byte_offset(b, first, distance);
        let whole = number(b, word);
        let tail = b.binary(Binary::Mod, stride, whole);
        let words = b.binary(Binary::Sub, stride, tail);
        b.loop_(&[first, last], &[], |b, state| {
            let (low, high) = (state[0], state[1]);
            let (low_at, high_at) = (b.convert(W, low), b.convert(W, high));
            let met = b.compare(Relation::Less, low_at, high_at);
            b.exit_unless(met, |b| b.break_(&[]));
            let ends = Exchange { low, high };
            exchange(
                b,
                ends,
                Span::new(zero, words),
                Chunk::new(Width::Word, word),
            );
            exchange(
                b,
                ends,
                Span::new(words, stride),
                Chunk::new(Width::Byte, 1),
            );
            let low_next = b.binary(Binary::Add, low_at, stride);
            let high_next = b.binary(Binary::Sub, high_at, stride);
            let low_next = b.convert(A, low_next);
            let high_next = b.convert(A, high_next);
            b.continue_(&[low_next, high_next]);
        });
        b.ret(&[]);
    });
}

fn exchange(
    b: &mut Builder<'_>,
    Exchange { low, high }: Exchange,
    Span { from, to }: Span,
    Chunk { width, bytes: step }: Chunk,
) {
    b.loop_(&[from], &[], |b, state| {
        let at = state[0];
        let done = b.compare(Relation::Equal, at, to);
        b.exit_if(done, |b| b.break_(&[]));
        let left = byte_offset(b, low, at);
        let right = byte_offset(b, high, at);
        let known = b.load(width, left, Offset::Words(0));
        let other = b.load(width, right, Offset::Words(0));
        b.store(width, left, Offset::Words(0), other);
        b.store(width, right, Offset::Words(0), known);
        let step = number(b, step);
        let next = b.binary(Binary::Add, at, step);
        b.continue_(&[next]);
    });
}

/// Take or give up the claims each element from `from` up to `to` holds,
/// where `place` says each lies: each leaf at its place in the layout, by
/// what gives it up.
fn each_claim(
    b: &mut Builder<'_>,
    claims: Claims,
    action: ClaimAction,
    layout: Element<'_>,
    Span { from, to }: Span,
    place: &dyn Fn(&mut Builder<'_>, ValueId) -> ValueId,
) {
    b.loop_(&[from], &[], |b, state| {
        let at = state[0];
        let more = b.compare(Relation::Less, at, to);
        b.exit_unless(more, |b| b.break_(&[]));
        let element = place(b, at);
        for ((offset, kind), last) in layout.claims() {
            let at = Offset::Bytes(i32::try_from(offset).expect("checked object layout"));
            let value = b.load(Width::Word, element, at);
            match action {
                ClaimAction::Release => claims.release(b, kind, value, last),
                ClaimAction::Retain => claims.retain(b, kind, value, last.code),
            }
        }
        let one = number(b, 1);
        let next = b.binary(Binary::Add, at, one);
        b.continue_(&[next]);
    });
}

/// The routines that take claims to what the elements of one layout hold.
/// They ask nothing of what gives a claim up, so every type of element
/// laid out alike shares them.
#[derive(Clone, Copy)]
pub(super) struct Takers {
    /// `seq.claim.n(dest, count)`.
    claim: FunctionId,
    /// `seq.carry.n(buffer, start, dest, count)`.
    carry: FunctionId,
}

/// Define the routines taking claims to what elements laid out as
/// `element` hold, the `n`th layout to hold any: `seq.claim.n(dest, count)`
/// takes a claim to what each of the `count` elements at `dest` holds.
pub(super) fn define_takers(
    program: &mut Program,
    runtime: Runtime,
    element: Element<'_>,
    n: usize,
) -> Takers {
    let takers = Takers {
        claim: program.declare(&format!("seq.claim.{n}"), &[A, W], &[]),
        carry: program.declare(&format!("seq.carry.{n}"), &[A, W, A, W], &[]),
    };
    program.define(takers.claim, |b, args| {
        let (dest, count) = (args[0], args[1]);
        let stride = number(b, element.form.step(element.packed));
        let span = Span::new(number(b, 0), count);
        let place = |b: &mut Builder<'_>, at| {
            let distance = b.binary(Binary::Mul, at, stride);
            byte_offset(b, dest, distance)
        };
        let action = ClaimAction::Retain;
        each_claim(b, runtime.claims, action, element, span, &place);
        b.ret(&[]);
    });
    define_carry(program, takers);
    takers
}

/// Define the routines that give up what the elements of one type hold,
/// the `n`th to hold any, beside those that take claims to it:
/// `seq.give.n(object, from, to)` gives up what the elements `from` up to
/// `to` of `object` hold.
pub(super) fn define_walkers(
    program: &mut Program,
    runtime: Runtime,
    element: Element<'_>,
    (n, Takers { claim, carry }): (usize, Takers),
) -> Walkers {
    let walkers = Walkers {
        give: program.declare(&format!("seq.give.{n}"), &[A, W, W], &[]),
        claim,
        carry,
        stale: program.declare(&format!("seq.stale.{n}"), &[A, W, W], &[]),
    };
    let word_bits = runtime.word_bits();
    program.define(walkers.give, |b, args| {
        let (object, span) = (args[0], Span::new(args[1], args[2]));
        let stride = number(b, element.form.step(element.packed));
        let place = |b: &mut Builder<'_>, at| {
            element_at(
                b,
                object,
                element.form.header(element.packed),
                stride,
                at,
                word_bits,
            )
        };
        let action = ClaimAction::Release;
        each_claim(b, runtime.claims, action, element, span, &place);
        b.ret(&[]);
    });
    define_stale(program, walkers);
    walkers
}

/// `seq.carry.n(buffer, start, dest, count)`: count the claims of the
/// `count` elements copied to `dest` from `start` of `buffer`, which is
/// about to be given up.
///
/// Where nothing else holds the buffer and it counts no other slot, the
/// elements take their claims with them: the buffer is left counting none,
/// so giving it up gives up no element. Otherwise each copy takes a claim.
fn define_carry(program: &mut Program, takers: Takers) {
    program.define(takers.carry, |b, args| {
        let (buffer, start, dest, count) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        b.exit_if(alone, |b| {
            let low = b.load(Width::Word, buffer, Offset::Words(LOW));
            let first = b.compare(Relation::Equal, low, start);
            b.exit_if(first, |b| {
                let high = b.load(Width::Word, buffer, Offset::Words(HIGH));
                let end = b.binary(Binary::Add, start, count);
                let last = b.compare(Relation::Equal, high, end);
                b.exit_if(last, |b| {
                    b.store(Width::Word, buffer, Offset::Words(HIGH), low);
                    b.ret(&[]);
                });
                b.yield_(&[]);
            });
            b.yield_(&[]);
        });
        b.call(takers.claim, &[dest, count]);
        b.ret(&[]);
    });
}

/// `seq.stale.n(object, from, to)`: count the slots `from` up to `to` of
/// `object` as holding claims, giving up what any of them held before.
fn define_stale(program: &mut Program, walkers: Walkers) {
    program.define(walkers.stale, |b, args| {
        let (object, from, to) = (args[0], args[1], args[2]);
        let low = b.load(Width::Word, object, Offset::Words(LOW));
        let high = b.load(Width::Word, object, Offset::Words(HIGH));
        // How far the slots counted start past the new ones, and end
        // short of them: either is zero where they do not.
        let later = b.binary(Binary::Monus, low, from);
        let shorter = b.binary(Binary::Monus, to, high);
        let stale_from = b.binary(Binary::Add, from, later);
        let stale_to = b.binary(Binary::Sub, to, shorter);
        b.call(walkers.give, &[object, stale_from, stale_to]);
        let low = b.binary(Binary::Sub, low, later);
        let high = b.binary(Binary::Add, high, shorter);
        b.store(Width::Word, object, Offset::Words(LOW), low);
        b.store(Width::Word, object, Offset::Words(HIGH), high);
        b.ret(&[]);
    });
}

/// `seq.begin.n(object, total)`: what [`define_grow`]'s routine answers for
/// a sequence of no elements, whose buffer, often the empty list in the
/// image, is given up. That is only once the new one is allocated: a caller
/// takes the same address for the sequence having stayed where it was.
fn define_begin(
    program: &mut Program,
    name: &str,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    placed: Placed,
) -> FunctionId {
    let id = program.declare(name, &[A, W], &[A]);
    program.define(id, |b, args| {
        let (object, total) = (args[0], args[1]);
        let room = Room {
            total,
            capacity: room_for(b, total, layout.element.packed),
        };
        let none = number(b, 0);
        let [fresh, _] = runtime.placed(b, room, none, layout, placed);
        let last = layout.element.held.last();
        runtime.claims.release_replaced(b, BUFFER, object, last);
        b.ret(&[fresh]);
    });
    id
}

/// `seq.grow.n(object, start, len, total)`: [`Runtime::grown`] for one
/// layout and placement, so that each routine growing a sequence calls for
/// a larger buffer and keeps nothing of its own across the call.
pub(super) fn define_grow(
    program: &mut Program,
    n: usize,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    placed: Placed,
) -> FunctionId {
    let id = program.declare(&format!("seq.grow.{n}"), &[A, W, W, W], &[A]);
    // A zero-byte move is valid. Keep to the one routine on targets with
    // limited code space.
    let begin = runtime
        .inline_small
        .then(|| define_begin(program, &format!("seq.begin.{n}"), layout, runtime, placed));
    program.define(id, |b, args| {
        let sequence = BufferSlice::new(args[0], args[1], args[2]);
        if let Some(begin) = begin {
            b.exit_unless(sequence.len, |b| {
                let fresh = b.call_one(begin, &[sequence.buffer, args[3]]);
                b.ret(&[fresh]);
            });
        }
        let room = Room {
            total: args[3],
            capacity: room_for(b, args[3], layout.element.packed),
        };
        if placed == Placed::AtStart
            && let Some(extend) = runtime.extend
        {
            runtime.grow_in_place(b, sequence, room, layout, extend);
        }
        let fresh = runtime.grown(b, sequence, room, layout, placed);
        b.ret(&[fresh]);
    });
    id
}
