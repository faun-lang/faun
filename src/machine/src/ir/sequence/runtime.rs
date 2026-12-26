use crate::ir::block::{Block, BlockKind, Overlap, Placement, is_short};
use crate::ir::natural::WordAccess;
use crate::ir::packing::BUFFER;
use crate::ir::{Class, Direction, Slot};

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

/// The routines that take and release the claims in the elements of one
/// layout.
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

/// The smallest buffer, in bytes, that tries to grow without moving.
///
/// Smaller blocks are seldom the last one in the heap, so the attempt would
/// usually fail. A small block that is freed also goes on the list for its
/// size and is soon reused. Trying it for every buffer cost Goose `respond` 2%
/// more.
const IN_PLACE_BYTES: u64 = 256;

#[derive(Clone, Copy)]
pub(super) struct ElementLayout<'a> {
    pub(super) element: Element<'a>,
    /// `None` if the elements hold no claims.
    pub(super) walkers: Option<Walkers>,
}

/// How many elements a grown buffer holds, and how many it has room for.
#[derive(Clone, Copy)]
struct Room {
    total: ValueId,
    capacity: ValueId,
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

impl Walkers {
    pub(super) fn claim_front(
        self,
        b: &mut Builder<'_>,
        object: ValueId,
        slot: ValueId,
        start: ValueId,
    ) {
        Runtime::claim_slots(b, self, object, Span::new(slot, start), End::First);
    }
}

impl Runtime {
    /// Keep the specialized natural slot check out of line. For managed
    /// elements wider than a slice, too many fields would have to stay
    /// live across the branches and the possible release of a stale slot.
    pub(super) fn inline_push(self, element: Element<'_>) -> bool {
        // Layouts with the same stride and claims share a routine, even
        // when the scalar fields are packed into different units.
        let slice_bytes = 3 * u64::from(self.word_bits() / 8);
        element.claims().next().is_none()
            || (self.inline_small && element.packed.size <= slice_bytes && !naturals_only(element))
    }

    // Returns whether `seq.after` can move a sequence to the front of its own
    // buffer. The routine then has to return the new start as well. Compact
    // targets, and elements without claims, leave the move out and return only
    // the buffer.
    pub(super) const fn slides(self, layout: ElementLayout<'_>) -> bool {
        self.inline_small && layout.walkers.is_some()
    }

    pub(super) const fn word_bits(self) -> u16 {
        self.word_bits
    }

    /// Adds the slots in `span` to the range of slots that hold claims, which
    /// the buffer's header records. Claims already in those slots are
    /// released.
    ///
    /// Slots outside the recorded range hold no claims. A sequence usually
    /// grows at the same end as last time, so `span` directly adjoins that
    /// end of the range. It is then enough to move the end.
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

    /// Allocates a buffer with room for `capacity` elements. Short scalar
    /// buffers can use one of the fixed slots of [`scalar_workspace`].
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

    /// Tries to grow `object` without copying its elements, and if that works,
    /// returns the buffer's address from the routine being built.
    ///
    /// It only tries if the buffer would be large and the sequence starts at
    /// its first element. `extend` succeeds if `object` is unshared and is
    /// either the heap's last block or a mapping of its own. The buffer then
    /// has room for `capacity` elements, and the slots after the sequence are
    /// counted as holding claims.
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

    /// Allocates a buffer for `total` elements and returns it with the
    /// position where the caller must write its `len` elements, which `placed`
    /// decides.
    fn placed(
        self,
        b: &mut Builder<'_>,
        Room { total, capacity }: Room,
        len: ValueId,
        layout: ElementLayout<'_>,
        placed: Placed,
    ) -> [ValueId; 2] {
        let Destination { fresh, capacity } = self.destination(b, capacity, layout);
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

    fn immortal(self, b: &mut Builder<'_>, refs: ValueId) -> ValueId {
        let immortal = number(b, u64::MAX >> (64 - self.word_bits()));
        b.compare(Relation::Equal, refs, immortal)
    }

    /// Allocates the first batch of slots, counting any claims in them.
    pub(super) fn begin(
        self,
        b: &mut Builder<'_>,
        total: ValueId,
        layout: ElementLayout<'_>,
        placed: Placed,
    ) -> [ValueId; 2] {
        let room = Room {
            total,
            capacity: least_room(b, total, layout.element.packed),
        };
        let zero = number(b, 0);
        self.placed(b, room, zero, layout, placed)
    }

    /// A push of a wide record onto an empty slice often starts a short
    /// queue. Leave one spare slot if that saves at least half the payload.
    /// Keep the usual room when copying each record would have to take
    /// several claims. A natural usually fits in its slot without a claim.
    fn start_short_queue(
        self,
        b: &mut Builder<'_>,
        layout: ElementLayout<'_>,
        object: ValueId,
        len: ValueId,
        one: ValueId,
    ) {
        let element = layout.element;
        if !self.inline_small || minimum_capacity(element.packed.size) < 4 {
            return;
        }
        let claims = element
            .claims()
            .filter(|((_, kind), _)| *kind != super::super::packing::NATURAL);
        if claims.count() != 1 {
            return;
        }
        b.exit_unless(len, |b| {
            let room = Room {
                total: one,
                capacity: number(b, 2),
            };
            let [fresh, _] = self.placed(b, room, len, layout, Placed::AtEnd);
            self.claims
                .release_replaced(b, BUFFER, object, element.held.last());
            b.ret(&[fresh]);
        });
    }

    /// Copies the `len` elements from `start` of `object` to a new buffer,
    /// with their claims, and releases `object`.
    ///
    /// The other `total - len` slots are counted as holding claims, so the
    /// caller must write them.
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
        // `object` is released even if `len` is zero, since slots outside the
        // sequence may still hold claims.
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

/// Defines `seq.concat_bytes`, which joins a table of byte slices, each an
/// address and a length.
///
/// The caller keeps the slices alive until the call returns. At least one
/// slice must be nonempty, because the result is always a new buffer.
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
        // This routine is already shared by every concatenation, so it copies
        // here instead of calling another shared routine for each piece.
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

/// Returns the width that loads a scalar of `size` bytes in one instruction.
pub(super) fn scalar_width(size: u64, word_bits: u16) -> Option<Width> {
    match size {
        1 => Some(Width::Byte),
        2 => Some(Width::Bits16),
        4 => Some(Width::Bits32),
        _ if size == u64::from(word_bits / 8) => Some(Width::Word),
        _ => None,
    }
}

/// The direction in which [`copy_run`] reads. It always writes from the first
/// element to the last.
///
/// `Forward` can also move a run towards the front of its own buffer, since
/// each element is read before its slot is overwritten.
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

/// Returns the capacity for a buffer of `total` elements, `len` of them copied
/// from an older buffer. It leaves `len` slots spare.
///
/// A sequence that grows many times is therefore copied a bounded number of
/// times, and one that is written once gets no spare room.
pub(super) fn room_for(
    b: &mut Builder<'_>,
    len: ValueId,
    total: ValueId,
    element: &Packed,
) -> ValueId {
    let room = b.binary(Binary::Add, total, len);
    least_room(b, room, element)
}

/// Returns `capacity`, or the smallest capacity a buffer may have if that is
/// larger.
fn least_room(b: &mut Builder<'_>, capacity: ValueId, element: &Packed) -> ValueId {
    let least = number(b, minimum_capacity(element.size));
    greater(b, capacity, least)
}

fn greater(b: &mut Builder<'_>, left: ValueId, right: ValueId) -> ValueId {
    let less = b.compare(Relation::Less, left, right);
    b.if_(less, &[W], |b| b.yield_(&[right]), |b| b.yield_(&[left]))[0]
}

/// Returns whether `from.reverse().concat(buffer)` can reverse the `from`
/// slice in place.
///
/// There are two cases. If `buffer`'s slice is empty, `from` must be unshared.
/// Otherwise both slices must be in one buffer that nothing else uses, with
/// `from`'s slice directly before the other. An example is
/// `p.keep(n).reverse().concat(p.drop(n))`.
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

/// Defines `seq.small`, which gives short scalar sequences one of a few fixed
/// buffers outside the heap, or a heap block if all of them are in use.
///
/// A slot has the usual buffer header. A count of zero marks it as free. Any
/// other count is an ordinary reference count, so a slot with one claim is
/// written in place.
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
                // Probe from the base. Only a free slot needs its own address.
                let offset = slot * slot_bytes;
                let count = i32::try_from(offset / 8 + 1).expect("small buffer storage");
                let refs = b.load(Width::Word, base, Offset::Words(count));
                let free = b.compare(Relation::Equal, refs, zero);
                b.exit_if(free, |b| {
                    let offset = number(b, offset);
                    let at = byte_offset(b, base, offset);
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

fn allocated_stride(b: &mut Builder<'_>, stride: ValueId) -> ValueId {
    let zero = number(b, 0);
    let none = b.compare(Relation::Equal, stride, zero);
    b.binary(Binary::Add, stride, none)
}

/// The words at the start of a block that the allocator includes itself.
const BLOCK_WORDS: u64 = 3;

/// Returns the size to request from the allocator, which adds its own
/// [`BLOCK_WORDS`] words.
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

/// Allocates an empty buffer with room for `capacity` scalars of `stride`
/// bytes.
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

/// How the runtime copies bytes.
///
/// `Block` writes a block copy where it is needed. `Shared` calls a routine
/// that contains one, `disjoint` or `downward`, except for short copies of a
/// known length. `Routine` calls the loops of `seq.move`, for a target without
/// block copies.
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

/// Defines `name(source, dest, bytes)`, which contains one block copy.
fn define_block_move(program: &mut Program, name: &str, overlap: Overlap) -> FunctionId {
    let id = program.declare(name, &[A, A, W], &[]);
    program.define(id, |b, args| {
        b.block(Block::new(BlockKind::Copy(overlap)), args);
        b.ret(&[]);
    });
    id
}

/// Defines `seq.move(source, dest, bytes)`, which copies whole words and then
/// the remaining bytes.
///
/// If the processor only loads aligned words, a run that isn't aligned is
/// copied byte by byte. A byte slice can start at any address.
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

/// Defines `release`, which releases one claim to a buffer. With the last
/// claim, it first releases the claims in the elements and then the block.
///
/// `elements` lists the kinds of element that such a buffer can hold, and the
/// header says which one it holds if there are several. `scalars` says that
/// some of the buffers hold elements without claims.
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

/// Releases the elements with the routine that matches the buffer's variant.
/// The last kind is not tested, because it is the only one left.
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

/// Defines a routine that returns an unshared buffer with a free slot directly
/// before the sequence.
pub(super) fn define_reserve(
    program: &mut Program,
    id: FunctionId,
    layout: ElementLayout<'_>,
    runtime: Runtime,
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
                // The slot may still hold a claim from a longer sequence that
                // used this buffer before.
                if let Some(walkers) = layout.walkers {
                    let slot = b.binary(Binary::Sub, start, one);
                    if naturals_only(layout.element) {
                        let bits = runtime.word_bits();
                        claim_small_slot(b, walkers, layout.element, object, slot, bits);
                    } else {
                        walkers.claim_front(b, object, slot, start);
                    }
                }
                b.yield_(&[object]);
            },
            |b| {
                runtime.start_short_queue(b, layout, object, len, one);
                let total = b.binary(Binary::Add, len, one);
                let fresh = b.call_one(grow, &[object, start, len, total]);
                b.yield_(&[fresh]);
            },
        );
        b.ret(&result);
    });
}

/// Returns whether all the claims in `element` are to naturals. It is false if
/// the buffer's header has to say which kind of element it holds.
fn naturals_only(element: Element<'_>) -> bool {
    element.held.variant.is_none()
        && element.claims().next().is_some()
        && element
            .claims()
            .all(|((_, kind), _)| kind == super::super::packing::NATURAL)
}

/// Like [`Runtime::claim_slots`] for the one slot before a sequence whose
/// elements only hold claims to naturals.
///
/// If the slot already counts as holding claims, its old element often holds
/// only immediate naturals, which have no claim to release. A push onto a list
/// that was popped before usually finds such a slot, so this case is tested
/// here and avoids a call.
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

/// Returns whether all the naturals in `slot` are immediate.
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

/// Defines `seq.room.n(target, start, len, count)`, which returns an unshared
/// buffer with `count` slots before the sequence. It consumes the claim to
/// `target`.
///
/// The caller must write the new slots, which are counted as holding claims.
/// If `target` is unshared and has the room, it is returned itself, and old
/// claims in those slots are released. Otherwise the elements are copied to
/// the end of a buffer with the capacity that [`room_for`] gives.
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
    // A queue can run out of room at the back while its front holds elements
    // that were already removed. The sequence is moved to the front only if
    // the removed part is at least as long. That pays for the move, and the
    // source and destination can't overlap.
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

/// An empty slice of an immortal buffer has nothing to copy or release.
/// Start it here, skipping both growth helpers. An empty slice of a heap
/// buffer still needs its claim released.
fn begin_if_immortal(
    b: &mut Builder<'_>,
    runtime: Runtime,
    layout: ElementLayout<'_>,
    refs: ValueId,
    len: ValueId,
    count: ValueId,
) {
    let fixed = runtime.immortal(b, refs);
    let zero = number(b, 0);
    let empty = b.compare(Relation::Equal, len, zero);
    let first = b.binary(Binary::And, fixed, empty);
    b.exit_if(first, |b| {
        let fresh = runtime.begin(b, count, layout, Placed::AtStart);
        b.ret(&fresh);
    });
}

/// Defines `seq.after.n(object, start, len, count)`, which returns an unshared
/// buffer with `count` slots after the sequence. It consumes the claim to
/// `object`.
///
/// The caller must write the new slots, which are counted as holding claims.
/// If `object` is unshared and has the room, it is returned itself, and old
/// claims in those slots are released. If the removed elements at its front
/// leave enough room, the sequence is moved there.
///
/// Otherwise the elements are copied to the start of a buffer with the
/// capacity that [`room_for`] gives, so a run of appends copies each element a
/// bounded number of times.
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

        if runtime.slides(layout) {
            begin_if_immortal(b, runtime, layout, refs, len, count);
        }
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

/// Defines a routine that prepares a buffer for replacing the element at
/// `index`. It copies a shared buffer and releases the claims in the old
/// element.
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
                    // A replacement needs no extra slots. For elements with
                    // claims, keep the full length in the header so each
                    // copied claim is released. Small targets share the
                    // append routine to save code.
                    let fresh = if layout.walkers.is_some() && runtime.inline_small {
                        let room = Room {
                            total: len,
                            capacity: least_room(b, len, layout.element.packed),
                        };
                        runtime.grown(
                            b,
                            BufferSlice::new(object, start, len),
                            room,
                            layout,
                            Placed::AtStart,
                        )
                    } else {
                        b.call_one(grow, &[object, start, len, len])
                    };
                    let first = number(b, 0);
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

/// Defines `seq.copy_reversed(last, dest, count, stride)`, which copies
/// `count` elements in reverse order, starting with the one at `last`. The
/// caller has to take the claims for the copies.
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

/// Copies one element of `stride` bytes. An element as wide as a scalar in
/// `strides` is copied by one load and store, and any other by the general
/// copy.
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

/// Tests `stride` against the widest of `widths` first, and falls back to the
/// general copy.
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

/// On 64-bit targets keep just two addresses across calls, saving a
/// register and a multiplication per element. The shorter index loop
/// saves code on small targets and fuel on WebAssembly for short runs.
fn each_claim(
    b: &mut Builder<'_>,
    runtime: Runtime,
    action: ClaimAction,
    layout: Element<'_>,
    base: ValueId,
    Span { from, to }: Span,
) {
    let stride = number(b, layout.form.step(layout.packed));
    let address = |b: &mut Builder<'_>, index| {
        let bytes = b.binary(Binary::Mul, index, stride);
        byte_offset(b, base, bytes)
    };
    let walk = runtime.word_bits() == 64;
    let (first, past) = if walk {
        (address(b, from), address(b, to))
    } else {
        (from, to)
    };
    b.loop_(&[first], &[], |b, state| {
        let at = state[0];
        if walk && matches!(action, ClaimAction::Retain) {
            // The copy starts at zero. Its end can be one past the last byte.
            let done = b.compare(Relation::Equal, at, past);
            b.exit_if(done, |b| b.break_(&[]));
        } else {
            // A range of stale slots can have its ends reversed. Leave
            // the header out of both addresses so neither can wrap.
            let more = b.compare(Relation::Less, at, past);
            b.exit_unless(more, |b| b.break_(&[]));
        }
        let slot = if walk { at } else { address(b, at) };
        claim_element(b, runtime, action, layout, slot);
        let next = if walk {
            byte_offset(b, at, stride)
        } else {
            let one = number(b, 1);
            b.binary(Binary::Add, at, one)
        };
        b.continue_(&[next]);
    });
}

/// A copy starts at its first element. A release starts at the buffer.
fn claim_element(
    b: &mut Builder<'_>,
    runtime: Runtime,
    action: ClaimAction,
    layout: Element<'_>,
    slot: ValueId,
) {
    let element = match action {
        ClaimAction::Release => {
            let bytes = layout.header().words() * u64::from(runtime.word_bits() / 8);
            let header = number(b, bytes);
            byte_offset(b, slot, header)
        }
        ClaimAction::Retain => slot,
    };
    for ((offset, kind), last) in layout.claims() {
        let at = Offset::Bytes(i32::try_from(offset).expect("checked object layout"));
        let value = b.load(Width::Word, element, at);
        match action {
            ClaimAction::Release => runtime.claims.release(b, kind, value, last),
            ClaimAction::Retain => runtime.claims.retain(b, kind, value, last.code),
        }
    }
}

/// The routines that take claims for the elements of one layout. They don't
/// depend on how a claim is released, so all element types with the same
/// layout share them.
#[derive(Clone, Copy)]
pub(super) struct Takers {
    /// `seq.claim.n(dest, count)`.
    claim: FunctionId,
    /// `seq.carry.n(buffer, start, dest, count)`.
    carry: FunctionId,
}

/// Defines the [`Takers`] of `element`'s layout, the `n`th that holds claims.
/// `seq.claim.n(dest, count)` takes every claim in the `count` elements at
/// `dest`.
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
        let span = Span::new(number(b, 0), count);
        each_claim(b, runtime, ClaimAction::Retain, element, dest, span);
        b.ret(&[]);
    });
    define_carry(program, takers);
    takers
}

/// Defines the routines that release the claims in elements of one type, the
/// `n`th that holds any. `seq.give.n(object, from, to)` releases those in the
/// elements `from..to`.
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
    program.define(walkers.give, |b, args| {
        let span = Span::new(args[1], args[2]);
        each_claim(b, runtime, ClaimAction::Release, element, args[0], span);
        b.ret(&[]);
    });
    define_stale(program, walkers);
    walkers
}

/// Defines `seq.carry.n(buffer, start, dest, count)`, which provides the
/// claims for elements that were just copied to `dest`. The caller releases
/// `buffer` afterwards.
///
/// If `buffer` is unshared and only the copied slots hold claims, the copies
/// take these claims over. The buffer's range of claims is then set to empty,
/// so that releasing it leaves the elements alone. Otherwise the routine takes
/// new claims.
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

/// Defines `seq.stale.n(object, from, to)`, the general case of
/// [`Runtime::claim_slots`].
fn define_stale(program: &mut Program, walkers: Walkers) {
    program.define(walkers.stale, |b, args| {
        let (object, from, to) = (args[0], args[1], args[2]);
        let low = b.load(Width::Word, object, Offset::Words(LOW));
        let high = b.load(Width::Word, object, Offset::Words(HIGH));
        // The parts of `from..to` before and after the recorded range hold no
        // claims, so only the rest is released.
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

/// Defines `seq.begin.n(object, total)`, the case of [`define_grow`] for an
/// empty sequence. `object` is often the constant empty list.
///
/// The new buffer is allocated before `object` is released, so that their
/// addresses differ. Callers compare the two addresses to find out whether the
/// sequence moved.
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
        let [fresh, _] = runtime.begin(b, total, layout, placed);
        if layout.walkers.is_some() {
            // Managed queues often start from a shared slice. Keep the
            // inline decrement for claims that are not the last one.
            let last = layout.element.held.last();
            runtime.claims.release_replaced(b, BUFFER, object, last);
        } else {
            // A scalar builder usually starts with the empty constant.
            // An empty slice of a heap buffer must still give up its claim.
            let refs = b.load(Width::Word, object, Offset::Words(1));
            let fixed = runtime.immortal(b, refs);
            b.unless(fixed, |b| {
                b.call(layout.element.held.buffer, &[object]);
            });
        }
        b.ret(&[fresh]);
    });
    id
}

/// Defines `seq.grow.n(object, start, len, total)`, which moves a sequence to
/// a larger buffer, or grows its buffer in place.
///
/// This is a separate routine so that its callers have no values to keep in
/// registers across the calls it makes.
pub(super) fn define_grow(
    program: &mut Program,
    n: usize,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    placed: Placed,
) -> FunctionId {
    let id = program.declare(&format!("seq.grow.{n}"), &[A, W, W, W], &[A]);
    // An empty sequence needs no special case, because a move of zero bytes is
    // valid. Targets with little room for code leave out the faster
    // `seq.begin`.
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
            capacity: room_for(b, sequence.len, args[3], layout.element.packed),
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
