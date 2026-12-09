use crate::ir::DataId;
use crate::ir::block::{Block, BlockKind, Native, Overlap, Placement, is_short};
use crate::ir::natural::{WordAccess, packed_buffer};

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
    pub(super) size: Option<FunctionId>,
    pub(super) small: Option<FunctionId>,
    /// `nat.extend(block, cap)`, where the heap grows.
    pub(super) extend: Option<FunctionId>,
    pub(super) moving: Mover,
    pub(super) word_bits: u16,
    pub(super) packed: bool,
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
    pub(super) const fn word_bits(self) -> u16 {
        self.word_bits
    }

    pub(super) const fn compact(self) -> bool {
        self.packed || self.size.is_some()
    }

    pub(super) fn refs(self, b: &mut Builder<'_>, buffer: ValueId) -> ValueId {
        if self.packed {
            return packed_buffer::refs(b, buffer);
        }
        refs(b, buffer, self.compact())
    }

    pub(super) fn block_size(self, b: &mut Builder<'_>, buffer: ValueId) -> ValueId {
        let size = self
            .size
            .expect("the compact allocator says how much room a block has");
        b.call_one(size, &[buffer])
    }

    pub(super) fn short(
        self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        element: Element<'_>,
        past: ValueId,
    ) -> ValueId {
        if element.header.on_heap() {
            let bytes = packed_buffer::size(b, buffer);
            let last = element.header.last_byte(b, past, element.packed.size);
            let one = number(b, 1);
            let needed = b.binary(Binary::Add, last, one);
            return b.compare(Relation::Less, bytes, needed);
        }
        if element.header.queried() {
            let bytes = self.block_size(b, buffer);
            let stride = number(b, element.packed.size);
            let need = buffer_bytes(
                b,
                past,
                stride,
                element.header,
                u64::from(self.word_bits / 8),
            );
            return b.compare(Relation::Less, bytes, need);
        }
        let capacity = element
            .header
            .capacity(b, buffer, element.packed.size, self);
        b.compare(Relation::Less, capacity, past)
    }

    const fn field(self, word: i32) -> Offset {
        if self.compact() {
            Header::CompactDescribed.field(word)
        } else {
            Offset::Words(word)
        }
    }

    /// Count elements `from` up to `to` of `object` as holding claims from
    /// now on, giving up what any of them held before.
    ///
    /// Slots beside those counted held nothing, so growing a sequence at
    /// the `grown` end it was last grown at, which is nearly every time,
    /// only moves that end.
    fn claim_slots(
        self,
        b: &mut Builder<'_>,
        walkers: Walkers,
        object: ValueId,
        span: Span,
        grown: End,
    ) {
        let (counted, beside, to) = match grown {
            End::Last => (HIGH, span.from, span.to),
            End::First => (LOW, span.to, span.from),
        };
        let end = b.load(Width::Word, object, self.field(counted));
        let adjoining = b.compare(Relation::Equal, beside, end);
        b.if_(
            adjoining,
            &[],
            |b| {
                b.store(Width::Word, object, self.field(counted), to);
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
        placed: Placed,
    ) -> Destination {
        let Element {
            header,
            packed: element,
            held,
            ..
        } = element;
        let stride = number(b, element.size);
        let word_bytes = u64::from(self.word_bits() / 8);
        let bytes = buffer_bytes(b, capacity, stride, header, word_bytes);
        let (fresh, capacity) = if let Some(small) = self.small
            && walkers.is_none()
            && matches!(element.size, 1 | 2 | 4 | 8)
        {
            let maximum = number(b, SMALL_BYTES / element.size);
            let result = b.call(small, &[bytes, capacity, maximum]);
            (result[0], result[1])
        } else {
            (allocate_buffer(b, self.allocate, bytes, header), capacity)
        };
        header.store_capacity(b, fresh, capacity, self.word_bits());
        if let Some(variant) = held.variant {
            let variant = number(b, variant);
            b.store(Width::Word, fresh, header.field(VARIANT), variant);
        }
        let capacity = self.placed_capacity(b, header, fresh, capacity, element.size, placed);
        Destination { fresh, capacity }
    }

    fn placed_capacity(
        self,
        b: &mut Builder<'_>,
        header: Header,
        fresh: ValueId,
        capacity: ValueId,
        stride: u64,
        placed: Placed,
    ) -> ValueId {
        if placed != Placed::AtEnd {
            return capacity;
        }
        if header.on_heap() {
            let bytes = packed_buffer::size(b, fresh);
            return header.slots(b, bytes, stride, self.word_bits);
        }
        if header.queried()
            && let Some(size) = self.size
        {
            let bytes = b.call_one(size, &[fresh]);
            return header.slots(b, bytes, stride, self.word_bits);
        }
        capacity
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
        let header = element.header;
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
                    self.claim_slots(b, walkers, object, Span::new(len, total), End::Last);
                }
                b.ret(&[object]);
            });
        });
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
        Room {
            total,
            capacity: room,
        }: Room,
        layout: ElementLayout<'_>,
        placed: Placed,
    ) -> ValueId {
        let Destination { fresh, capacity } = self.destination(b, room, layout, placed);
        let element = layout.element.packed;
        let stride = number(b, element.size);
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
        let header = layout.element.header;
        if layout.walkers.is_some() {
            b.store(Width::Word, fresh, header.field(LOW), first);
            b.store(Width::Word, fresh, header.field(HIGH), high);
        }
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
    let least = number(b, minimum_capacity(element.size));
    greater(b, doubled, least)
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
    runtime: Runtime,
) -> ValueId {
    let zero = number(b, 0);
    let nothing = b.compare(Relation::Equal, len, zero);
    b.if_(
        nothing,
        &[W],
        |b| {
            let refs = runtime.refs(b, from);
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
                    let refs = runtime.refs(b, from);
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
pub(super) fn scalar_workspace(p: &mut Program, heap: FunctionId, header: Header) -> FunctionId {
    let prefix = if header.compact() && !header.on_heap() {
        8
    } else {
        0
    };
    let slot_bytes = prefix + header.bytes(8) + SMALL_BYTES;
    let data = workspace_data(p, slot_bytes, prefix);
    let acquire = p.declare("seq.small", &[W, W, W], &[A, W]);
    p.define(acquire, |b, args| {
        let (bytes, capacity, maximum) = (args[0], args[1], args[2]);
        let large = b.compare(Relation::Less, maximum, capacity);
        b.unless(large, |b| {
            let base = b.address_of(data);
            let zero = number(b, 0);
            for slot in 0..SCALAR_BUFFERS {
                let offset = number(b, slot * slot_bytes + prefix);
                let at = byte_offset(b, base, offset);
                let refs = if header.on_heap() {
                    packed_buffer::refs(b, at)
                } else {
                    refs(b, at, header.compact())
                };
                let free = b.compare(Relation::Equal, refs, zero);
                b.exit_if(free, |b| {
                    claim_workspace(b, at, header);
                    b.ret(&[at, maximum]);
                });
            }
        });
        let other = allocate_buffer(b, heap, bytes, header);
        b.ret(&[other, capacity]);
    });
    acquire
}

fn workspace_data(p: &mut Program, slot_bytes: u64, prefix: u64) -> DataId {
    let mut slots =
        vec![0; usize::try_from(slot_bytes * SCALAR_BUFFERS).expect("small buffer storage")];
    if prefix != 0 {
        for slot in slots.chunks_exact_mut(usize::try_from(slot_bytes).expect("a short slot")) {
            slot[7] = u8::try_from(super::allocator::WORKSPACE).expect("a byte");
        }
    }
    p.global(&slots)
}

fn claim_workspace(b: &mut Builder<'_>, at: ValueId, header: Header) {
    if header.on_heap() {
        packed_buffer::workspace(b, at, header.bytes(8) + SMALL_BYTES);
    } else {
        let one = number(b, 1);
        let (width, offset) = count_layout(header.compact());
        b.store(width, at, offset, one);
    }
}

const fn count_layout(compact: bool) -> (Width, Offset) {
    if compact {
        (Width::Bits32, Offset::Words(0))
    } else {
        (Width::Word, Offset::Words(1))
    }
}

fn refs(b: &mut Builder<'_>, buffer: ValueId, compact: bool) -> ValueId {
    let (width, offset) = count_layout(compact);
    b.load(width, buffer, offset)
}

/// Two independent read destinations let a stream retain a tail from the
/// preceding read. The kernel supplies their zeroed headers and payloads.
pub(in crate::ir) fn input_storage(p: &mut Program, capacity: u64) -> DataId {
    let bytes = (Header::Scalar.bytes(8) + capacity).next_multiple_of(8);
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
    let offset = number(b, (Header::Scalar.bytes(8) + limit).next_multiple_of(8));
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
    if header.on_heap() {
        let fixed = number(b, header.bytes(word_bytes));
        let bytes = b.binary(Binary::Add, elements, fixed);
        return packed_buffer::requested(b, bytes);
    }
    let backing = if header.compact() {
        0
    } else {
        BLOCK_WORDS * word_bytes
    };
    let fixed = header.bytes(word_bytes) - backing;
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
    (header, word_bits): (Header, u16),
) -> ValueId {
    let bytes = buffer_bytes(b, capacity, stride, header, u64::from(word_bits / 8));
    let object = allocate_buffer(b, allocate, bytes, header);
    header.store_capacity(b, object, capacity, word_bits);
    object
}

fn allocate_buffer(
    b: &mut Builder<'_>,
    allocate: FunctionId,
    bytes: ValueId,
    header: Header,
) -> ValueId {
    let raw = b.call_one(allocate, &[bytes]);
    if header.on_heap() {
        packed_buffer::initialize(b, raw, header == Header::HeapDescribed)
    } else {
        raw
    }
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
        match config.blocks {
            Native::Moves(Placement::Inline) => Self::Block,
            Native::Moves(Placement::Shared) => Self::Shared {
                disjoint: define_block_move(program, "seq.move", Overlap::Disjoint),
                downward: define_block_move(program, "seq.move_down", Overlap::Downward),
                word_bits: config.word_bits,
            },
            Native::Nothing => {
                Self::Routine(define_move(program, config.word_bits, config.word_access))
            }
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
        let refs = runtime.refs(b, object);
        let one = number(b, 1);
        let last = b.compare(Relation::Equal, refs, one);
        let give = |b: &mut Builder<'_>| {
            let low = b.load(Width::Word, object, runtime.field(LOW));
            let high = b.load(Width::Word, object, runtime.field(HIGH));
            let variant =
                (elements.len() > 1).then(|| b.load(Width::Word, object, runtime.field(VARIANT)));
            give_one_of(b, elements, variant, &[object, low, high]);
        };
        b.when(last, |b| {
            if scalars {
                let described = Header::is_described(b, object, runtime);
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
    runtime: Runtime,
    grow: FunctionId,
) {
    program.define(id, |b, args| {
        let (object, start, len) = (args[0], args[1], args[2]);
        let refs = runtime.refs(b, object);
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
                    runtime.claim_slots(b, walkers, object, Span::new(slot, start), End::First);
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
    runtime: Runtime,
    grow: FunctionId,
) {
    program.define(id, |b, args| {
        let (target, start, len, count) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = runtime.refs(b, target);
        let alone = b.compare(Relation::Equal, refs, one);
        b.exit_if(alone, |b| {
            let short = b.compare(Relation::Less, start, count);
            b.exit_unless(short, |b| {
                let first = b.binary(Binary::Sub, start, count);
                if let Some(walkers) = layout.walkers {
                    runtime.claim_slots(b, walkers, target, Span::new(first, start), End::First);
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

/// `seq.after.n(object, start, len, count)`: a buffer nothing else holds
/// with room for `count` elements of `element` after the sequence of `len`
/// from `start` of `object`, whose claim this takes, and those elements
/// counted as holding claims and free to write.
///
/// One nothing else holds with that room is written in place, giving up
/// whatever claims a longer sequence left there. Otherwise its elements are
/// copied to the start of one with as much room again after, and at least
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
        let refs = runtime.refs(b, object);
        let alone = b.compare(Relation::Equal, refs, one);
        let end = b.binary(Binary::Add, start, len);
        let past = b.binary(Binary::Add, end, count);
        b.exit_if(alone, |b| {
            let short = runtime.short(b, object, layout.element, past);
            b.exit_unless(short, |b| {
                if let Some(walkers) = layout.walkers {
                    runtime.claim_slots(b, walkers, object, Span::new(end, past), End::Last);
                }
                b.ret(&[object]);
            });
            b.yield_(&[]);
        });

        let total = b.binary(Binary::Add, len, count);
        let fresh = b.call_one(grow, &[object, start, len, total]);
        b.ret(&[fresh]);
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
        let refs = runtime.refs(b, object);
        let alone = b.compare(Relation::Equal, refs, one);
        let (owned, first) = {
            let result = b.if_(
                alone,
                &[A, W],
                |b| b.yield_(&[object, start]),
                |b| {
                    let fresh = b.call_one(grow, &[object, start, len, len]);
                    let element = layout.element;
                    let capacity = element
                        .header
                        .capacity(b, fresh, element.packed.size, runtime);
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
    Element { packed, held, .. }: Element<'_>,
    Span { from, to }: Span,
    place: &dyn Fn(&mut Builder<'_>, ValueId) -> ValueId,
) {
    b.loop_(&[from], &[], |b, state| {
        let at = state[0];
        let more = b.compare(Relation::Less, at, to);
        b.exit_unless(more, |b| b.break_(&[]));
        let element = place(b, at);
        for ((offset, kind), &last) in packed.managed().zip(&held.leaves) {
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
    define_carry(program, takers, runtime);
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
        let place =
            |b: &mut Builder<'_>, at| element_at(b, object, element.header, stride, at, word_bits);
        let action = ClaimAction::Release;
        each_claim(b, runtime.claims, action, element, span, &place);
        b.ret(&[]);
    });
    define_stale(program, walkers, runtime);
    walkers
}

/// `seq.carry.n(buffer, start, dest, count)`: count the claims of the
/// `count` elements copied to `dest` from `start` of `buffer`, which is
/// about to be given up.
///
/// Where nothing else holds the buffer and it counts no other slot, the
/// elements take their claims with them: the buffer is left counting none,
/// so giving it up gives up no element. Otherwise each copy takes a claim.
fn define_carry(program: &mut Program, takers: Takers, runtime: Runtime) {
    program.define(takers.carry, |b, args| {
        let (buffer, start, dest, count) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = runtime.refs(b, buffer);
        let alone = b.compare(Relation::Equal, refs, one);
        b.exit_if(alone, |b| {
            let low = b.load(Width::Word, buffer, runtime.field(LOW));
            let first = b.compare(Relation::Equal, low, start);
            b.exit_if(first, |b| {
                let high = b.load(Width::Word, buffer, runtime.field(HIGH));
                let end = b.binary(Binary::Add, start, count);
                let last = b.compare(Relation::Equal, high, end);
                b.exit_if(last, |b| {
                    b.store(Width::Word, buffer, runtime.field(HIGH), low);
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
fn define_stale(program: &mut Program, walkers: Walkers, runtime: Runtime) {
    program.define(walkers.stale, |b, args| {
        let (object, from, to) = (args[0], args[1], args[2]);
        let low = b.load(Width::Word, object, runtime.field(LOW));
        let high = b.load(Width::Word, object, runtime.field(HIGH));
        // How far the slots counted start past the new ones, and end
        // short of them: either is zero where they do not.
        let later = b.binary(Binary::Monus, low, from);
        let shorter = b.binary(Binary::Monus, to, high);
        let stale_from = b.binary(Binary::Add, from, later);
        let stale_to = b.binary(Binary::Sub, to, shorter);
        b.call(walkers.give, &[object, stale_from, stale_to]);
        let low = b.binary(Binary::Sub, low, later);
        let high = b.binary(Binary::Add, high, shorter);
        b.store(Width::Word, object, runtime.field(LOW), low);
        b.store(Width::Word, object, runtime.field(HIGH), high);
        b.ret(&[]);
    });
}

/// `seq.grow.n(object, start, len, total)`: [`Runtime::grown`] for one
/// layout and placement, so that each routine growing a sequence calls for
/// a larger buffer and keeps nothing of its own across the call.
pub(super) fn define_grow(
    program: &mut Program,
    id: FunctionId,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    placed: Placed,
) {
    program.define(id, |b, args| {
        let sequence = BufferSlice::new(args[0], args[1], args[2]);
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
}
