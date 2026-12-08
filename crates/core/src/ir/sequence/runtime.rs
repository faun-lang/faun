use crate::ir::natural::WordAccess;

use super::{
    A, BUFFER, Binary, BufferMove, BufferSlice, Builder, CAPACITY, Claims, Copies, DESCRIPTOR,
    DataId, FunctionId, HIGH, Header, LOW, NATURAL, Offset, Packed, Placed, Program, Relation,
    TEXT, ValueId, W, Width, byte_offset, minimum_capacity, number, text_is_inline,
};

#[derive(Clone, Copy)]
pub(super) struct Runtime {
    pub(super) claims: Claims,
    pub(super) release: FunctionId,
    pub(super) block: FunctionId,
    pub(super) allocate: FunctionId,
    pub(super) small: Option<FunctionId>,
    /// `nat.extend(block, cap)`, where the heap grows.
    pub(super) extend: Option<FunctionId>,
    /// `seq.move(source, dest, bytes)`.
    pub(super) moving: FunctionId,
    /// `seq.give(object, descriptor, from, to)`.
    pub(super) giving: FunctionId,
    /// `seq.claim(dest, count, descriptor)`.
    pub(super) claiming: FunctionId,
    /// `seq.carry(buffer, start, dest, count)`.
    pub(super) carrying: FunctionId,
    /// `seq.stale(object, from, to)`.
    pub(super) staling: FunctionId,
    pub(super) claimed: ElementClaims,
}

/// What the elements of the buffers a program makes hold claims to.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ElementClaims {
    /// Whatever each descriptor lists.
    Listed,
    /// One sequence of bytes an element, and nothing else, in every buffer
    /// whose elements hold any, as where the only such lists are of
    /// strings.
    OneText,
}

impl ElementClaims {
    pub(super) fn of<'a>(mut elements: impl Iterator<Item = &'a Packed>) -> Self {
        let one_text = |element: &Packed| {
            let mut kinds = element.managed().map(|(_, kind)| kind);
            matches!((kinds.next(), kinds.next()), (None | Some(TEXT), None))
        };
        if elements.all(one_text) {
            Self::OneText
        } else {
            Self::Listed
        }
    }
}

/// Whether nothing else holds `object`.
pub(super) fn alone(b: &mut Builder<'_>, object: ValueId) -> ValueId {
    let refs = b.load(Width::Word, object, Offset::Words(1));
    let one = number(b, 1);
    b.compare(Relation::Equal, refs, one)
}

/// Whether nothing else holds `object`, a buffer of `element`, and what
/// lies before its sequence is free to write.
///
/// A sequence of bytes read out of a slot holding it is a view of the
/// buffer the slot lies in, whose elements are not bytes: before it lie
/// that buffer's other elements. After it the view finds no room, by
/// [`Header::Slotted`].
pub(super) fn alone_before(
    b: &mut Builder<'_>,
    claims: Claims,
    element: &Packed,
    object: ValueId,
) -> ValueId {
    if !(claims.held.has_texts() && element.size == 1 && element.managed().next().is_none()) {
        return alone(b, object);
    }
    let alone = alone(b, object);
    b.both(alone, |b| {
        let word = b.load(Width::Word, object, Offset::Words(CAPACITY));
        let zero = number(b, 0);
        b.compare(Relation::Less, zero, word)
    })
}

/// Below this, a buffer grows by a copy without asking to grow where it
/// lies: a block this small is seldom the last made, and its size's list
/// takes it back. Asking for every buffer cost Goose `respond` 2% more.
const IN_PLACE_BYTES: u64 = 256;

#[derive(Clone, Copy)]
pub(super) struct ElementLayout<'a> {
    pub(super) element: &'a Packed,
    pub(super) descriptor: Option<DataId>,
}

#[derive(Clone, Copy)]
struct StoredLayout {
    stride: ValueId,
    descriptor: ValueId,
}

struct Described {
    stride: ValueId,
    /// Where the descriptor lists the claims an element holds.
    claims: ValueId,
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
    layout: StoredLayout,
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
        self.claims.word_bits
    }

    /// Give up the claims in `from..to` using a nonzero element descriptor.
    fn release_elements(
        self,
        b: &mut Builder<'_>,
        object: ValueId,
        descriptor: ValueId,
        span: Span,
    ) {
        b.call(self.giving, &[object, descriptor, span.from, span.to]);
    }

    /// Count elements `from` up to `to` of `object` as holding claims from
    /// now on, giving up what any of them held before.
    ///
    /// Slots beside those counted held nothing, so growing a sequence at
    /// the `grown` end it was last grown at, which is nearly every time,
    /// only moves that end.
    fn claim_slots(self, b: &mut Builder<'_>, object: ValueId, span: Span, grown: End) {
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
                b.call(self.staling, &[object, span.from, span.to]);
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
        ElementLayout {
            element,
            descriptor: description,
        }: ElementLayout<'_>,
    ) -> Destination {
        let layout @ StoredLayout { stride, descriptor } = static_layout(b, element, description);
        let word_bytes = u64::from(self.word_bits() / 8);
        let header = Header::of(element);
        let bytes = buffer_bytes(b, capacity, stride, header, word_bytes);
        let (fresh, capacity) = if let Some(small) = self.small
            && description.is_none()
            && matches!(element.size, 1 | 2 | 4 | 8)
        {
            let maximum = number(b, SMALL_BYTES / element.size);
            let result = b.call(small, &[bytes, capacity, maximum]);
            (result[0], result[1])
        } else {
            (b.call_one(self.allocate, &[bytes]), capacity)
        };
        header.store_capacity(b, fresh, capacity);
        if description.is_some() {
            b.store(Width::Word, fresh, Offset::Words(DESCRIPTOR), descriptor);
        }
        Destination {
            fresh,
            capacity,
            layout,
        }
    }

    /// Make `object` larger where it lies, where nothing else holds it,
    /// its sequence starts at its first element and it is the heap's last
    /// block, and return whether it was: with room for `total` elements as a
    /// new buffer would have, and the slots past the sequence counted as
    /// holding claims.
    fn grow_in_place(
        self,
        b: &mut Builder<'_>,
        BufferSlice {
            buffer: object,
            start,
            len,
        }: BufferSlice,
        Room { total, capacity }: Room,
        ElementLayout {
            element,
            descriptor,
        }: ElementLayout<'_>,
        extend: FunctionId,
    ) {
        let header = Header::of(element);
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
                header.store_capacity(b, object, capacity);
                if descriptor.is_some() {
                    self.claim_slots(b, object, Span::new(len, total), End::Last);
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
        let Destination {
            fresh,
            capacity,
            layout: stored,
        } = self.destination(b, room, layout);
        let stride = stored.stride;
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
        if layout.descriptor.is_some() {
            b.store(Width::Word, fresh, Offset::Words(LOW), first);
            b.store(Width::Word, fresh, Offset::Words(HIGH), high);
        }
        let header = Header::of(layout.element);
        let from = element_at(b, object, header, stride, start, self.word_bits());
        let to = element_at(b, fresh, header, stride, at, self.word_bits());
        let bytes = b.binary(Binary::Mul, len, stride);
        b.call(self.moving, &[from, to, bytes]);
        if layout.descriptor.is_some() {
            b.call(self.carrying, &[object, start, to, len]);
        }
        b.call(self.release, &[object]);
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

pub(super) fn element_at(
    b: &mut Builder<'_>,
    object: ValueId,
    header: Header,
    stride: ValueId,
    index: ValueId,
    word_bits: u16,
) -> ValueId {
    let header = number(b, header.words() * u64::from(word_bits / 8));
    let skipped = b.binary(Binary::Mul, index, stride);
    let bytes = b.binary(Binary::Add, header, skipped);
    byte_offset(b, object, bytes)
}

const SMALL_BYTES: u64 = 256;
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
    // No room at all is what marks a buffer of slots.
    let zero = number(b, 0);
    let none = b.compare(Relation::Equal, capacity, zero);
    let capacity = b.binary(Binary::Add, capacity, none);
    let bytes = buffer_bytes(b, capacity, stride, Header::Scalar, word_bytes);
    let object = b.call_one(allocate, &[bytes]);
    b.store(Width::Word, object, Offset::Words(CAPACITY), capacity);
    object
}

/// `seq.move(source, dest, bytes)`: copy a run of bytes, a word at a time
/// while a word is left and a byte at a time after. A sequence of bytes can
/// start anywhere, so a processor that loads only aligned words copies one
/// by bytes.
pub(super) fn define_move(program: &mut Program, word_bits: u16, access: WordAccess) -> FunctionId {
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

/// Release a buffer: where this is the last claim, every element it holds
/// claims for, then the block.
pub(super) fn define_release(program: &mut Program, runtime: Runtime) {
    program.define(runtime.release, |b, args| {
        let object = args[0];
        if runtime.claims.held.is_empty() {
            b.call(runtime.block, &[object]);
            b.ret(&[]);
            return;
        }
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = number(b, 1);
        let last = b.compare(Relation::Equal, refs, one);
        b.when(last, |b| {
            let described = Header::is_described(b, object);
            b.when(described, |b| {
                let descriptor = b.load(Width::Word, object, Offset::Words(DESCRIPTOR));
                let low = b.load(Width::Word, object, Offset::Words(LOW));
                let high = b.load(Width::Word, object, Offset::Words(HIGH));
                runtime.release_elements(b, object, descriptor, Span::new(low, high));
            });
        });
        b.call(runtime.block, &[object]);
        b.ret(&[]);
    });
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
        let one = number(b, 1);
        let alone = alone_before(b, runtime.claims, layout.element, object);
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
                if layout.descriptor.is_some() {
                    let slot = b.binary(Binary::Sub, start, one);
                    runtime.claim_slots(b, object, Span::new(slot, start), End::First);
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

fn static_layout(
    b: &mut Builder<'_>,
    element: &Packed,
    descriptor: Option<DataId>,
) -> StoredLayout {
    let stride = number(b, element.size);
    let described = match descriptor {
        Some(data) => {
            let at = b.address_of(data);
            b.convert(W, at)
        }
        None => number(b, 0),
    };
    StoredLayout {
        stride,
        descriptor: described,
    }
}

pub(super) fn define_copies(program: &mut Program, runtime: Runtime, reversed: &[u64]) -> Copies {
    let copy = program.declare("seq.copy", &[A, A, W, A], &[]);
    define_copy(program, copy, runtime);
    let copy_reversed = program.declare("seq.copy_reversed", &[A, A, W, W], &[]);
    define_copy_reversed(program, copy_reversed, runtime, reversed);
    let reverse = program.declare("seq.reverse", &[A, W, W], &[]);
    define_reverse(program, reverse, runtime.word_bits());
    Copies {
        copy,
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
        let alone = alone_before(b, runtime.claims, layout.element, target);
        b.exit_if(alone, |b| {
            let short = b.compare(Relation::Less, start, count);
            b.exit_unless(short, |b| {
                let first = b.binary(Binary::Sub, start, count);
                if layout.descriptor.is_some() {
                    runtime.claim_slots(b, target, Span::new(first, start), End::First);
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
        let alone = alone(b, object);
        let end = b.binary(Binary::Add, start, len);
        let past = b.binary(Binary::Add, end, count);
        b.exit_if(alone, |b| {
            let capacity = Header::of(layout.element).capacity(b, object);
            let short = b.compare(Relation::Less, capacity, past);
            b.exit_unless(short, |b| {
                if layout.descriptor.is_some() {
                    runtime.claim_slots(b, object, Span::new(end, past), End::Last);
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
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let (owned, first) = {
            let result = b.if_(
                alone,
                &[A, W],
                |b| b.yield_(&[object, start]),
                |b| {
                    let fresh = b.call_one(grow, &[object, start, len, len]);
                    let capacity = Header::of(layout.element).capacity(b, fresh);
                    let first = b.binary(Binary::Sub, capacity, len);
                    b.yield_(&[fresh, first]);
                },
            );
            (result[0], result[1])
        };
        if layout.descriptor.is_some() {
            let described = b.load(Width::Word, owned, Offset::Words(DESCRIPTOR));
            let at = b.binary(Binary::Add, first, index);
            let past = b.binary(Binary::Add, at, one);
            runtime.release_elements(b, owned, described, Span::new(at, past));
        }
        b.ret(&[owned]);
    });
}

/// `seq.copy(source, dest, count, like)`: copy `count` elements of the
/// layout `like`, a buffer naming a descriptor, holds, taking another claim
/// to what each holds.
fn define_copy(program: &mut Program, id: FunctionId, runtime: Runtime) {
    program.define(id, |b, args| {
        let (source, dest, count, like) = (args[0], args[1], args[2], args[3]);
        let described = b.load(Width::Word, like, Offset::Words(DESCRIPTOR));
        let described = b.convert(A, described);
        let stride = b.load(Width::Word, described, Offset::Words(0));
        let bytes = b.binary(Binary::Mul, count, stride);
        b.call(runtime.moving, &[source, dest, bytes]);
        let described = b.convert(W, described);
        b.call(runtime.claiming, &[dest, count, described]);
        b.ret(&[]);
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
        b.call(runtime.moving, &[read, write, stride]);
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

/// The elements of a buffer to visit: which, and where each lies.
#[derive(Clone, Copy)]
struct Elements<'a> {
    span: Span,
    place: &'a dyn Fn(&mut Builder<'_>, ValueId) -> ValueId,
}

/// Retain or release the claims each of `elements` holds, as the
/// descriptor at `descriptor` lists them, and return.
///
/// Where it lists one claim alone, a natural, as a list of naturals' does,
/// or a sequence of bytes, as a list of strings' does, where it lies and
/// what it is are read once rather than once an element, and an immediate
/// natural, or a slot holding its bytes, costs one test.
fn each_claim(
    b: &mut Builder<'_>,
    Runtime {
        claims, claimed, ..
    }: Runtime,
    action: ClaimAction,
    descriptor: ValueId,
    elements: Elements<'_>,
) {
    let take = |b: &mut Builder<'_>, kind: u64, value: ValueId| {
        if matches!(action, ClaimAction::Release) {
            claims.release(b, kind, value);
        } else {
            let kind = number(b, kind);
            claims.claim(b, kind, value);
        }
    };
    if claimed == ElementClaims::OneText {
        let texts = |b: &mut Builder<'_>| {
            each_leaf(b, descriptor, elements, &|b, place| {
                let inline = text_is_inline(b, place, claims.word_bits);
                b.unless(inline, |b| {
                    let value = b.load(Width::Word, place, Offset::Words(0));
                    take(b, BUFFER, value);
                });
            });
            b.ret(&[]);
        };
        return texts(b);
    }
    let natural = one_of_kind(b, descriptor, NATURAL);
    b.exit_if(natural, |b| {
        each_leaf(b, descriptor, elements, &|b, place| {
            let value = b.load(Width::Word, place, Offset::Words(0));
            take(b, NATURAL, value);
        });
        b.ret(&[]);
    });
    each_listed(b, claims, action, descriptor, elements);
    b.ret(&[]);
}

/// Retain or release each claim the descriptor lists, in each of
/// `elements`.
fn each_listed(
    b: &mut Builder<'_>,
    claims: Claims,
    action: ClaimAction,
    descriptor: ValueId,
    elements: Elements<'_>,
) {
    each_element(b, elements, &mut |b, place| {
        claims.each(b, descriptor, place, &mut |b, kind, value| {
            if matches!(action, ClaimAction::Release) {
                claims.release_by_kind(b, kind, value);
            } else {
                claims.claim(b, kind, value);
            }
        });
    });
}

/// Do `each` at the one leaf the descriptor lists, in each of `elements`.
fn each_leaf(
    b: &mut Builder<'_>,
    descriptor: ValueId,
    elements: Elements<'_>,
    each: &dyn Fn(&mut Builder<'_>, ValueId),
) {
    let leaf = b.load(Width::Word, descriptor, Offset::Words(1));
    each_element(b, elements, &mut |b, place| {
        let place = byte_offset(b, place, leaf);
        each(b, place);
    });
}

/// Whether the descriptor lists one claim alone, of `kind`.
fn one_of_kind(b: &mut Builder<'_>, descriptor: ValueId, kind: u64) -> ValueId {
    let count = b.load(Width::Word, descriptor, Offset::Words(0));
    let listed = b.load(Width::Word, descriptor, Offset::Words(2));
    let one = number(b, 1);
    let alone = b.compare(Relation::Equal, count, one);
    b.both(alone, |b| {
        let kind = number(b, kind);
        b.compare(Relation::Equal, listed, kind)
    })
}

fn each_element(
    b: &mut Builder<'_>,
    Elements {
        span: Span { from, to },
        place,
    }: Elements<'_>,
    each: &mut dyn FnMut(&mut Builder<'_>, ValueId),
) {
    b.loop_(&[from], &[], |b, state| {
        let at = state[0];
        let more = b.compare(Relation::Less, at, to);
        b.exit_unless(more, |b| b.break_(&[]));
        let place = place(b, at);
        each(b, place);
        let one = number(b, 1);
        let next = b.binary(Binary::Add, at, one);
        b.continue_(&[next]);
    });
}

/// What the descriptor a buffer names, a word, says: how far apart its
/// elements lie, and after that where each claim an element holds lies.
fn described(b: &mut Builder<'_>, descriptor: ValueId, word_bits: u16) -> Described {
    let at = b.convert(A, descriptor);
    let stride = b.load(Width::Word, at, Offset::Words(0));
    let word = number(b, u64::from(word_bits / 8));
    Described {
        stride,
        claims: byte_offset(b, at, word),
    }
}

/// The release routine requires a nonzero descriptor.
pub(super) fn define_claims(program: &mut Program, runtime: Runtime) {
    let word_bits = runtime.word_bits();
    program.define(runtime.giving, |b, args| {
        let (object, descriptor, from, to) = (args[0], args[1], args[2], args[3]);
        let Described { stride, claims } = described(b, descriptor, word_bits);
        let elements = Elements {
            span: Span::new(from, to),
            place: &|b, at| element_at(b, object, Header::Described, stride, at, word_bits),
        };
        each_claim(b, runtime, ClaimAction::Release, claims, elements);
    });
    define_carry(program, runtime);
    define_stale(program, runtime);
    program.define(runtime.claiming, |b, args| {
        let (dest, count, descriptor) = (args[0], args[1], args[2]);
        let Described { stride, claims } = described(b, descriptor, word_bits);
        let zero = number(b, 0);
        let elements = Elements {
            span: Span::new(zero, count),
            place: &|b, at| {
                let distance = b.binary(Binary::Mul, at, stride);
                byte_offset(b, dest, distance)
            },
        };
        each_claim(b, runtime, ClaimAction::Retain, claims, elements);
    });
}

/// `seq.carry(buffer, start, dest, count)`: count the claims of the `count`
/// elements copied to `dest` from `start` of `buffer`, which is about to be
/// given up.
///
/// Where nothing else holds the buffer and it counts no other slot, the
/// elements take their claims with them: the buffer is left counting none,
/// so giving it up gives up no element. Otherwise each copy takes a claim.
fn define_carry(program: &mut Program, runtime: Runtime) {
    program.define(runtime.carrying, |b, args| {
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
        // A buffer laid out in the image names no descriptor, and what its
        // elements hold is never freed.
        let descriptor = b.load(Width::Word, buffer, Offset::Words(DESCRIPTOR));
        b.when(descriptor, |b| {
            b.call(runtime.claiming, &[dest, count, descriptor]);
        });
        b.ret(&[]);
    });
}

/// `seq.stale(object, from, to)`: count the slots `from` up to `to` of
/// `object` as holding claims, giving up what any of them held before.
fn define_stale(program: &mut Program, runtime: Runtime) {
    program.define(runtime.staling, |b, args| {
        let (object, from, to) = (args[0], args[1], args[2]);
        let low = b.load(Width::Word, object, Offset::Words(LOW));
        let high = b.load(Width::Word, object, Offset::Words(HIGH));
        let descriptor = b.load(Width::Word, object, Offset::Words(DESCRIPTOR));
        // How far the slots counted start past the new ones, and end
        // short of them: either is zero where they do not.
        let later = b.binary(Binary::Monus, low, from);
        let shorter = b.binary(Binary::Monus, to, high);
        let stale_from = b.binary(Binary::Add, from, later);
        let stale_to = b.binary(Binary::Sub, to, shorter);
        runtime.release_elements(b, object, descriptor, Span::new(stale_from, stale_to));
        let low = b.binary(Binary::Sub, low, later);
        let high = b.binary(Binary::Add, high, shorter);
        b.store(Width::Word, object, Offset::Words(LOW), low);
        b.store(Width::Word, object, Offset::Words(HIGH), high);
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
            capacity: room_for(b, args[3], layout.element),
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
