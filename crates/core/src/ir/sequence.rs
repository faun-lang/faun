//! Runtime support for sequence buffers.
//! A slice shares its buffer and can change its start and length without
//! copying.
//! The buffer shares the natural allocator header: its size, then its count.
//! Word 2 of a buffer of plain elements is its capacity. Where elements hold
//! claims, word 2 says which slots are counted as holding them, and the
//! capacity is what the block's size has room for: see [`Header`] and
//! [`Slots`]. Elements follow in [`super::packing`] layout.
//! Only an unshared buffer permits writes in place.
//! Growth at the front copies the sequence to the end of the new buffer.
//! At least [`MINIMUM_CAPACITY`] elements keep copying bounded over repeated
//! pushes.

mod runtime;
use runtime::copy_run;
use runtime::define_after;
use runtime::define_copies;
use runtime::define_grow;
use runtime::define_move;
use runtime::define_own;
use runtime::define_release;
use runtime::define_reserve;
use runtime::define_room;
use runtime::define_takers;
use runtime::define_walkers;
use runtime::element_at;
use runtime::in_place;
use runtime::scalar_width;
use runtime::scalar_workspace;
use runtime::{CopyOrder, Counted, Destination, ElementLayout, Runtime, Walkers, room_for};
pub(super) use runtime::{acquire_input, allocate, input_storage};

use std::collections::BTreeMap;

use super::cell::{Claims, Families, Family, Last, Releases, byte_offset, number};
use super::natural::{Helper, Library as NaturalLibrary, SmallPaths};
use super::packing::Packed;
use super::{
    Binary, BufferMove, BufferSlice, Builder, Class, FunctionId, Offset, Program, Relation,
    ShapeId, ValueId, Width,
};

const A: Class = Class::Address;
const W: Class = Class::Word;

const CAPACITY: i32 = 2;
const SLOTS: i32 = 2;

/// The words before a buffer's elements: the allocator's size and count,
/// and one more.
const HEADER_WORDS: u64 = 3;

/// What lies before a buffer's elements. A release that may be given
/// either reads which from the top bit of word 2, which a buffer whose
/// elements hold claims sets where its family holds plain ones too, and
/// no capacity does: no buffer is half the address space.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Header {
    /// The allocator's size and count, and the capacity.
    Scalar,
    /// Those, and the [`Slots`] counted as holding claims.
    Described,
}

impl Header {
    pub(super) fn of(element: &Packed) -> Self {
        if element.managed().next().is_some() {
            Self::Described
        } else {
            Self::Scalar
        }
    }

    /// The words before a buffer's elements, whichever it has.
    pub(super) const WORDS: u64 = HEADER_WORDS;

    /// The header of a buffer laid out in the image holding `count`
    /// elements, whatever they are: immortal, so nothing writes it, frees
    /// it or asks whether its elements hold claims.
    pub(super) fn known(count: u64, word_bits: u16) -> Vec<u64> {
        let immortal = u64::MAX >> (64 - word_bits);
        vec![0, immortal, count]
    }

    fn is_described(b: &mut Builder<'_>, buffer: ValueId, word_bits: u16) -> ValueId {
        let word = b.load(Width::Word, buffer, Offset::Words(SLOTS));
        b.shift(W, super::Direction::Down, word, word_bits - 1)
    }
}

/// How many elements of `element` the buffer has room for. A buffer of
/// plain elements says; one whose elements hold claims has room for what
/// its block's size holds past the header, which the allocator keeps, so a
/// block left larger than was asked for is used whole.
fn capacity(b: &mut Builder<'_>, buffer: ValueId, element: &Packed, word_bits: u16) -> ValueId {
    match Header::of(element) {
        Header::Scalar => b.load(Width::Word, buffer, Offset::Words(CAPACITY)),
        Header::Described => {
            let size = b.load(Width::Word, buffer, Offset::Words(0));
            let header = number(b, HEADER_WORDS * u64::from(word_bits / 8));
            let room = b.binary(Binary::Sub, size, header);
            let stride = number(b, element.size);
            b.binary(Binary::Div, room, stride)
        }
    }
}

/// Whether a buffer whose elements hold claims has no room for `past`
/// elements of `element`: where the last would end beyond its block.
fn is_short(
    b: &mut Builder<'_>,
    buffer: ValueId,
    element: &Packed,
    (past, word_bits): (ValueId, u16),
) -> ValueId {
    let size = b.load(Width::Word, buffer, Offset::Words(0));
    let stride = number(b, element.size);
    let bytes = b.binary(Binary::Mul, past, stride);
    let header = number(b, HEADER_WORDS * u64::from(word_bits / 8));
    let end = b.binary(Binary::Add, bytes, header);
    b.compare(Relation::Less, size, end)
}

/// Word 2 of a buffer whose elements hold claims: which of its slots are
/// counted as holding them, and which of its family's elements it holds.
///
/// A buffer is made with its elements at its start or at its end, and the
/// slots counted then only spread toward the other, so they always reach
/// one end: the word holds where they stop, and a bit says they run from
/// there to the buffer's end rather than from its start to there. Where
/// its family's buffers may hold plain elements too, the top bit marks it
/// as one whose elements hold claims, and the bits below the two hold its
/// variant, where its family has several. So in a family of one element
/// the word of a buffer counting from its start is where the count stops.
#[derive(Clone, Copy)]
pub(super) struct Slots {
    word_bits: u16,
    marked: bool,
    variant: u64,
    variant_bits: u16,
}

impl Slots {
    fn of(held: &Held, word_bits: u16) -> Self {
        Self {
            word_bits,
            marked: held.marked,
            variant: held.variant.unwrap_or(0),
            variant_bits: held.variant_bits,
        }
    }

    const fn bound_bits(self) -> u16 {
        self.word_bits - 2 - self.variant_bits
    }

    /// The most elements a buffer can count.
    const fn most(self) -> u64 {
        (1 << self.bound_bits()) - 1
    }

    const fn to_end(self) -> u64 {
        1 << (self.word_bits - 2)
    }

    const fn fixed(self) -> u64 {
        let mark = if self.marked {
            1 << (self.word_bits - 1)
        } else {
            0
        };
        mark | self.variant << self.bound_bits()
    }

    /// The word of a buffer counting its slots from its start up to `high`.
    fn counting_to(self, b: &mut Builder<'_>, high: ValueId) -> ValueId {
        if self.fixed() == 0 {
            return high;
        }
        let fixed = number(b, self.fixed());
        b.binary(Binary::Or, high, fixed)
    }

    /// The word of a buffer counting its slots from `low` to its end.
    fn counting_from(self, b: &mut Builder<'_>, low: ValueId) -> ValueId {
        let fixed = number(b, self.fixed() | self.to_end());
        b.binary(Binary::Or, low, fixed)
    }

    fn load(b: &mut Builder<'_>, buffer: ValueId) -> ValueId {
        b.load(Width::Word, buffer, Offset::Words(SLOTS))
    }

    fn store(b: &mut Builder<'_>, buffer: ValueId, word: ValueId) {
        b.store(Width::Word, buffer, Offset::Words(SLOTS), word);
    }

    /// `word` counting no slot.
    fn counting_none(self, b: &mut Builder<'_>, word: ValueId) -> ValueId {
        let word_mask = u64::MAX >> (64 - self.word_bits);
        let kept = number(b, word_mask & !(self.most() | self.to_end()));
        b.binary(Binary::And, word, kept)
    }

    /// `bytes`, the bytes to ask the allocator for, for a buffer of
    /// `capacity` elements `size` bytes each: more than it can meet where
    /// the word could not count so many, which only a word that also holds
    /// a variant, or a narrow one, can fall short of.
    fn countable(
        self,
        b: &mut Builder<'_>,
        bytes: ValueId,
        capacity: ValueId,
        size: u64,
    ) -> ValueId {
        let word_mask = u64::MAX >> (64 - self.word_bits);
        if self.most().saturating_mul(size) >= word_mask / 2 {
            return bytes;
        }
        let most = number(b, self.most());
        let over = b.compare(Relation::Less, most, capacity);
        b.if_(
            over,
            &[W],
            |b| {
                let all = number(b, word_mask);
                b.yield_(&[all]);
            },
            |b| b.yield_(&[bytes]),
        )[0]
    }

    /// Where the slots `word` counts stop.
    fn bound(self, b: &mut Builder<'_>, word: ValueId) -> ValueId {
        let mask = number(b, self.most());
        b.binary(Binary::And, word, mask)
    }

    /// Not zero where `word` counts slots up to the buffer's end.
    fn reaches_end(self, b: &mut Builder<'_>, word: ValueId) -> ValueId {
        let bit = number(b, self.to_end());
        b.binary(Binary::And, word, bit)
    }

    /// The variant `word` holds.
    fn variant_of(self, b: &mut Builder<'_>, word: ValueId) -> ValueId {
        let low = b.shift(W, super::Direction::Down, word, self.bound_bits());
        let mask = number(b, (1 << self.variant_bits) - 1);
        b.binary(Binary::And, low, mask)
    }

    /// The first and the last slot counted, one past it, of `buffer`,
    /// whose word is `word` and whose elements are `element`.
    fn counted(
        self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        word: ValueId,
        element: &Packed,
    ) -> [ValueId; 2] {
        let bound = self.bound(b, word);
        let to_end = self.reaches_end(b, word);
        let span = b.if_(
            to_end,
            &[W, W],
            |b| {
                let end = capacity(b, buffer, element, self.word_bits);
                b.yield_(&[bound, end]);
            },
            |b| {
                let zero = number(b, 0);
                b.yield_(&[zero, bound]);
            },
        );
        [span[0], span[1]]
    }
}

/// A minimum capacity avoids repeated copies of very short sequences.
const MINIMUM_CAPACITY: u64 = 8;

/// The byte limit keeps short sequences of wide elements in the small-block
/// lists.
const MINIMUM_BYTES: u64 = 192;

fn minimum_capacity(size: u64) -> u64 {
    (MINIMUM_BYTES / size.max(1)).clamp(1, MINIMUM_CAPACITY)
}

/// Above this limit, a call releases the old element.
const INLINE_GIVING: usize = 2;

/// What a sequence's elements are: how one is laid out, and what gives up
/// its buffer and the claims it holds.
#[derive(Clone, Copy)]
pub(super) struct Element<'a> {
    pub packed: &'a Packed,
    pub held: &'a Held,
}

/// What gives up a buffer and the claims an element of it holds.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Held {
    /// What gives up the buffer where its claim may be the last.
    pub buffer: FunctionId,
    /// What gives up each leaf holding a claim, in the layout's order.
    leaves: Vec<Last>,
    /// Which of its family's elements holding claims these are, where
    /// the family has several.
    variant: Option<u64>,
    /// How many bits say which, the same for every element of a family.
    variant_bits: u16,
    /// Whether the family's buffers hold plain elements too, so that one
    /// of these says it is not.
    marked: bool,
}

impl Held {
    /// What gives up the buffer.
    const fn last(&self) -> Last {
        Last {
            routine: self.buffer,
            code: None,
        }
    }
}

type Key = (u64, Vec<(u64, u64)>, Held);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Growth {
    Push,
    Prepend,
    Extend,
    Replace,
    /// Two sequences joined by a routine growing whichever is cheaper, the
    /// second at its front where the first has no room after it. Asked for
    /// only where the target has room for it and calls carry what a join
    /// does.
    Join,
}

pub(super) struct Library {
    held: BTreeMap<(Family, ShapeId), Held>,
    walkers: BTreeMap<Key, Walkers>,
    routines: BTreeMap<(Growth, Key), FunctionId>,
    /// `seq.grow.n(object, start, len, total)` for each layout and placement.
    grows: BTreeMap<(Placed, Key), FunctionId>,
    copies: Option<Copies>,
    /// `seq.move(source, dest, bytes)`, front to back.
    moving: FunctionId,
    word_bits: u16,
    claims: Claims,
    giving: SmallPaths,
    runtime: Runtime,
}

#[derive(Clone, Copy)]
struct Copies {
    copy_reversed: FunctionId,
    reverse: FunctionId,
}

#[derive(Clone, Copy)]
pub(super) enum JoinBuffer {
    Separate,
    Shared,
}

#[derive(Clone, Copy)]
enum ClaimRelease {
    WhenTrue,
    WhenFalse,
}

#[derive(Clone, Copy)]
enum Joining {
    After,
    Either,
    /// The second, a run of the first's buffer, written after the first
    /// where it lies.
    Run,
}

/// Where a grown buffer puts the sequence it copies: at its end, with room
/// before for what is put in front, or at its start, with room after for
/// what follows.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Placed {
    AtEnd,
    AtStart,
}

impl Placed {
    /// Only a sequence grown after itself is copied to the start of its
    /// room, so the other routines of a layout share one move.
    fn of(growth: Growth) -> Self {
        if growth == Growth::Extend {
            Self::AtStart
        } else {
            Self::AtEnd
        }
    }
}

/// What taking a claim to what an element holds depends on.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Taken {
    size: u64,
    variant_bits: u16,
    leaves: Vec<(u64, u64)>,
    codes: Vec<Option<u64>>,
}

impl Element<'_> {
    /// What taking a claim to what an element holds depends on: how it is
    /// laid out, and the code the address of each cell it holds has.
    fn taken(self) -> Taken {
        let codes = self.held.leaves.iter().map(|last| last.code).collect();
        Taken {
            size: self.packed.size,
            variant_bits: self.held.variant_bits,
            leaves: self.packed.managed().collect(),
            codes,
        }
    }
}

fn key(element: Element<'_>) -> Key {
    let packed = element.packed;
    (
        packed.size,
        packed.managed().collect(),
        element.held.clone(),
    )
}

impl Library {
    /// What gives up a buffer of `family` holding elements of `shape`, and
    /// what they hold.
    ///
    /// # Panics
    /// If the program writes no element of the shape to the family.
    pub(super) fn held(&self, family: Family, shape: ShapeId) -> &Held {
        &self.held[&(family, shape)]
    }

    /// Room for one element of `element` before the sequence of `len` from
    /// `start` of `buffer`, whose claim this takes: a buffer nothing else
    /// holds, and the element it is to be written at, where the longer
    /// sequence starts.
    ///
    /// Where no leaf holds a claim, the common case is written here rather
    /// than called: a buffer nothing else holds with room in front is
    /// written in place, and a scalar left there by a longer sequence holds
    /// no claim to give up. Anything else is the routine's.
    ///
    /// # Panics
    /// If the layout was not declared when the library was appended.
    pub(super) fn room(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 2] {
        let reserve = self.routines[&(Growth::Push, key(element))];
        let one = number(b, 1);
        if element.packed.managed().next().is_some() {
            let room = b.call_one(reserve, &[buffer, start, len]);
            let front = self.started(b, element, BufferSlice::new(buffer, start, len), room, one);
            return [room, front];
        }
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let both = b.both(alone, |b| {
            let zero = number(b, 0);
            b.compare(Relation::Less, zero, start)
        });
        let result = b.if_(
            both,
            &[A, W],
            |b| {
                let front = b.binary(Binary::Sub, start, one);
                b.yield_(&[buffer, front]);
            },
            |b| {
                let room = b.call_one(reserve, &[buffer, start, len]);
                let capacity = b.load(Width::Word, room, Offset::Words(CAPACITY));
                let longer = b.binary(Binary::Add, len, one);
                let front = b.binary(Binary::Sub, capacity, longer);
                b.yield_(&[room, front]);
            },
        );
        [result[0], result[1]]
    }

    /// The sequence of `len` from `start` of `buffer`, whose claim this
    /// takes, with its element `index`, below `len`, free to write: a
    /// buffer nothing else holds, where the sequence starts in it, and where
    /// the element lies. What the element held is given up.
    ///
    /// Where no leaf holds a claim, a buffer nothing else holds is written
    /// here rather than called for, as [`Library::room`] does.
    ///
    /// # Panics
    /// If the layout was not said to be written over.
    pub(super) fn replace(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        index: ValueId,
    ) -> [ValueId; 3] {
        let own = self.routines[&(Growth::Replace, key(element))];
        let owned = if self.giving == SmallPaths::Call
            || element.packed.managed().count() > INLINE_GIVING
        {
            b.call_one(own, &[buffer, start, len, index])
        } else if element.packed.managed().next().is_some() {
            self.replace_existing(b, element, BufferSlice::new(buffer, start, len), index)
        } else {
            let refs = b.load(Width::Word, buffer, Offset::Words(1));
            let one = number(b, 1);
            let alone = b.compare(Relation::Equal, refs, one);
            b.if_(
                alone,
                &[A],
                |b| b.yield_(&[buffer]),
                |b| {
                    let fresh = b.call_one(own, &[buffer, start, len, index]);
                    b.yield_(&[fresh]);
                },
            )[0]
        };
        let zero = number(b, 0);
        let front = self.started(
            b,
            element,
            BufferSlice::new(buffer, start, len),
            owned,
            zero,
        );
        let at = b.binary(Binary::Add, front, index);
        let written = self.element(b, owned, element.packed, at);
        [owned, front, written]
    }

    /// The buffer to write element `index` of the sequence in, whose
    /// leaves hold claims: in a buffer nothing else holds, what the element
    /// held is given up here, leaf by leaf as its layout says, rather than
    /// by the routine walking a descriptor; a shared buffer is copied by
    /// the routine, which gives up the copy's.
    fn replace_existing(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        index: ValueId,
    ) -> ValueId {
        let own = self.routines[&(Growth::Replace, key(element))];
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        let leaves: Vec<(u64, u64)> = element.packed.managed().collect();
        b.if_(
            alone,
            &[A],
            |b| {
                let at = b.binary(Binary::Add, start, index);
                let place = self.element(b, buffer, element.packed, at);
                for (&(offset, kind), &last) in leaves.iter().zip(&element.held.leaves) {
                    let bytes = number(b, offset);
                    let leaf = byte_offset(b, place, bytes);
                    let known = b.load(Width::Word, leaf, Offset::Words(0));
                    self.claims.release(b, kind, known, last);
                }
                b.yield_(&[buffer]);
            },
            |b| {
                let fresh = b.call_one(own, &[buffer, start, len, index]);
                b.yield_(&[fresh]);
            },
        )[0]
    }

    /// The same, where nothing else holds the buffer, which is known before
    /// the program runs: written where it lies, and nothing asked.
    pub(super) fn replace_unique(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, .. }: BufferSlice,
        index: ValueId,
    ) -> [ValueId; 3] {
        let at = b.binary(Binary::Add, start, index);
        let written = self.element(b, buffer, element.packed, at);
        [buffer, start, written]
    }

    /// The sequence of `len` from `start` of `buffer`, whose claim this
    /// takes, in a buffer nothing else holds: the same one where that is
    /// so, and otherwise a copy, as replacing an element would make. The
    /// buffer and where the sequence starts in it.
    pub(super) fn own(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 2] {
        let own = self.routines[&(Growth::Replace, key(element))];
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        let zero = number(b, 0);
        let owned = b.if_(
            alone,
            &[A, W],
            |b| b.yield_(&[buffer, start]),
            |b| {
                let fresh = b.call_one(own, &[buffer, start, len, zero]);
                let front = self.started(
                    b,
                    element,
                    BufferSlice::new(buffer, start, len),
                    fresh,
                    zero,
                );
                b.yield_(&[fresh, front]);
            },
        );
        [owned[0], owned[1]]
    }

    /// [`Self::own`], for scalar elements to be appended after: a copy is
    /// made as appending makes one, at the start of its room.
    pub(super) fn own_to_append(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 2] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        let zero = number(b, 0);
        let owned = b.if_(
            alone,
            &[A, W],
            |b| b.yield_(&[buffer, start]),
            |b| {
                let fresh = b.call_one(after, &[buffer, start, len, zero]);
                b.yield_(&[fresh, zero]);
            },
        );
        [owned[0], owned[1]]
    }

    /// The `count` elements from `from_start` of `from`, last first, put
    /// before the sequence of `len` from `start` of `buffer`, the claims to
    /// both of which this takes: the buffer and where the joined sequence
    /// starts. Put before nothing, a `from` nothing else holds is turned
    /// round where it lies, so a walk building its result backwards and
    /// turning it round at the end builds one buffer, not two.
    ///
    /// # Panics
    /// If the layout was not said to be prepended to.
    pub(super) fn prepend(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        BufferSlice {
            buffer: from,
            start: from_start,
            len: count,
        }: BufferSlice,
    ) -> [ValueId; 2] {
        let copies = self.copies.expect("growing by a sequence copies one");
        let from_run = BufferSlice::new(from, from_start, count);
        let turned = in_place(b, BufferSlice::new(buffer, start, len), from_run);
        let joined = b.if_(
            turned,
            &[A, W],
            |b| {
                if self.copied_width(element.packed).is_some() {
                    self.turn(b, element.packed, from_run);
                } else {
                    let first = self.element(b, from, element.packed, from_start);
                    let stride = number(b, element.packed.size);
                    b.call(copies.reverse, &[first, count, stride]);
                }
                b.call(element.held.buffer, &[buffer]);
                b.yield_(&[from, from_start]);
            },
            |b| {
                let joined =
                    self.prepend_copied(b, element, BufferSlice::new(buffer, start, len), from_run);
                b.yield_(&joined);
            },
        );
        [joined[0], joined[1]]
    }

    /// Reverse copying avoids building a second sequence just to prepend it.
    pub(super) fn prepend_copied(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        BufferSlice {
            buffer: from,
            start: from_start,
            len: count,
        }: BufferSlice,
    ) -> [ValueId; 2] {
        let copies = self.copies.expect("growing by a sequence copies one");
        let routine = self.routines[&(Growth::Prepend, key(element))];
        let room = b.call_one(routine, &[buffer, start, len, count]);
        let front = self.started(
            b,
            element,
            BufferSlice::new(buffer, start, len),
            room,
            count,
        );
        let into = self.element(b, room, element.packed, front);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = self.element(b, from, element.packed, last);
        if let Some(width) = self.copied_width(element.packed) {
            copy_run(
                b,
                width,
                element.packed.size,
                BufferMove::new(last, count, into),
                CopyOrder::Reverse,
            );
        } else {
            let stride = number(b, element.packed.size);
            b.call(copies.copy_reversed, &[last, into, count, stride]);
            if let Some(walkers) = self.walkers.get(&key(element)) {
                b.call(walkers.claim, &[into, count]);
            }
        }
        b.call(element.held.buffer, &[from]);
        [room, front]
    }

    pub(super) fn copied_width(&self, element: &Packed) -> Option<Width> {
        if self.giving == SmallPaths::Call
            || self.word_bits < 64
            || element.managed().next().is_some()
        {
            return None;
        }
        scalar_width(element.size, self.word_bits)
    }

    /// A prepend of runs of one buffer, whose one claim for the two this
    /// takes, that is not turned where it lies, for an element
    /// [`Library::copied_width`] gives a width: a fresh buffer with room
    /// before, as
    /// growing one makes, holding the front last first and the rest after
    /// it, each copied here, and the claim given up. Nothing need be
    /// claimed again first, as [`Library::prepend_copied`] needs, since
    /// nothing is written in the buffer the runs are read from.
    pub(super) fn prepend_fresh(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        BufferSlice {
            start: from_start,
            len: count,
            ..
        }: BufferSlice,
    ) -> [ValueId; 2] {
        let width = self
            .copied_width(element.packed)
            .expect("a fresh buffer is filled here only for an element copied here");
        let total = b.binary(Binary::Add, len, count);
        let room = room_for(b, total, element.packed);
        let Destination { fresh, capacity } = self.runtime.destination(
            b,
            room,
            ElementLayout {
                element,
                walkers: None,
                word_bits: self.word_bits,
            },
        );
        let front = b.binary(Binary::Sub, capacity, total);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = self.element(b, buffer, element.packed, last);
        let into = self.element(b, fresh, element.packed, front);
        copy_run(
            b,
            width,
            element.packed.size,
            BufferMove::new(last, count, into),
            CopyOrder::Reverse,
        );
        let rest = self.element(b, buffer, element.packed, start);
        let after = b.binary(Binary::Add, front, count);
        let after = self.element(b, fresh, element.packed, after);
        copy_run(
            b,
            width,
            element.packed.size,
            BufferMove::new(rest, len, after),
            CopyOrder::Forward,
        );
        let last = element.held.last();
        self.claims.release(b, super::packing::BUFFER, buffer, last);
        [fresh, front]
    }

    pub(super) fn own_front(
        b: &mut Builder<'_>,
        BufferSlice { buffer, start, .. }: BufferSlice,
        BufferSlice {
            start: from_start,
            len: count,
            ..
        }: BufferSlice,
    ) -> ValueId {
        let past = b.binary(Binary::Add, from_start, count);
        let adjoining = b.compare(Relation::Equal, past, start);
        b.both(adjoining, |b| {
            let refs = b.load(Width::Word, buffer, Offset::Words(1));
            let one = number(b, 1);
            b.compare(Relation::Equal, refs, one)
        })
    }

    /// The `count` elements from `from_start` of `buffer` turned round
    /// where they lie: an element of one word, a number or a handle, is
    /// exchanged a word at a time here, as a few are, a flip of a short
    /// front costing less than the call, and so is any other
    /// [`Library::copied_width`] gives a width; any other through the
    /// routine.
    pub(super) fn turn(
        &self,
        b: &mut Builder<'_>,
        element: &Packed,
        BufferSlice {
            buffer,
            start: from_start,
            len: count,
        }: BufferSlice,
    ) {
        let first = self.element(b, buffer, element, from_start);
        let width = if element.size == u64::from(self.word_bits / 8) {
            Width::Word
        } else if let Some(width) = self.copied_width(element) {
            width
        } else {
            let copies = self.copies.expect("growing by a sequence copies one");
            let stride = number(b, element.size);
            b.call(copies.reverse, &[first, count, stride]);
            return;
        };
        // An empty sequence leaves the last index below the first, avoiding an
        // extra join.
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let at = b.binary(Binary::Sub, past, one);
        let last = self.element(b, buffer, element, at);
        let stride = number(b, element.size);
        b.loop_(&[first, last], &[], |b, state| {
            let (low, high) = (b.convert(W, state[0]), b.convert(W, state[1]));
            let met = b.compare(Relation::Less, low, high);
            b.exit_unless(met, |b| b.break_(&[]));
            let known = b.load(width, state[0], Offset::Words(0));
            let other = b.load(width, state[1], Offset::Words(0));
            b.store(width, state[0], Offset::Words(0), other);
            b.store(width, state[1], Offset::Words(0), known);
            let low = b.binary(Binary::Add, low, stride);
            let high = b.binary(Binary::Sub, high, stride);
            let next = [b.convert(A, low), b.convert(A, high)];
            b.continue_(&next);
        });
    }

    /// The sequence `first` followed by `then`, each a buffer, a start and
    /// a length, whose buffers' claims this takes: the other where one is
    /// empty, the first written after where its buffer has room and nothing
    /// else holds it, and otherwise both copied to the start of a buffer
    /// with room after. The buffer and where the joined sequence starts.
    ///
    /// Where the layout has a join routine, that is called instead, and it
    /// also writes the first before the second where nothing else holds the
    /// second and it has room before or is strictly longer, so a sequence built
    /// by joining pieces before it is copied a bounded number of times.
    ///
    /// Where `run` says both are held in the same buffer value, as
    /// `out.concat(out.drop(k).take(n))` holds them, the join is written
    /// out as [`Library::joined_run`] does it.
    ///
    /// # Panics
    /// If the layout was not said to be extended.
    pub(super) fn extend(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        first: BufferSlice,
        then: BufferSlice,
        join: JoinBuffer,
    ) -> [ValueId; 2] {
        match self.routines.get(&(Growth::Join, key(element))) {
            Some(&routine) if matches!(join, JoinBuffer::Separate) => {
                let args = [
                    first.buffer,
                    first.start,
                    first.len,
                    then.buffer,
                    then.start,
                    then.len,
                ];
                let joined = b.call(routine, &args);
                [joined[0], joined[1]]
            }
            _ => {
                let joining = match join {
                    JoinBuffer::Shared => Joining::Run,
                    JoinBuffer::Separate => Joining::After,
                };
                self.extended(b, element, first, then, joining)
            }
        }
    }

    /// [`Library::extend`] written out, `joining` saying how two sequences
    /// neither of which is empty are joined.
    fn extended(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice {
            buffer: first,
            start: first_start,
            len: first_len,
        }: BufferSlice,
        BufferSlice {
            buffer: then,
            start: then_start,
            len: then_len,
        }: BufferSlice,
        joining: Joining,
    ) -> [ValueId; 2] {
        let zero = number(b, 0);
        let no_first = b.compare(Relation::Equal, first_len, zero);
        let joined = b.if_(
            no_first,
            &[A, W],
            |b| {
                b.call(element.held.buffer, &[first]);
                b.yield_(&[then, then_start]);
            },
            |b| {
                let no_then = b.compare(Relation::Equal, then_len, zero);
                let joined = b.if_(
                    no_then,
                    &[A, W],
                    |b| {
                        b.call(element.held.buffer, &[then]);
                        b.yield_(&[first, first_start]);
                    },
                    |b| {
                        let first = BufferSlice::new(first, first_start, first_len);
                        let then = BufferSlice::new(then, then_start, then_len);
                        let joined = match joining {
                            Joining::After => self.joined(b, element, first, then),
                            Joining::Either => self.joined_either(b, element, first, then),
                            Joining::Run => self.joined_run(b, element, first, then),
                        };
                        b.yield_(&joined);
                    },
                );
                b.yield_(&joined);
            },
        );
        [joined[0], joined[1]]
    }

    /// Room for one element of `element` after the sequence of `len` from
    /// `start` of `buffer`, whose claim this takes: a buffer nothing else
    /// holds, where the longer sequence starts in it, and the element to be
    /// written. One nothing else holds with room after is written in place;
    /// otherwise the sequence is copied to the start of one with room.
    ///
    /// # Panics
    /// If the layout was not said to be extended.
    pub(super) fn after(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
    ) -> [ValueId; 3] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let one = number(b, 1);
        let [room, front] = if element.packed.managed().next().is_some() {
            let room = b.call_one(after, &[sequence.buffer, sequence.start, sequence.len, one]);
            [room, kept_start(b, sequence.buffer, room, sequence.start)]
        } else {
            // The inline path requires scalar elements and an unshared buffer
            // with spare space.
            let refs = b.load(Width::Word, sequence.buffer, Offset::Words(1));
            let alone = b.compare(Relation::Equal, refs, one);
            let both = b.both(alone, |b| has_room_after(b, sequence));
            in_place_or_after(b, Growing { after, one }, sequence, both)
        };
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = self.element(b, room, element.packed, end);
        [room, front, into]
    }

    /// [`Self::after`], for scalar elements in a buffer known to be one
    /// nothing else holds, so nothing asks.
    pub(super) fn after_unique(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
    ) -> [ValueId; 3] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let one = number(b, 1);
        let room = has_room_after(b, sequence);
        let [room, front] = in_place_or_after(b, Growing { after, one }, sequence, room);
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = self.element(b, room, element.packed, end);
        [room, front, into]
    }

    /// A buffer nothing else holds with room for `count` more elements of
    /// `element`, which hold no claims, at `end` of the sequence, whose
    /// claim this takes; and where the sequence starts in it.
    ///
    /// A buffer moved to is asked for at half what is needed, since one is
    /// made with as much room again as it is asked for, and the count is
    /// all this loop adds. A sequence longer than the count is given as
    /// much room again as it has instead: it may be passed here time after
    /// time, and room for the count alone would copy it whole each time.
    pub(super) fn reserved(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        count: ValueId,
        end: super::reserved::End,
    ) -> [ValueId; 2] {
        let back = end == super::reserved::End::Back;
        let placed = if back { Placed::AtStart } else { Placed::AtEnd };
        let grow = self.grows[&(placed, key(element))];
        let one = number(b, 1);
        let moved = |b: &mut Builder<'_>| {
            let total = b.binary(Binary::Add, len, count);
            let rounded = b.binary(Binary::Add, total, one);
            let half = b.shift(W, super::Direction::Down, rounded, 1);
            let doubles = b.compare(Relation::Less, half, len);
            let asked = b.if_(doubles, &[W], |b| b.yield_(&[len]), |b| b.yield_(&[half]))[0];
            let fresh = b.call_one(grow, &[buffer, start, len, asked]);
            let front = if back {
                number(b, 0)
            } else {
                let capacity = b.load(Width::Word, fresh, Offset::Words(CAPACITY));
                b.binary(Binary::Sub, capacity, len)
            };
            b.yield_(&[fresh, front]);
        };
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let crowded = b.if_(
            alone,
            &[W],
            |b| {
                let short = if back {
                    let capacity = b.load(Width::Word, buffer, Offset::Words(CAPACITY));
                    let end = b.binary(Binary::Add, start, len);
                    let past = b.binary(Binary::Add, end, count);
                    b.compare(Relation::Less, capacity, past)
                } else {
                    b.compare(Relation::Less, start, count)
                };
                b.yield_(&[short]);
            },
            |b| b.yield_(&[one]),
        )[0];
        let result = b.if_(crowded, &[A, W], moved, |b| b.yield_(&[buffer, start]));
        [result[0], result[1]]
    }

    /// Two sequences neither of which is empty, joined as
    /// [`Library::extend`] joins them.
    fn joined(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice {
            buffer: first,
            start: first_start,
            len: first_len,
        }: BufferSlice,
        BufferSlice {
            buffer: then,
            start: then_start,
            len: then_len,
        }: BufferSlice,
    ) -> [ValueId; 2] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let room = b.call_one(after, &[first, first_start, first_len, then_len]);
        let start = kept_start(b, first, room, first_start);
        let end = b.binary(Binary::Add, start, first_len);
        let into = self.element(b, room, element.packed, end);
        let from = self.element(b, then, element.packed, then_start);
        self.copy(b, element, BufferMove::new(from, then_len, into));
        b.call(element.held.buffer, &[then]);
        [room, start]
    }

    /// Two sequences neither of which is empty, held in the same buffer
    /// value, joined as [`Library::extend`] joins them.
    ///
    /// Where the second is a run of the first, as
    /// `out.concat(out.drop(k).take(n))` is, its claim is given up
    /// first, which never frees the buffer, since the first holds it too;
    /// so where nothing else holds the buffer the first is written after
    /// where it lies, its run read from before where the writing starts,
    /// rather than the whole of it copied because two claims hold it. Where
    /// the first is copied to a new buffer, its run is read from the copy.
    fn joined_run(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice {
            buffer: first,
            start: first_start,
            len: first_len,
        }: BufferSlice,
        BufferSlice {
            buffer: then,
            start: then_start,
            len: then_len,
        }: BufferSlice,
    ) -> [ValueId; 2] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let inside = run_of(
            b,
            BufferSlice::new(first, first_start, first_len),
            BufferSlice::new(then, then_start, then_len),
        );
        Self::release_where(
            b,
            inside,
            ClaimRelease::WhenTrue,
            (element.held.buffer, then),
        );
        let room = b.call_one(after, &[first, first_start, first_len, then_len]);
        let start = kept_start(b, first, room, first_start);
        let end = b.binary(Binary::Add, start, first_len);
        let into = self.element(b, room, element.packed, end);
        let source = b.if_(
            inside,
            &[A, W],
            |b| {
                let offset = b.binary(Binary::Sub, then_start, first_start);
                let at = b.binary(Binary::Add, start, offset);
                b.yield_(&[room, at]);
            },
            |b| b.yield_(&[then, then_start]),
        );
        let from = self.element(b, source[0], element.packed, source[1]);
        self.copy(b, element, BufferMove::new(from, then_len, into));
        Self::release_where(
            b,
            inside,
            ClaimRelease::WhenFalse,
            (element.held.buffer, then),
        );
        [room, start]
    }

    /// Give up `buffer`'s claim, by `release`, where `condition` is `yes`.
    fn release_where(
        b: &mut Builder<'_>,
        condition: ValueId,
        release_on: ClaimRelease,
        (release, buffer): (FunctionId, ValueId),
    ) {
        let release = |b: &mut Builder<'_>| {
            b.call(release, &[buffer]);
            b.yield_(&[]);
        };
        match release_on {
            ClaimRelease::WhenTrue => b.if_(condition, &[], release, |b| b.yield_(&[])),
            ClaimRelease::WhenFalse => b.if_(condition, &[], |b| b.yield_(&[]), release),
        };
    }

    /// Two sequences neither of which is empty, the second grown at its
    /// front where the first has no room after it, nothing else holds the
    /// second, and the second has room before or is strictly longer: a long
    /// sequence built by joining pieces before it grows at its front, as
    /// one built by joining pieces after it grows at its end.
    fn joined_either(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        first: BufferSlice,
        then: BufferSlice,
    ) -> [ValueId; 2] {
        let one = number(b, 1);
        let refs = b.load(Width::Word, first.buffer, Offset::Words(1));
        let first_alone = b.compare(Relation::Equal, refs, one);
        let end = b.binary(Binary::Add, first.start, first.len);
        let after = b.both(first_alone, |b| {
            let past = b.binary(Binary::Add, end, then.len);
            let short = self.is_short(b, first.buffer, element.packed, past);
            b.binary(Binary::Sub, one, short)
        });
        let joined = b.if_(
            after,
            &[A, W],
            |b| {
                // Slots holding claims are claimed by the extending routine.
                if element.packed.managed().next().is_some() {
                    let joined = self.joined(b, element, first, then);
                    b.yield_(&joined);
                    return;
                }
                let into = self.element(b, first.buffer, element.packed, end);
                let from = self.element(b, then.buffer, element.packed, then.start);
                let moved = BufferMove::new(from, then.len, into);
                self.copy(b, element, moved);
                b.call(element.held.buffer, &[then.buffer]);
                b.yield_(&[first.buffer, first.start]);
            },
            |b| {
                let joined = self.joined_elsewhere(b, element, first, then);
                b.yield_(&joined);
            },
        );
        [joined[0], joined[1]]
    }

    /// `first` and `then` joined where `first` has no room after it: before
    /// `then`, where nothing else holds that and it has room or is the
    /// longer, and otherwise in a copy of `first` with room.
    fn joined_elsewhere(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        first: BufferSlice,
        then: BufferSlice,
    ) -> [ValueId; 2] {
        let one = number(b, 1);
        let zero = number(b, 0);
        let refs = b.load(Width::Word, then.buffer, Offset::Words(1));
        let then_alone = b.compare(Relation::Equal, refs, one);
        let cramped = b.compare(Relation::Less, then.start, first.len);
        let roomy = b.binary(Binary::Sub, one, cramped);
        // Equal lengths extend the first sequence so streamed chunks grow one
        // end without leaving blocks of each size behind.
        let longer = b.compare(Relation::Less, first.len, then.len);
        let either = b.binary(Binary::Add, roomy, longer);
        let grows = b.compare(Relation::Less, zero, either);
        let before = b.binary(Binary::Mul, then_alone, grows);
        let joined = b.if_(
            before,
            &[A, W],
            |b| {
                let joined = self.joined_before(b, element, first, then);
                b.yield_(&joined);
            },
            |b| {
                let joined = self.joined(b, element, first, then);
                b.yield_(&joined);
            },
        );
        [joined[0], joined[1]]
    }

    /// `first` written before `then`, whose buffer nothing else holds: in
    /// room before it, or in a copy of it with room before.
    fn joined_before(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice {
            buffer: first,
            start: first_start,
            len: first_len,
        }: BufferSlice,
        BufferSlice {
            buffer: then,
            start: then_start,
            len: then_len,
        }: BufferSlice,
    ) -> [ValueId; 2] {
        let before = self.routines[&(Growth::Prepend, key(element))];
        let room = b.call_one(before, &[then, then_start, then_len, first_len]);
        let front = self.started(
            b,
            element,
            BufferSlice::new(then, then_start, then_len),
            room,
            first_len,
        );
        let into = self.element(b, room, element.packed, front);
        let from = self.element(b, first, element.packed, first_start);
        self.copy(b, element, BufferMove::new(from, first_len, into));
        b.call(element.held.buffer, &[first]);
        [room, front]
    }

    /// Copy `count` elements to `to`, in a buffer nothing else holds, taking
    /// another claim to what each holds.
    fn copy(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferMove { from, count, to }: BufferMove,
    ) {
        let stride = number(b, element.packed.size);
        let bytes = b.binary(Binary::Mul, count, stride);
        b.call(self.moving, &[from, to, bytes]);
        if let Some(walkers) = self.walkers.get(&key(element)) {
            b.call(walkers.claim, &[to, count]);
        }
    }

    pub(super) fn move_within(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
        BufferMove { from, count, to }: BufferMove,
    ) -> [ValueId; 2] {
        let [owned, front] = self.own(b, element, sequence);
        let read = b.binary(Binary::Add, front, from);
        let read = self.element(b, owned, element.packed, read);
        let written = b.binary(Binary::Add, front, to);
        let written = self.element(b, owned, element.packed, written);
        if let Some(width) = self.copied_width(element.packed) {
            copy_run(
                b,
                width,
                element.packed.size,
                BufferMove::new(read, count, written),
                CopyOrder::Forward,
            );
            return [owned, front];
        }
        let stride = number(b, element.packed.size);
        let bytes = b.binary(Binary::Mul, count, stride);
        b.call(self.moving, &[read, written, bytes]);
        [owned, front]
    }

    /// Where a sequence of `len` from `start` starts once `added` elements are
    /// put before it and its buffer has become `room`: `added` before, in the
    /// buffer it was, and otherwise as far from the new one's end as it is now
    /// long, which is where growing leaves it.
    fn started(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        room: ValueId,
        added: ValueId,
    ) -> ValueId {
        let was = b.convert(W, buffer);
        let is = b.convert(W, room);
        let same = b.compare(Relation::Equal, was, is);
        b.if_(
            same,
            &[W],
            |b| {
                let front = b.binary(Binary::Sub, start, added);
                b.yield_(&[front]);
            },
            |b| {
                let front = self.fresh_front(b, element, room, (len, added));
                b.yield_(&[front]);
            },
        )[0]
    }

    /// Whether `buffer` has no room for `past` elements of `element`.
    fn is_short(
        &self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        element: &Packed,
        past: ValueId,
    ) -> ValueId {
        match Header::of(element) {
            Header::Scalar => {
                let capacity = b.load(Width::Word, buffer, Offset::Words(CAPACITY));
                b.compare(Relation::Less, capacity, past)
            }
            Header::Described => is_short(b, buffer, element, (past, self.word_bits)),
        }
    }

    /// Where a sequence of `len` with `added` before it starts in `room`,
    /// a buffer just made with the sequence at its end: as far from the end
    /// as the two are long, which a buffer whose elements hold claims
    /// counts its slots from.
    fn fresh_front(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        room: ValueId,
        (len, added): (ValueId, ValueId),
    ) -> ValueId {
        match Header::of(element.packed) {
            Header::Scalar => {
                let capacity = b.load(Width::Word, room, Offset::Words(CAPACITY));
                let longer = b.binary(Binary::Add, len, added);
                b.binary(Binary::Sub, capacity, longer)
            }
            Header::Described => {
                let word = Slots::load(b, room);
                Slots::of(element.held, self.word_bits).bound(b, word)
            }
        }
    }

    pub(super) fn element(
        &self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        element: &Packed,
        index: ValueId,
    ) -> ValueId {
        let stride = number(b, element.size);
        element_at(b, buffer, stride, index, self.word_bits)
    }
}

fn run_of(
    b: &mut Builder<'_>,
    BufferSlice {
        start: first_start,
        len: first_len,
        ..
    }: BufferSlice,
    BufferSlice {
        start: then_start,
        len: then_len,
        ..
    }: BufferSlice,
) -> ValueId {
    let one = number(b, 1);
    let before = b.compare(Relation::Less, then_start, first_start);
    let from_first = b.binary(Binary::Sub, one, before);
    let first_end = b.binary(Binary::Add, first_start, first_len);
    let then_end = b.binary(Binary::Add, then_start, then_len);
    let past = b.compare(Relation::Less, first_end, then_end);
    let to_end = b.binary(Binary::Sub, one, past);
    b.binary(Binary::Mul, from_first, to_end)
}

/// Where a sequence of `start` in `buffer` starts once room after it is
/// made in `room`: where it did, in the same buffer, and at the start of a
/// new one it was copied to.
/// Whether the buffer has a slot after the sequence.
fn has_room_after(b: &mut Builder<'_>, BufferSlice { buffer, start, len }: BufferSlice) -> ValueId {
    let capacity = b.load(Width::Word, buffer, Offset::Words(CAPACITY));
    let end = b.binary(Binary::Add, start, len);
    b.compare(Relation::Less, end, capacity)
}

/// The extending routine, and the one element it is asked room for.
#[derive(Clone, Copy)]
struct Growing {
    after: FunctionId,
    one: ValueId,
}

/// The buffer and its start where `fits`, and otherwise one `after` makes
/// with room for one more, the sequence at its start.
fn in_place_or_after(
    b: &mut Builder<'_>,
    Growing { after, one }: Growing,
    BufferSlice { buffer, start, len }: BufferSlice,
    fits: ValueId,
) -> [ValueId; 2] {
    let result = b.if_(
        fits,
        &[A, W],
        |b| b.yield_(&[buffer, start]),
        |b| {
            let room = b.call_one(after, &[buffer, start, len, one]);
            let zero = number(b, 0);
            b.yield_(&[room, zero]);
        },
    );
    [result[0], result[1]]
}

fn kept_start(b: &mut Builder<'_>, buffer: ValueId, room: ValueId, start: ValueId) -> ValueId {
    let was = b.convert(W, buffer);
    let is = b.convert(W, room);
    let same = b.compare(Relation::Equal, was, is);
    b.if_(
        same,
        &[W],
        |b| b.yield_(&[start]),
        |b| {
            let zero = number(b, 0);
            b.yield_(&[zero]);
        },
    )[0]
}

/// What a program's buffers hold, and what gives each object up.
#[derive(Clone, Copy)]
pub(super) struct Objects<'a> {
    pub families: &'a Families,
    pub releases: &'a Releases,
    pub packed: &'a [Packed],
}

impl Objects<'_> {
    /// The shapes of the elements holding claims written to the buffers
    /// of `family`, in the order that numbers their variants.
    fn claimed(self, family: Family) -> impl Iterator<Item = ShapeId> {
        self.families
            .elements(family)
            .filter(move |shape| self.holds_claims(*shape))
    }

    fn holds_claims(self, shape: ShapeId) -> bool {
        self.packed[shape.index()].managed().next().is_some()
    }

    fn held(self, family: Family, shape: ShapeId) -> Held {
        let several = self.claimed(family).nth(1).is_some();
        let variant = self
            .claimed(family)
            .position(|claimed| claimed == shape)
            .filter(|_| several)
            .map(|at| u64::try_from(at).expect("a variant fits a word"));
        let leaves = self.packed[shape.index()]
            .leaves
            .iter()
            .enumerate()
            .filter(|(_, leaf)| leaf.kind != super::packing::SCALAR)
            .map(|(index, _)| {
                let index = u32::try_from(index).expect("a leaf index fits 32 bits");
                self.releases.of(self.families.child(family, shape, index))
            })
            .collect();
        // A buffer known to hold elements holding nothing is given up as
        // its block, whatever else its family's buffers hold.
        let of = family;
        let family = self.holds_claims(shape).then_some(family);
        let variant_bits = if several {
            let most = self.claimed(of).count() - 1;
            u16::try_from(usize::BITS - most.leading_zeros()).expect("a few bits")
        } else {
            0
        };
        Held {
            buffer: self.releases.of(family).routine,
            leaves,
            variant,
            variant_bits,
            marked: self
                .families
                .elements(of)
                .any(|shape| !self.holds_claims(shape)),
        }
    }
}

/// What gives up each family's buffers and what their elements hold, by
/// family and the shape of the elements.
type HeldElements = BTreeMap<(Family, ShapeId), Held>;

impl<'a> Objects<'a> {
    fn held_elements(self) -> HeldElements {
        let families = self.families;
        families
            .all()
            .flat_map(|family| families.elements(family).map(move |shape| (family, shape)))
            .map(|(family, shape)| ((family, shape), self.held(family, shape)))
            .collect()
    }

    fn element(self, held: &'a HeldElements, family: Family, shape: ShapeId) -> Element<'a> {
        Element {
            packed: &self.packed[shape.index()],
            held: &held[&(family, shape)],
        }
    }
}

/// The routines walking the claims of each layout of element that holds
/// any.
fn define_all_walkers(
    program: &mut Program,
    runtime: Runtime,
    objects: Objects<'_>,
    held: &HeldElements,
) -> BTreeMap<Key, Walkers> {
    let mut walkers = BTreeMap::new();
    let mut takers = BTreeMap::new();
    for &(family, shape) in held.keys() {
        let element = objects.element(held, family, shape);
        if !objects.holds_claims(shape) || walkers.contains_key(&key(element)) {
            continue;
        }
        let n = takers.len();
        let takers = *takers
            .entry(element.taken())
            .or_insert_with(|| define_takers(program, runtime, element, n));
        let defined = define_walkers(program, runtime, element, (walkers.len(), takers));
        walkers.insert(key(element), defined);
    }
    walkers
}

/// Define each routine `objects` declares to give up buffers.
fn define_releases(
    program: &mut Program,
    runtime: Runtime,
    objects: Objects<'_>,
    (held, walkers): (&HeldElements, &BTreeMap<Key, Walkers>),
) {
    for &(release, family) in objects.releases.buffers() {
        let elements: Vec<Counted<'_>> = objects
            .claimed(family)
            .map(|shape| {
                let element = objects.element(held, family, shape);
                let walkers = walkers[&key(element)];
                Counted { element, walkers }
            })
            .collect();
        let scalars = objects
            .families
            .elements(family)
            .any(|shape| !objects.holds_claims(shape));
        define_release(program, runtime, release, (&elements, scalars));
    }
}

/// Define the routines that give up buffers, which `objects` declares, and
/// those that grow the sequences `needed` names: each a way of growing, the
/// family of the buffer and the shape of its elements.
pub(super) fn append(
    program: &mut Program,
    naturals: &NaturalLibrary,
    claims: Claims,
    objects: Objects<'_>,
    needed: &[(Growth, Family, ShapeId)],
    config: super::natural::Config,
) -> Library {
    let word_bits = config.word_bits;
    let runtime = Runtime {
        claims,
        block: naturals.release,
        allocate: naturals.require(Helper::Allocate),
        extend: extend_where_appended(program, naturals, needed),
        small: (config.heap.is_requested() && word_bits == 64)
            .then(|| scalar_workspace(program, naturals.require(Helper::Allocate))),
        moving: define_move(program, word_bits, config.word_access),
        word_bits,
    };
    let held = objects.held_elements();
    let walkers = define_all_walkers(program, runtime, objects, &held);
    define_releases(program, runtime, objects, (&held, &walkers));
    let elements: Vec<(Growth, Element<'_>)> = needed
        .iter()
        .map(|&(growth, family, shape)| (growth, objects.element(&held, family, shape)))
        .collect();
    let growths = define_growths(program, runtime, &walkers, &elements);
    let mut library = Library {
        held: BTreeMap::new(),
        walkers,
        copies: copies_needed(program, runtime, &growths.routines),
        routines: growths.routines,
        grows: growths.grows,
        moving: runtime.moving,
        word_bits,
        claims: runtime.claims,
        giving: SmallPaths::from_config(config),
        runtime,
    };
    for (n, &element) in growths.joins.iter().enumerate() {
        let id = define_join(program, &library, element, n);
        library.routines.insert((Growth::Join, key(element)), id);
    }
    drop(elements);
    library.held = held;
    library
}

/// `nat.extend`, where a sequence grows at its end and the heap grows.
fn extend_where_appended(
    program: &mut Program,
    naturals: &NaturalLibrary,
    needed: &[(Growth, Family, ShapeId)],
) -> Option<FunctionId> {
    needed
        .iter()
        .any(|(growth, ..)| matches!(growth, Growth::Extend | Growth::Join))
        .then(|| naturals.define_extend(program))
        .flatten()
}

struct GrowthRoutines<'a> {
    routines: BTreeMap<(Growth, Key), FunctionId>,
    grows: BTreeMap<(Placed, Key), FunctionId>,
    joins: Vec<Element<'a>>,
}

fn define_growths<'a>(
    program: &mut Program,
    runtime: Runtime,
    walkers: &BTreeMap<Key, Walkers>,
    needed: &[(Growth, Element<'a>)],
) -> GrowthRoutines<'a> {
    let mut routines = BTreeMap::new();
    let mut grows = BTreeMap::new();
    let mut joins: Vec<Element<'a>> = Vec::new();
    for &(growth, element) in needed {
        let growths: &[Growth] = if growth == Growth::Join {
            if !joins.iter().any(|&joined| key(joined) == key(element)) {
                joins.push(element);
            }
            &[Growth::Extend, Growth::Prepend]
        } else {
            &[growth]
        };
        for &growth in growths {
            let key = (growth, key(element));
            if routines.contains_key(&key) {
                continue;
            }
            let layout = ElementLayout {
                element,
                walkers: walkers.get(&key.1).copied(),
                word_bits: runtime.word_bits(),
            };
            let n = routines.len();
            let grow = *grows
                .entry((Placed::of(growth), key.1.clone()))
                .or_insert_with(|| declare_grow(program, growth, layout, runtime, n));
            let numbered = Numbered { n, grow };
            let id = define_growth(program, growth, layout, runtime, numbered);
            routines.insert(key, id);
        }
    }
    GrowthRoutines {
        routines,
        grows,
        joins,
    }
}

/// The copies the growth `routines` call, where any grows by another
/// sequence's elements.
fn copies_needed(
    program: &mut Program,
    runtime: Runtime,
    routines: &BTreeMap<(Growth, Key), FunctionId>,
) -> Option<Copies> {
    // Only prepending needs a reverse copy.
    let reversed: Vec<u64> = routines
        .keys()
        .filter(|(growth, _)| *growth == Growth::Prepend)
        .map(|(_, key)| key.0)
        .collect();
    routines
        .keys()
        .any(|(growth, _)| matches!(growth, Growth::Prepend | Growth::Extend))
        .then(|| define_copies(program, runtime, &reversed))
}

/// The join can prepend to the second buffer when it is cheaper to reuse it.
fn define_join(
    program: &mut Program,
    library: &Library,
    element: Element<'_>,
    n: usize,
) -> FunctionId {
    let id = program.declare(&format!("seq.join.{n}"), &[A, W, W, A, W, W], &[A, W]);
    program.define(id, |b, args| {
        let first = BufferSlice::new(args[0], args[1], args[2]);
        let then = BufferSlice::new(args[3], args[4], args[5]);
        let joined = library.extended(b, element, first, then, Joining::Either);
        b.ret(&joined);
    });
    id
}

fn declare_grow(
    program: &mut Program,
    growth: Growth,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    n: usize,
) -> FunctionId {
    let id = program.declare(&format!("seq.grow.{n}"), &[A, W, W, W], &[A]);
    define_grow(program, id, layout, runtime, Placed::of(growth));
    id
}

/// A growth routine's number, and what it calls for a larger buffer.
struct Numbered {
    n: usize,
    grow: FunctionId,
}

fn define_growth(
    program: &mut Program,
    growth: Growth,
    layout: ElementLayout<'_>,
    runtime: Runtime,
    Numbered { n, grow }: Numbered,
) -> FunctionId {
    match growth {
        Growth::Push => {
            let id = program.declare(&format!("seq.reserve.{n}"), &[A, W, W], &[A]);
            define_reserve(program, id, layout, grow);
            id
        }
        Growth::Prepend => {
            let id = program.declare(&format!("seq.room.{n}"), &[A, W, W, W], &[A]);
            define_room(program, id, layout, grow);
            id
        }
        Growth::Extend => {
            let id = program.declare(&format!("seq.after.{n}"), &[A, W, W, W], &[A]);
            define_after(program, id, layout, runtime, grow);
            id
        }
        Growth::Replace => {
            let id = program.declare(&format!("seq.own.{n}"), &[A, W, W, W], &[A]);
            define_own(program, id, layout, runtime, grow);
            id
        }
        Growth::Join => unreachable!("the join routine must be built from its callees"),
    }
}
