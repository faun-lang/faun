//! Runtime support for sequence buffers.
//! A slice shares its buffer and can change its start and length without
//! copying.
//! The buffer shares the natural allocator header, and word 2 is capacity.
//! Where elements hold claims, word 2 is zero, words 3 and 4 bound the
//! slots counted as holding them, word 5 is the descriptor address, or
//! zero in the image, and word 6 is the capacity.
//! Elements follow in [`super::packing`] layout: see [`Header`].
//! A sequence that is an element lies in a slot of three words: its buffer,
//! start and length, or, for a short one of bytes that nothing else holds,
//! the bytes themselves, the slot's last byte their count with its top bit
//! set. One read out of such a slot is a view of the slot's buffer.
//! Only an unshared buffer permits writes in place.
//! Growth at the front copies the sequence to the end of the new buffer.
//! At least [`MINIMUM_CAPACITY`] elements keep copying bounded over repeated
//! pushes.

mod runtime;
use runtime::alone;
use runtime::alone_before;
use runtime::copy_run;
use runtime::define_after;
use runtime::define_claims;
use runtime::define_copies;
use runtime::define_grow;
use runtime::define_move;
use runtime::define_own;
use runtime::define_release;
use runtime::define_reserve;
use runtime::define_room;
use runtime::element_at;
use runtime::in_place;
use runtime::scalar_width;
use runtime::scalar_workspace;
use runtime::{CopyOrder, Destination, ElementClaims, ElementLayout, Runtime, room_for};
pub(super) use runtime::{acquire_input, allocate, input_storage};

use std::collections::BTreeMap;

use super::cell::{Claims, byte_offset, number, text_is_inline};
use super::natural::{Helper, Library as NaturalLibrary, SmallPaths, WordAccess};
use super::packing::{BUFFER, HeldKinds, NATURAL, Packed, TEXT, inline_bytes};
use super::{
    Binary, BufferMove, BufferSlice, Builder, Class, DataId, FunctionId, Offset, Program, Relation,
    ValueId, Width,
};

const A: Class = Class::Address;
const W: Class = Class::Word;

const CAPACITY: i32 = 2;
const LOW: i32 = 3;
const HIGH: i32 = 4;
const DESCRIPTOR: i32 = 5;

/// What lies before a buffer's elements. The release knows no layout, so
/// the capacity's word says which header a buffer has: zero, which no
/// buffer of scalars made as the program runs has room for, is one whose
/// elements hold claims.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Header {
    /// The allocator's size and count, and the capacity.
    Scalar,
    /// Those with zero for the capacity, the slots counted as holding
    /// claims, the descriptor, and the capacity. A sequence of bytes read
    /// out of a slot holding it is a view of such a buffer, read as one of
    /// scalars, and so finds no room after itself.
    Described,
}

const DESCRIBED_CAPACITY: i32 = 6;

impl Header {
    pub(super) fn of(element: &Packed) -> Self {
        if element.managed().next().is_some() {
            Self::Described
        } else {
            Self::Scalar
        }
    }

    pub(super) const fn words(self) -> u64 {
        match self {
            Self::Scalar => 3,
            Self::Described => 7,
        }
    }

    /// The header of a buffer laid out in the image holding `count`
    /// elements: immortal, so nothing writes it, frees it or reads a
    /// descriptor from it, and a copy's elements, immortal too, take no
    /// claims.
    pub(super) fn known(self, count: u64, word_bits: u16) -> Vec<u64> {
        let immortal = u64::MAX >> (64 - word_bits);
        match self {
            Self::Scalar => vec![0, immortal, count],
            Self::Described => vec![0, immortal, 0, 0, count, 0, count],
        }
    }

    fn capacity(self, b: &mut Builder<'_>, buffer: ValueId) -> ValueId {
        let at = match self {
            Self::Scalar => CAPACITY,
            Self::Described => DESCRIBED_CAPACITY,
        };
        b.load(Width::Word, buffer, Offset::Words(at))
    }

    fn store_capacity(self, b: &mut Builder<'_>, buffer: ValueId, capacity: ValueId) {
        match self {
            Self::Scalar => b.store(Width::Word, buffer, Offset::Words(CAPACITY), capacity),
            Self::Described => {
                let zero = number(b, 0);
                b.store(Width::Word, buffer, Offset::Words(CAPACITY), zero);
                b.store(
                    Width::Word,
                    buffer,
                    Offset::Words(DESCRIBED_CAPACITY),
                    capacity,
                );
            }
        }
    }

    /// One where `buffer` is not one of scalars.
    fn is_described(b: &mut Builder<'_>, buffer: ValueId) -> ValueId {
        let word = b.load(Width::Word, buffer, Offset::Words(CAPACITY));
        let zero = number(b, 0);
        b.compare(Relation::Equal, word, zero)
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

/// Above this limit, a call walks the descriptor to release the old element.
const INLINE_GIVING: usize = 2;

type Key = (u64, Vec<(u64, u64)>);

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
    pub release: FunctionId,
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
    /// `seq.slot(buffer, start, len)`: the three words a slot holds of a
    /// short sequence of bytes.
    slot: Option<FunctionId>,
}

#[derive(Clone, Copy)]
struct Copies {
    copy: FunctionId,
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

fn key(element: &Packed) -> Key {
    (element.size, element.managed().collect())
}

impl Library {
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
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 2] {
        let reserve = self.routines[&(Growth::Push, key(element))];
        let one = number(b, 1);
        if element.managed().next().is_some() {
            let room = b.call_one(reserve, &[buffer, start, len]);
            let front = Self::started(b, element, BufferSlice::new(buffer, start, len), room, one);
            return [room, front];
        }
        let alone = alone_before(b, self.claims, element, buffer);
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
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
        index: ValueId,
    ) -> [ValueId; 3] {
        let own = self.routines[&(Growth::Replace, key(element))];
        let owned = if self.giving == SmallPaths::Call || element.managed().count() > INLINE_GIVING
        {
            b.call_one(own, &[buffer, start, len, index])
        } else if element.managed().next().is_some() {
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
        let front = Self::started(
            b,
            element,
            BufferSlice::new(buffer, start, len),
            owned,
            zero,
        );
        let at = b.binary(Binary::Add, front, index);
        let written = self.element(b, owned, element, at);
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
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
        index: ValueId,
    ) -> ValueId {
        let own = self.routines[&(Growth::Replace, key(element))];
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        let leaves: Vec<(u64, u64)> = element.managed().collect();
        b.if_(
            alone,
            &[A],
            |b| {
                let at = b.binary(Binary::Add, start, index);
                let place = self.element(b, buffer, element, at);
                for &(offset, kind) in &leaves {
                    let bytes = number(b, offset);
                    let leaf = byte_offset(b, place, bytes);
                    let known = b.load(Width::Word, leaf, Offset::Words(0));
                    if kind == TEXT && element.holds_bytes_at(offset) {
                        let inline = text_is_inline(b, leaf, self.word_bits);
                        b.unless(inline, |b| self.claims.release(b, BUFFER, known));
                    } else {
                        let kind = if kind == TEXT { BUFFER } else { kind };
                        self.claims.release(b, kind, known);
                    }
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
        element: &Packed,
        BufferSlice { buffer, start, .. }: BufferSlice,
        index: ValueId,
    ) -> [ValueId; 3] {
        let at = b.binary(Binary::Add, start, index);
        let written = self.element(b, buffer, element, at);
        [buffer, start, written]
    }

    /// The sequence of `len` from `start` of `buffer`, whose claim this
    /// takes, in a buffer nothing else holds: the same one where that is
    /// so, and otherwise a copy, as replacing an element would make. The
    /// buffer and where the sequence starts in it.
    pub(super) fn own(
        &self,
        b: &mut Builder<'_>,
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 2] {
        let own = self.routines[&(Growth::Replace, key(element))];
        let alone = alone(b, buffer);
        let zero = number(b, 0);
        let owned = b.if_(
            alone,
            &[A, W],
            |b| b.yield_(&[buffer, start]),
            |b| {
                let fresh = b.call_one(own, &[buffer, start, len, zero]);
                let front = Self::started(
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
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 2] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let alone = alone(b, buffer);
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
        element: &Packed,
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
                if self.copied_width(element).is_some() {
                    self.turn(b, element, from_run);
                } else {
                    let first = self.element(b, from, element, from_start);
                    let stride = number(b, element.size);
                    b.call(copies.reverse, &[first, count, stride]);
                }
                b.call(self.release, &[buffer]);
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
        element: &Packed,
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
        let front = Self::started(
            b,
            element,
            BufferSlice::new(buffer, start, len),
            room,
            count,
        );
        let into = self.element(b, room, element, front);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = self.element(b, from, element, last);
        if let Some(width) = self.copied_width(element) {
            copy_run(
                b,
                width,
                element.size,
                BufferMove::new(last, count, into),
                CopyOrder::Reverse,
            );
        } else {
            let stride = number(b, element.size);
            b.call(copies.copy_reversed, &[last, into, count, stride]);
            if Header::of(element) != Header::Scalar {
                let descriptor = b.load(Width::Word, room, Offset::Words(DESCRIPTOR));
                b.call(self.runtime.claiming, &[into, count, descriptor]);
            }
        }
        b.call(self.release, &[from]);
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
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
        BufferSlice {
            start: from_start,
            len: count,
            ..
        }: BufferSlice,
    ) -> [ValueId; 2] {
        let width = self
            .copied_width(element)
            .expect("a fresh buffer is filled here only for an element copied here");
        let total = b.binary(Binary::Add, len, count);
        let room = room_for(b, total, element);
        let Destination {
            fresh, capacity, ..
        } = self.runtime.destination(
            b,
            room,
            ElementLayout {
                element,
                descriptor: None,
            },
        );
        let front = b.binary(Binary::Sub, capacity, total);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = self.element(b, buffer, element, last);
        let into = self.element(b, fresh, element, front);
        copy_run(
            b,
            width,
            element.size,
            BufferMove::new(last, count, into),
            CopyOrder::Reverse,
        );
        let rest = self.element(b, buffer, element, start);
        let after = b.binary(Binary::Add, front, count);
        let after = self.element(b, fresh, element, after);
        copy_run(
            b,
            width,
            element.size,
            BufferMove::new(rest, len, after),
            CopyOrder::Forward,
        );
        self.claims.release(b, BUFFER, buffer);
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
        element: &Packed,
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
        element: &Packed,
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
                b.call(self.release, &[first]);
                b.yield_(&[then, then_start]);
            },
            |b| {
                let no_then = b.compare(Relation::Equal, then_len, zero);
                let joined = b.if_(
                    no_then,
                    &[A, W],
                    |b| {
                        b.call(self.release, &[then]);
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
        element: &Packed,
        sequence: BufferSlice,
    ) -> [ValueId; 3] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let one = number(b, 1);
        let [room, front] = if element.managed().next().is_some() {
            let room = b.call_one(after, &[sequence.buffer, sequence.start, sequence.len, one]);
            [room, kept_start(b, sequence.buffer, room, sequence.start)]
        } else {
            // The inline path requires scalar elements and an unshared buffer
            // with spare space.
            let alone = alone(b, sequence.buffer);
            let both = b.both(alone, |b| has_room_after(b, sequence));
            in_place_or_after(b, Growing { after, one }, sequence, both)
        };
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = self.element(b, room, element, end);
        [room, front, into]
    }

    /// [`Self::after`], for scalar elements in a buffer known to be one
    /// nothing else holds, so nothing asks.
    pub(super) fn after_unique(
        &self,
        b: &mut Builder<'_>,
        element: &Packed,
        sequence: BufferSlice,
    ) -> [ValueId; 3] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let one = number(b, 1);
        let room = has_room_after(b, sequence);
        let [room, front] = in_place_or_after(b, Growing { after, one }, sequence, room);
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = self.element(b, room, element, end);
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
        element: &Packed,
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
        let alone = alone_before(b, self.claims, element, buffer);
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
        element: &Packed,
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
        let into = self.element(b, room, element, end);
        let from = self.element(b, then, element, then_start);
        self.copy(b, element, BufferMove::new(from, then_len, into), room);
        b.call(self.release, &[then]);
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
        element: &Packed,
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
        self.release_where(b, inside, ClaimRelease::WhenTrue, then);
        let room = b.call_one(after, &[first, first_start, first_len, then_len]);
        let start = kept_start(b, first, room, first_start);
        let end = b.binary(Binary::Add, start, first_len);
        let into = self.element(b, room, element, end);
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
        let from = self.element(b, source[0], element, source[1]);
        self.copy(b, element, BufferMove::new(from, then_len, into), room);
        self.release_where(b, inside, ClaimRelease::WhenFalse, then);
        [room, start]
    }

    /// Give up `buffer`'s claim where `condition` is `yes`.
    fn release_where(
        &self,
        b: &mut Builder<'_>,
        condition: ValueId,
        release_on: ClaimRelease,
        buffer: ValueId,
    ) {
        let release = |b: &mut Builder<'_>| {
            b.call(self.release, &[buffer]);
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
        element: &Packed,
        first: BufferSlice,
        then: BufferSlice,
    ) -> [ValueId; 2] {
        let one = number(b, 1);
        let refs = b.load(Width::Word, first.buffer, Offset::Words(1));
        let first_alone = b.compare(Relation::Equal, refs, one);
        let end = b.binary(Binary::Add, first.start, first.len);
        let after = b.both(first_alone, |b| {
            let capacity = Header::of(element).capacity(b, first.buffer);
            let past = b.binary(Binary::Add, end, then.len);
            let short = b.compare(Relation::Less, capacity, past);
            b.binary(Binary::Sub, one, short)
        });
        let joined = b.if_(
            after,
            &[A, W],
            |b| {
                // Slots holding claims are claimed by the extending routine.
                if element.managed().next().is_some() {
                    let joined = self.joined(b, element, first, then);
                    b.yield_(&joined);
                    return;
                }
                let into = self.element(b, first.buffer, element, end);
                let from = self.element(b, then.buffer, element, then.start);
                let moved = BufferMove::new(from, then.len, into);
                self.copy(b, element, moved, first.buffer);
                b.call(self.release, &[then.buffer]);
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
        element: &Packed,
        first: BufferSlice,
        then: BufferSlice,
    ) -> [ValueId; 2] {
        let one = number(b, 1);
        let zero = number(b, 0);
        let then_alone = alone_before(b, self.claims, element, then.buffer);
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
        element: &Packed,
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
        let front = Self::started(
            b,
            element,
            BufferSlice::new(then, then_start, then_len),
            room,
            first_len,
        );
        let into = self.element(b, room, element, front);
        let from = self.element(b, first, element, first_start);
        self.copy(b, element, BufferMove::new(from, first_len, into), room);
        b.call(self.release, &[first]);
        [room, front]
    }

    /// Copy `count` elements to `to`, which lies in `room`, a buffer nothing
    /// else holds, taking another claim to what each holds.
    fn copy(
        &self,
        b: &mut Builder<'_>,
        element: &Packed,
        BufferMove { from, count, to }: BufferMove,
        room: ValueId,
    ) {
        if Header::of(element) == Header::Scalar {
            let stride = number(b, element.size);
            let bytes = b.binary(Binary::Mul, count, stride);
            b.call(self.moving, &[from, to, bytes]);
        } else {
            let copies = self.copies.expect("growing by a sequence copies one");
            b.call(copies.copy, &[from, to, count, room]);
        }
    }

    pub(super) fn move_within(
        &self,
        b: &mut Builder<'_>,
        element: &Packed,
        sequence: BufferSlice,
        BufferMove { from, count, to }: BufferMove,
    ) -> [ValueId; 2] {
        let [owned, front] = self.own(b, element, sequence);
        let read = b.binary(Binary::Add, front, from);
        let read = self.element(b, owned, element, read);
        let written = b.binary(Binary::Add, front, to);
        let written = self.element(b, owned, element, written);
        if let Some(width) = self.copied_width(element) {
            copy_run(
                b,
                width,
                element.size,
                BufferMove::new(read, count, written),
                CopyOrder::Forward,
            );
            return [owned, front];
        }
        let stride = number(b, element.size);
        let bytes = b.binary(Binary::Mul, count, stride);
        b.call(self.moving, &[read, written, bytes]);
        [owned, front]
    }

    /// Where a sequence of `len` from `start` starts once `added` elements are
    /// put before it and its buffer has become `room`: `added` before, in the
    /// buffer it was, and otherwise as far from the new one's end as it is now
    /// long, which is where growing leaves it.
    fn started(
        b: &mut Builder<'_>,
        element: &Packed,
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
                let capacity = Header::of(element).capacity(b, room);
                let longer = b.binary(Binary::Add, len, added);
                let front = b.binary(Binary::Sub, capacity, longer);
                b.yield_(&[front]);
            },
        )[0]
    }

    pub(super) fn element(
        &self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        element: &Packed,
        index: ValueId,
    ) -> ValueId {
        let stride = number(b, element.size);
        element_at(
            b,
            buffer,
            Header::of(element),
            stride,
            index,
            self.word_bits,
        )
    }
}

impl Library {
    /// The three words of a slot holding the sequence of `len` bytes from
    /// `start` of `buffer`, whose claim this takes.
    ///
    /// They are the bytes themselves where those fit and the slot would be
    /// all that holds the buffer, or the buffer is another's slots, so that
    /// no slot keeps a buffer for a few bytes of it: the claim is then
    /// given up. Otherwise they are the buffer, the start and the length,
    /// with the claim: a short run of a buffer something else holds too
    /// stays a view of it, and costs no copy.
    ///
    /// # Panics
    /// If no element of the program holds a sequence of bytes.
    pub(super) fn text_slot(
        &self,
        b: &mut Builder<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 3] {
        let slot = self.slot.expect("a program storing a sequence of bytes");
        let most = number(b, inline_bytes(self.word_bits) + 1);
        let short = b.compare(Relation::Less, len, most);
        let copied = b.both(short, |b| {
            let alone = alone(b, buffer);
            b.if_(
                alone,
                &[W],
                |b| b.yield_(&[alone]),
                |b| {
                    let slots = Header::is_described(b, buffer);
                    b.yield_(&[slots]);
                },
            )[0]
        });
        let words = b.if_(
            copied,
            &[A, W, W],
            |b| {
                let words = b.call(slot, &[buffer, start, len]);
                b.yield_(&words);
            },
            |b| b.yield_(&[buffer, start, len]),
        );
        [words[0], words[1], words[2]]
    }
}

/// How many bytes a slot holds whose last word is `last`, which says it
/// holds them.
pub(super) fn inline_length(b: &mut Builder<'_>, last: ValueId, word_bits: u16) -> ValueId {
    let marked = b.shift(W, super::Direction::Down, last, word_bits - 8);
    let mask = number(b, 127);
    b.binary(Binary::And, marked, mask)
}

/// `seq.slot(buffer, start, len)`: the three words of a slot holding the
/// bytes themselves of the sequence of `len`, no more than fit, from
/// `start` of `buffer`, whose claim this gives up.
fn define_slot(program: &mut Program, runtime: Runtime, access: WordAccess) -> FunctionId {
    let word_bits = runtime.word_bits();
    let inline = define_inline(program, runtime, access);
    let slot = program.declare("seq.slot", &[A, W, W], &[A, W, W]);
    program.define(slot, |b, args| {
        let (buffer, start, len) = (args[0], args[1], args[2]);
        let header = number(b, Header::Scalar.words() * u64::from(word_bits / 8));
        let first = b.binary(Binary::Add, header, start);
        let bytes = byte_offset(b, buffer, first);
        let words = b.call(inline, &[bytes, len]);
        runtime.claims.release(b, BUFFER, buffer);
        let held = b.convert(A, words[0]);
        b.ret(&[held, words[1], words[2]]);
    });
    slot
}

/// `seq.inline(bytes, len)`: the three words of a slot holding the `len`
/// bytes at `bytes`, no more than fit: the bytes in order, zeros after
/// them, and in the last byte the length with its top bit set.
///
/// No byte past the last is read. Whole words are read from the first
/// byte, and what is left from a word ending at the last byte, moved down;
/// fewer bytes than a word are two narrower reads, one from each end.
fn define_inline(program: &mut Program, runtime: Runtime, access: WordAccess) -> FunctionId {
    let word_bits = runtime.word_bits();
    let inline = program.declare("seq.inline", &[A, W], &[W, W, W]);
    program.define(inline, |b, args| {
        let (at, len) = (args[0], args[1]);
        let mark = number(b, 1 << (word_bits - 1));
        let length = b.shift(W, super::Direction::Up, len, word_bits - 8);
        let marked = b.binary(Binary::Or, length, mark);
        let words = if access == WordAccess::Anywhere {
            bytes_in_words(b, at, len, word_bits)
        } else {
            bytes_as_words(b, at, len, word_bits)
        };
        let last = b.binary(Binary::Or, words[2], marked);
        b.ret(&[words[0], words[1], last]);
    });
    inline
}

/// The `len` bytes at `at`, fewer than three words of them, as three
/// words, zeros after the last, where a word is read from any address.
fn bytes_in_words(b: &mut Builder<'_>, at: ValueId, len: ValueId, word_bits: u16) -> [ValueId; 3] {
    let word = u64::from(word_bits / 8);
    let zero = number(b, 0);
    let rest = |b: &mut Builder<'_>, whole: u64| last_word(b, at, len, (whole + 1) * word);
    let two = number(b, 2 * word);
    let under_two = b.compare(Relation::Less, len, two);
    let words = b.if_(
        under_two,
        &[W, W, W],
        |b| {
            let one = number(b, word);
            let small = b.compare(Relation::Less, len, one);
            let words = b.if_(
                small,
                &[W, W],
                |b| {
                    let first = few_bytes(b, at, len, word_bits);
                    b.yield_(&[first, zero]);
                },
                |b| {
                    let first = b.load(Width::Word, at, Offset::Words(0));
                    let second = rest(b, 1);
                    b.yield_(&[first, second]);
                },
            );
            b.yield_(&[words[0], words[1], zero]);
        },
        |b| {
            let first = b.load(Width::Word, at, Offset::Words(0));
            let second = b.load(Width::Word, at, Offset::Words(1));
            let third = rest(b, 2);
            b.yield_(&[first, second, third]);
        },
    );
    [words[0], words[1], words[2]]
}

/// The bytes past the first `before` of the `len` at `at`, which are at
/// least a word and fewer than a word more than `before`: read in a word
/// ending at the last byte, and moved down past the bytes before, to
/// nothing where no byte is left.
fn last_word(b: &mut Builder<'_>, at: ValueId, len: ValueId, before: u64) -> ValueId {
    let word = number(b, u64::from(b.word().bits() / 8));
    let from = b.binary(Binary::Sub, len, word);
    let place = byte_offset(b, at, from);
    let ending = b.load(Width::Word, place, Offset::Words(0));
    // At least a byte and at most a word: a byte first, so that no shift
    // is by a whole word.
    let ending = b.shift(W, super::Direction::Down, ending, 8);
    let full = number(b, before - 1);
    let short = b.binary(Binary::Sub, full, len);
    let eight = number(b, 8);
    let bits = b.binary(Binary::Mul, short, eight);
    b.binary(Binary::ShiftDown, ending, bits)
}

/// The `len` bytes at `at`, fewer than a word of them, as a word: the
/// widest read that fits from the first byte, and the same ending at the
/// last, which between them cover every byte.
fn few_bytes(b: &mut Builder<'_>, at: ValueId, len: ValueId, word_bits: u16) -> ValueId {
    let widths: &[(u64, Width)] = if word_bits == 64 {
        &[(4, Width::Bits32), (2, Width::Bits16)]
    } else {
        &[(2, Width::Bits16)]
    };
    few_of(b, at, len, widths)
}

fn few_of(b: &mut Builder<'_>, at: ValueId, len: ValueId, widths: &[(u64, Width)]) -> ValueId {
    let Some((&(bytes, width), narrower)) = widths.split_first() else {
        let none = number(b, 0);
        let empty = b.compare(Relation::Equal, len, none);
        return b.if_(
            empty,
            &[W],
            |b| b.yield_(&[none]),
            |b| {
                let byte = b.load(Width::Byte, at, Offset::Words(0));
                b.yield_(&[byte]);
            },
        )[0];
    };
    let least = number(b, bytes);
    let fewer = b.compare(Relation::Less, len, least);
    b.if_(
        fewer,
        &[W],
        |b| {
            let few = few_of(b, at, len, narrower);
            b.yield_(&[few]);
        },
        |b| {
            let first = b.load(width, at, Offset::Words(0));
            let from = b.binary(Binary::Sub, len, least);
            let place = byte_offset(b, at, from);
            let ending = b.load(width, place, Offset::Words(0));
            let eight = number(b, 8);
            let bits = b.binary(Binary::Mul, from, eight);
            let ending = b.binary_at(W, Binary::ShiftUp, ending, bits);
            let both = b.binary(Binary::Or, first, ending);
            b.yield_(&[both]);
        },
    )[0]
}

/// The `len` bytes at `at`, no more than three words of them, as three
/// words: read one at a time, the last first, each shifting those after
/// it up a byte.
fn bytes_as_words(b: &mut Builder<'_>, at: ValueId, len: ValueId, word_bits: u16) -> [ValueId; 3] {
    let zero = number(b, 0);
    let words = b.loop_(&[len, zero, zero, zero], &[W, W, W], |b, state| {
        let (left, slot) = (state[0], [state[1], state[2], state[3]]);
        let none = b.compare(Relation::Equal, left, zero);
        b.exit_if(none, |b| b.break_(&slot));
        let one = number(b, 1);
        let left = b.binary(Binary::Sub, left, one);
        let place = byte_offset(b, at, left);
        let byte = b.load(Width::Byte, place, Offset::Words(0));
        let carried = |b: &mut Builder<'_>, word: ValueId, below: ValueId| {
            let up = b.shift(W, super::Direction::Up, word, 8);
            let top = b.shift(W, super::Direction::Down, below, word_bits - 8);
            b.binary(Binary::Or, up, top)
        };
        let next = [
            carried(b, slot[0], zero),
            carried(b, slot[1], slot[0]),
            carried(b, slot[2], slot[1]),
        ];
        let first = b.binary(Binary::Or, next[0], byte);
        b.continue_(&[left, first, next[1], next[2]]);
    });
    [words[0], words[1], words[2]]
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

/// Declare the release routine, so cells and buffers can release one
/// another before either is defined.
pub(super) fn declare(program: &mut Program) -> FunctionId {
    program.declare("seq.release", &[A], &[])
}

/// Define the release routine and one reservation per element layout.
/// `cells` gives up a cell an element holds.
pub(super) fn append(
    program: &mut Program,
    release: FunctionId,
    naturals: &NaturalLibrary,
    cells: FunctionId,
    held: HeldKinds,
    needed: Vec<(Growth, Packed, Option<DataId>)>,
    config: super::natural::Config,
) -> Library {
    let word_bits = config.word_bits;
    let claims = Claims {
        word_bits,
        retain: naturals.retain,
        naturals: naturals.release,
        cells,
        buffers: Some(release),
        counting: naturals.counting,
        held,
    };
    let runtime = runtime(program, claims, naturals, &needed, config);
    define_release(program, runtime);
    define_claims(program, runtime);
    let growths = define_growths(program, runtime, needed);
    let joins = growths.joins;
    let mut library = Library {
        release,
        copies: copies_needed(program, runtime, &growths.routines),
        routines: growths.routines,
        grows: growths.grows,
        moving: runtime.moving,
        word_bits,
        claims: runtime.claims,
        giving: SmallPaths::from_config(config),
        runtime,
        slot: held
            .has_texts()
            .then(|| define_slot(program, runtime, config.word_access)),
    };
    define_joins(program, &mut library, &joins);
    library
}

/// What every routine of the library calls, declared or defined.
fn runtime(
    program: &mut Program,
    claims: Claims,
    naturals: &NaturalLibrary,
    needed: &[(Growth, Packed, Option<DataId>)],
    config: super::natural::Config,
) -> Runtime {
    let word_bits = config.word_bits;
    Runtime {
        claims,
        release: claims.buffers.expect("the buffers' release"),
        block: naturals.release,
        allocate: naturals.require(Helper::Allocate),
        extend: extend_where_appended(program, naturals, needed),
        small: (config.heap.is_requested() && word_bits == 64)
            .then(|| scalar_workspace(program, naturals.require(Helper::Allocate))),
        moving: define_move(program, word_bits, config.word_access),
        giving: program.declare("seq.give", &[A, W, W, W], &[]),
        claiming: program.declare("seq.claim", &[A, W, W], &[]),
        carrying: program.declare("seq.carry", &[A, W, A, W], &[]),
        staling: program.declare("seq.stale", &[A, W, W], &[]),
        claimed: ElementClaims::of(needed.iter().map(|(_, element, _)| element)),
    }
}

/// `nat.extend`, where a sequence grows at its end and the heap grows.
fn extend_where_appended(
    program: &mut Program,
    naturals: &NaturalLibrary,
    needed: &[(Growth, Packed, Option<DataId>)],
) -> Option<FunctionId> {
    needed
        .iter()
        .any(|(growth, ..)| matches!(growth, Growth::Extend | Growth::Join))
        .then(|| naturals.define_extend(program))
        .flatten()
}

struct GrowthRoutines {
    routines: BTreeMap<(Growth, Key), FunctionId>,
    grows: BTreeMap<(Placed, Key), FunctionId>,
    joins: Vec<Packed>,
}

fn define_growths(
    program: &mut Program,
    runtime: Runtime,
    needed: impl IntoIterator<Item = (Growth, Packed, Option<DataId>)>,
) -> GrowthRoutines {
    let mut routines = BTreeMap::new();
    let mut grows = BTreeMap::new();
    let mut joins: Vec<Packed> = Vec::new();
    for (growth, element, descriptor) in needed {
        let growths: &[Growth] = if growth == Growth::Join {
            if !joins.iter().any(|joined| key(joined) == key(&element)) {
                joins.push(element.clone());
            }
            &[Growth::Extend, Growth::Prepend]
        } else {
            &[growth]
        };
        for &growth in growths {
            let key = (growth, key(&element));
            if routines.contains_key(&key) {
                continue;
            }
            let layout = ElementLayout {
                element: &element,
                descriptor,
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
fn define_joins(program: &mut Program, library: &mut Library, joins: &[Packed]) {
    for (n, element) in joins.iter().enumerate() {
        let id = program.declare(&format!("seq.join.{n}"), &[A, W, W, A, W, W], &[A, W]);
        program.define(id, |b, args| {
            let first = BufferSlice::new(args[0], args[1], args[2]);
            let then = BufferSlice::new(args[3], args[4], args[5]);
            let joined = library.extended(b, element, first, then, Joining::Either);
            b.ret(&joined);
        });
        library.routines.insert((Growth::Join, key(element)), id);
    }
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
            define_reserve(program, id, layout, runtime, grow);
            id
        }
        Growth::Prepend => {
            let id = program.declare(&format!("seq.room.{n}"), &[A, W, W, W], &[A]);
            define_room(program, id, layout, runtime, grow);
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
