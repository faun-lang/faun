//! Runtime support for sequence buffers.
//!
//! A sequence is a buffer, where in it the sequence starts, and how many
//! elements it has: the `len` elements from element `start`, in order. The
//! tail of a sequence is the same buffer from one element on, and any run of
//! one is the same buffer from somewhere else, so taking one apart copies
//! nothing. A buffer shares the natural runtime's allocation header, then:
//!
//! - word 2: its capacity, in elements;
//! - words 3 and 4: the first element it holds claims for, and one past the
//!   last, used only for elements with managed fields;
//! - word 5: its stride, the bytes from one element to the next;
//! - word 6: the address of its elements' descriptor, or nought where no
//!   leaf of an element holds a claim;
//! - the elements, `capacity` of them, each laid out as
//!   [`super::packing`] says, one stride apart.
//!
//! So a sequence of bytes is a run of bytes, in order, and one of any other
//! element is the run of them Rust would lay out, which a copy moves as
//! bytes. A buffer known before the program runs -- an empty one of each
//! element layout, and each known string -- is laid out in the image with
//! the all-ones count of a static object, so nothing writes it or frees it,
//! and nothing is built to make one.
//!
//! An element of a sequence, in a buffer nothing else holds, is the
//! sequence's to write over, giving up what it held; in a shared buffer the
//! sequence is copied first, as a push copies it.
//!
//! An element before a sequence's first, in a buffer nothing else holds, is
//! the sequence's to write: a push writes it in place, giving up whatever
//! claims a longer sequence left there. Otherwise, or where there is no room
//! in front, the sequence is copied to the end of a new buffer with as much
//! room again in front, and at least [`MINIMUM_CAPACITY`], so a run of
//! pushes copies each element a bounded number of times. Putting a
//! sequence's elements before another's makes room for all of them at once,
//! the same way, then copies them. A copy takes another claim to what each
//! element it copies holds, and a release gives them up, each walking the
//! descriptor, so a buffer of scalars walks nothing.
//!
//! Every routine answers one value and takes four at most, so that a machine
//! with a small frame holds each. Where a sequence starts after one grows is
//! worked out by its caller: before where it started, where the buffer is
//! the one it was handed, and otherwise as far from the new buffer's end as
//! the sequence is long, since a grown sequence ends its buffer.

mod runtime;
use runtime::copy_run;
use runtime::define_after;
use runtime::define_claims;
use runtime::define_copies;
use runtime::define_move;
use runtime::define_own;
use runtime::define_release;
use runtime::define_reserve;
use runtime::define_room;
use runtime::element_at;
use runtime::in_place;
use runtime::scalar_width;
use runtime::scalar_workspace;
use runtime::{CopyOrder, Runtime};
pub(super) use runtime::{acquire_input, allocate, input_storage};

use std::collections::BTreeMap;

use super::cell::{self, Claims, byte_offset, number};
use super::natural::{Helper, Library as NaturalLibrary};
use super::packing::{BUFFER, NATURAL, Packed};
use super::{
    Binary, BufferMove, BufferSlice, Builder, Class, DataId, FunctionId, Offset, Program, Relation,
    ValueId, Width,
};

const A: Class = Class::Address;
const W: Class = Class::Word;

const CAPACITY: i32 = 2;
const LOW: i32 = 3;
const HIGH: i32 = 4;
const STRIDE: i32 = 5;
const DESCRIPTOR: i32 = 6;
/// The word the elements begin at.
pub(super) const ELEMENTS: u64 = 7;

/// The fewest elements a buffer grows to, so that one begun empty is not
/// copied at two elements, then four, then eight: as many as
/// [`MINIMUM_BYTES`] holds, from one to this many.
const MINIMUM_CAPACITY: u64 = 8;

/// The room a buffer grows to at least, in bytes of elements: eight of
/// three words or narrower, and fewer of a wider element, so a list of a
/// few wide elements, as a request's headers are, is not a block larger
/// than any the heap keeps a list of free ones for.
const MINIMUM_BYTES: u64 = 192;

/// The fewest elements of `size` bytes a buffer grows to.
fn minimum_capacity(size: u64) -> u64 {
    (MINIMUM_BYTES / size.max(1)).clamp(1, MINIMUM_CAPACITY)
}

/// The most leaves holding claims an element replaced in place may have
/// for what they held to be given up where it is written, rather than by
/// a call walking its descriptor.
const INLINE_GIVING: usize = 2;

/// What distinguishes one element layout from another to the runtime: its
/// stride and where its claims lie.
type Key = (u64, Vec<(u64, u64)>);

/// How a program grows or writes sequences of one layout, each asking for
/// a routine of its own, made only where the program does it that way.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Growth {
    /// One element before a sequence.
    Push,
    /// Another's elements, last first, before a sequence.
    Prepend,
    /// Another's elements after a sequence.
    Extend,
    /// One element of a sequence written over.
    Replace,
    /// Two sequences joined by a routine growing whichever is cheaper, the
    /// second at its front where the first has no room after it. Asked for
    /// only where a build favours speed and calls carry what a join does.
    Join,
}

/// The generated routines: one release, one per way a layout is grown, and
/// the copies growing by another sequence's elements calls.
pub(super) struct Library {
    pub release: FunctionId,
    routines: BTreeMap<(Growth, Key), FunctionId>,
    copies: Option<Copies>,
    /// `seq.move(source, dest, bytes)`, front to back.
    moving: FunctionId,
    word_bits: u16,
    /// Giving up what an element holds, where its leaves are known.
    claims: Claims,
    /// Whether an element written over in place gives up what it held
    /// where it is written: a build favouring size calls for it instead.
    giving_inline: bool,
    /// What the routines call on, for a buffer filled where it is asked for.
    runtime: Runtime,
}

/// Copying a run of elements, in order and last first.
#[derive(Clone, Copy)]
struct Copies {
    copy: FunctionId,
    copy_reversed: FunctionId,
    reverse: FunctionId,
}

/// How two sequences neither of which is empty are joined.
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
    /// The second written after the first.
    After,
    /// The second grown at its front where that is cheaper.
    Either,
    /// The second, a run of the first's buffer, written after the first
    /// where it lies.
    Run,
}

/// Where a grown buffer puts the sequence it copies: at its end, with room
/// before for what is put in front, or at its start, with room after for
/// what follows.
#[derive(Clone, Copy)]
enum Placed {
    AtEnd,
    AtStart,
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
            let front = started(b, (buffer, room), (start, len), one);
            return [room, front];
        }
        // Where the buffer is written in place, the sequence starts one
        // before; where the routine is called, this could not be, so it
        // grew, and the sequence ends the new buffer.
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
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
        index: ValueId,
    ) -> [ValueId; 3] {
        let own = self.routines[&(Growth::Replace, key(element))];
        let owned = if !self.giving_inline || element.managed().count() > INLINE_GIVING {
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
        let front = started(b, (buffer, owned), (start, len), zero);
        let at = b.binary(Binary::Add, front, index);
        let written = self.element(b, owned, element.size, at);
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
                let place = self.element(b, buffer, element.size, at);
                for &(offset, kind) in &leaves {
                    let bytes = number(b, offset);
                    let leaf = byte_offset(b, place, bytes);
                    let known = b.load(Width::Word, leaf, Offset::Words(0));
                    self.claims.release(b, kind, known);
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
        let written = self.element(b, buffer, element.size, at);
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
                let front = started(b, (buffer, fresh), (start, len), zero);
                b.yield_(&[fresh, front]);
            },
        );
        [owned[0], owned[1]]
    }

    /// The `count` elements from `from_start` of `from`, last first, put
    /// before the sequence of `len` from `start` of `buffer`, the claims to
    /// both of which this takes: the buffer and where the joined sequence
    /// starts. Put before nothing, a `from` nothing else holds is turned
    /// round where it lies, so a walk building its answer backwards and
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
                    let first = self.element(b, from, element.size, from_start);
                    b.call(copies.reverse, &[first, count, from]);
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

    /// [`Library::prepend`] where it is not turned round where it lies:
    /// the `count` from `from_start` of `from` copied, last first, into
    /// room before the other.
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
        let front = started(b, (buffer, room), (start, len), count);
        let into = self.element(b, room, element.size, front);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = self.element(b, from, element.size, last);
        if let Some(width) = self.copied_width(element) {
            copy_run(
                b,
                width,
                element.size,
                BufferMove::new(last, count, into),
                CopyOrder::Reverse,
            );
        } else {
            b.call(copies.copy_reversed, &[last, into, count, room]);
        }
        b.call(self.release, &[from]);
        [room, front]
    }

    /// The width each element of `element` is read and written as where a
    /// run of them is copied here rather than by a routine: an element
    /// holding no claim, a number one, two, four or a word's bytes wide, on
    /// a target of at least 32 bits, in a build favouring speed. A short
    /// run costs less copied than the call and the questions the routine
    /// asks before it copies, which reads the stride from the buffer and
    /// asks it again of each element.
    pub(super) fn copied_width(&self, element: &Packed) -> Option<Width> {
        if !self.giving_inline || self.word_bits < 64 || element.managed().next().is_some() {
            return None;
        }
        scalar_width(element.size, self.word_bits)
    }

    /// A prepend of runs of one buffer, whose one claim for the two this
    /// takes, that is not turned where it lies, for an element
    /// [`Library::copied_width`] gives a width: a fresh buffer with room before, as
    /// growing one makes, holding the front last first and the rest after
    /// it, each copied here, and the claim given up. Nothing need be
    /// claimed again first, as [`Library::prepend_copied`] needs, since
    /// nothing is written in the buffer the runs are read from.
    pub(super) fn prepend_fresh(
        &self,
        b: &mut Builder<'_>,
        element: &Packed,
        BufferSlice { buffer, start, len }: BufferSlice,
        (from_start, count): (ValueId, ValueId),
    ) -> [ValueId; 2] {
        let width = self
            .copied_width(element)
            .expect("a fresh buffer is filled here only for an element copied here");
        let total = b.binary(Binary::Add, len, count);
        let (fresh, capacity, _, _) = self.runtime.destination(b, total, (element, None));
        let front = b.binary(Binary::Sub, capacity, total);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = self.element(b, buffer, element.size, last);
        let into = self.element(b, fresh, element.size, front);
        copy_run(
            b,
            width,
            element.size,
            BufferMove::new(last, count, into),
            CopyOrder::Reverse,
        );
        let rest = self.element(b, buffer, element.size, start);
        let after = b.binary(Binary::Add, front, count);
        let after = self.element(b, fresh, element.size, after);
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

    /// Whether the `count` from `from_start` of `buffer` are the very
    /// elements in front of the `len` from `start`, in a buffer nothing
    /// else holds: a prepend of a list's own front, its one claim taken.
    pub(super) fn own_front(
        b: &mut Builder<'_>,
        (buffer, start): (ValueId, ValueId),
        (from_start, count): (ValueId, ValueId),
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
        let first = self.element(b, buffer, element.size, from_start);
        let width = if element.size == u64::from(self.word_bits / 8) {
            Width::Word
        } else if let Some(width) = self.copied_width(element) {
            width
        } else {
            let copies = self.copies.expect("growing by a sequence copies one");
            b.call(copies.reverse, &[first, count, buffer]);
            return;
        };
        // Nothing to turn leaves the last before the first, so the loop
        // leaves at once, and asking first would be one more join for
        // what the loop holds to be put back together at.
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let at = b.binary(Binary::Sub, past, one);
        let last = self.element(b, buffer, element.size, at);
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
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 3] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let one = number(b, 1);
        let [room, front] = if element.managed().next().is_some() {
            let room = b.call_one(after, &[buffer, start, len, one]);
            [room, kept_start(b, (buffer, room), start)]
        } else {
            // Where no leaf holds a claim, a buffer nothing else holds with
            // room after is written here rather than called for, as
            // [`Library::room`] does before; where the routine is called,
            // the sequence was copied to the start of a new buffer.
            let refs = b.load(Width::Word, buffer, Offset::Words(1));
            let alone = b.compare(Relation::Equal, refs, one);
            let both = b.both(alone, |b| {
                let capacity = b.load(Width::Word, buffer, Offset::Words(CAPACITY));
                let end = b.binary(Binary::Add, start, len);
                let past = b.binary(Binary::Add, end, one);
                let short = b.compare(Relation::Less, capacity, past);
                b.binary(Binary::Sub, one, short)
            });
            let result = b.if_(
                both,
                &[A, W],
                |b| b.yield_(&[buffer, start]),
                |b| {
                    let room = b.call_one(after, &[buffer, start, len, one]);
                    let zero = number(b, 0);
                    b.yield_(&[room, zero]);
                },
            );
            [result[0], result[1]]
        };
        let end = b.binary(Binary::Add, front, len);
        let into = self.element(b, room, element.size, end);
        [room, front, into]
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
        let copies = self.copies.expect("growing by a sequence copies one");
        let room = b.call_one(after, &[first, first_start, first_len, then_len]);
        let start = kept_start(b, (first, room), first_start);
        let end = b.binary(Binary::Add, start, first_len);
        let into = self.element(b, room, element.size, end);
        let from = self.element(b, then, element.size, then_start);
        b.call(copies.copy, &[from, into, then_len, room]);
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
        let copies = self.copies.expect("growing by a sequence copies one");
        let inside = run_of(b, (first_start, first_len), (then_start, then_len));
        self.release_where(b, inside, ClaimRelease::WhenTrue, then);
        let room = b.call_one(after, &[first, first_start, first_len, then_len]);
        let start = kept_start(b, (first, room), first_start);
        let end = b.binary(Binary::Add, start, first_len);
        let into = self.element(b, room, element.size, end);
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
        let from = self.element(b, source[0], element.size, source[1]);
        b.call(copies.copy, &[from, into, then_len, room]);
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
        let zero = number(b, 0);
        let refs = b.load(Width::Word, first.buffer, Offset::Words(1));
        let first_alone = b.compare(Relation::Equal, refs, one);
        let capacity = b.load(Width::Word, first.buffer, Offset::Words(CAPACITY));
        let end = b.binary(Binary::Add, first.start, first.len);
        let past = b.binary(Binary::Add, end, then.len);
        let short = b.compare(Relation::Less, capacity, past);
        let fits = b.binary(Binary::Sub, one, short);
        let after = b.binary(Binary::Mul, first_alone, fits);
        let refs = b.load(Width::Word, then.buffer, Offset::Words(1));
        let then_alone = b.compare(Relation::Equal, refs, one);
        let cramped = b.compare(Relation::Less, then.start, first.len);
        let roomy = b.binary(Binary::Sub, one, cramped);
        // Strictly longer: two of a length, as a stream's chunks read onto
        // what came before are, grow the first at its end, so a sequence
        // built at its end never switches ends and leaves blocks of every
        // size behind it.
        let longer = b.compare(Relation::Less, first.len, then.len);
        let either = b.binary(Binary::Add, roomy, longer);
        let grows = b.compare(Relation::Less, zero, either);
        let no_after = b.binary(Binary::Sub, one, after);
        let free = b.binary(Binary::Mul, no_after, then_alone);
        let before = b.binary(Binary::Mul, free, grows);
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
        let copies = self.copies.expect("growing by a sequence copies one");
        let room = b.call_one(before, &[then, then_start, then_len, first_len]);
        let front = started(b, (then, room), (then_start, then_len), first_len);
        let into = self.element(b, room, element.size, front);
        let from = self.element(b, first, element.size, first_start);
        b.call(copies.copy, &[from, into, first_len, room]);
        b.call(self.release, &[first]);
        [room, front]
    }

    /// Where element `index` of `buffer` begins, its stride known.
    /// The sequence `(buffer, start, len)`, whose elements hold no claims,
    /// with the `count` elements from `from` written over those from `to`,
    /// no later: front to back, each read before anything is written over
    /// it. The buffer, made one nothing else holds, and where it starts.
    pub(super) fn move_within(
        &self,
        b: &mut Builder<'_>,
        element: &Packed,
        sequence: BufferSlice,
        BufferMove { from, count, to }: BufferMove,
    ) -> [ValueId; 2] {
        let [owned, front] = self.own(b, element, sequence);
        let read = b.binary(Binary::Add, front, from);
        let read = self.element(b, owned, element.size, read);
        let written = b.binary(Binary::Add, front, to);
        let written = self.element(b, owned, element.size, written);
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

    pub(super) fn element(
        &self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        stride: u64,
        index: ValueId,
    ) -> ValueId {
        let stride = number(b, stride);
        element_at(b, buffer, (stride, index), self.word_bits)
    }
}

/// Whether `then`, held in the same buffer as `first`, is a run of it: from
/// no earlier than `first` starts to no later than it ends.
fn run_of(
    b: &mut Builder<'_>,
    (first_start, first_len): (ValueId, ValueId),
    (then_start, then_len): (ValueId, ValueId),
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
fn kept_start(b: &mut Builder<'_>, (buffer, room): (ValueId, ValueId), start: ValueId) -> ValueId {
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

/// Where a sequence of `len` from `start` starts once `added` elements are
/// put before it and its buffer has become `room`: `added` before, in the
/// buffer it was, and otherwise as far from the new one's end as it is now
/// long, which is where growing leaves it.
fn started(
    b: &mut Builder<'_>,
    (buffer, room): (ValueId, ValueId),
    (start, len): (ValueId, ValueId),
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
            let capacity = b.load(Width::Word, room, Offset::Words(CAPACITY));
            let longer = b.binary(Binary::Add, len, added);
            let front = b.binary(Binary::Sub, capacity, longer);
            b.yield_(&[front]);
        },
    )[0]
}

/// Declare the release routine, so cells and buffers can release one
/// another before either is defined.
pub(super) fn declare(program: &mut Program) -> FunctionId {
    program.declare("seq.release", &[A], &[])
}

/// Define the release routine and one reservation per element layout.
pub(super) fn append(
    program: &mut Program,
    release: FunctionId,
    naturals: &NaturalLibrary,
    cells: cell::Library,
    needed: impl IntoIterator<Item = (Growth, Packed, Option<DataId>)>,
    config: super::natural::Config,
) -> Library {
    let word_bits = config.word_bits;
    let runtime = Runtime {
        claims: Claims {
            word_bits,
            retain: naturals.retain,
            naturals: naturals.release,
            cells: cells.release,
            buffers: Some(release),
            counting: naturals.counting,
        },
        release,
        block: naturals.release,
        allocate: naturals.require(Helper::Allocate),
        small: (config.growth == super::natural::HeapGrowth::Dynamic && word_bits == 64)
            .then(|| scalar_workspace(program, naturals.require(Helper::Allocate))),
        moving: define_move(program, word_bits),
        giving: program.declare("seq.give", &[A, W, W, W], &[]),
        claiming: program.declare("seq.claim", &[A, W, W, W], &[]),
    };
    define_release(program, runtime);
    define_claims(program, runtime);
    let (routines, joins) = define_growths(program, runtime, needed);
    let copies = copies_needed(program, runtime, &routines);
    let mut library = Library {
        release,
        routines,
        copies,
        moving: runtime.moving,
        word_bits,
        claims: runtime.claims,
        giving_inline: config.inline_small,
        runtime,
    };
    define_joins(program, &mut library, &joins);
    library
}

/// One routine for each way each layout is grown, and the layouts a join
/// routine is still to be made for.
fn define_growths(
    program: &mut Program,
    runtime: Runtime,
    needed: impl IntoIterator<Item = (Growth, Packed, Option<DataId>)>,
) -> (BTreeMap<(Growth, Key), FunctionId>, Vec<Packed>) {
    let mut routines = BTreeMap::new();
    let mut joins: Vec<Packed> = Vec::new();
    for (growth, element, descriptor) in needed {
        // A join routine calls the layout's routines growing at either end,
        // and is made once they and the copies are.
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
            let id = define_growth(
                program,
                growth,
                (&element, descriptor),
                (runtime, routines.len()),
            );
            routines.insert(key, id);
        }
    }
    (routines, joins)
}

/// The copies the growth `routines` call, where any grows by another
/// sequence's elements.
fn copies_needed(
    program: &mut Program,
    runtime: Runtime,
    routines: &BTreeMap<(Growth, Key), FunctionId>,
) -> Option<Copies> {
    // A sequence is copied last first only where one is put before
    // another: the widths of those elements are the ones it moves.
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

/// `seq.join.n(first, start, len, then, start, len)` for each of `joins`'
/// layouts: [`Library::extend`] with the second sequence growing at its
/// front where that is cheaper, answering the buffer and where the joined
/// sequence starts.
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

/// The routine growing sequences of one layout one way, the `n`th made.
fn define_growth(
    program: &mut Program,
    growth: Growth,
    layout: (&Packed, Option<DataId>),
    (runtime, n): (Runtime, usize),
) -> FunctionId {
    match growth {
        Growth::Push => {
            let id = program.declare(&format!("seq.reserve.{n}"), &[A, W, W], &[A]);
            define_reserve(program, id, layout, runtime);
            id
        }
        Growth::Prepend => {
            let id = program.declare(&format!("seq.room.{n}"), &[A, W, W, W], &[A]);
            define_room(program, id, layout, runtime);
            id
        }
        Growth::Extend => {
            let id = program.declare(&format!("seq.after.{n}"), &[A, W, W, W], &[A]);
            define_after(program, id, layout, runtime);
            id
        }
        Growth::Replace => {
            let id = program.declare(&format!("seq.own.{n}"), &[A, W, W, W], &[A]);
            define_own(program, id, layout, runtime);
            id
        }
        Growth::Join => unreachable!("the join routine must be built from its callees"),
    }
}
