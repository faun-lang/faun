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

use std::collections::BTreeMap;

use super::cell::{self, Claims, byte_offset, number};
use super::natural::{Helper, Library as NaturalLibrary};
use super::packing::{BUFFER, NATURAL, Packed};
use super::{
    Binary, Builder, Class, DataId, FunctionId, Offset, Program, Relation, ValueId, Width,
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
        index: ValueId,
    ) -> [ValueId; 3] {
        let own = self.routines[&(Growth::Replace, key(element))];
        let owned = if !self.giving_inline || element.managed().count() > INLINE_GIVING {
            b.call_one(own, &[buffer, start, len, index])
        } else if element.managed().next().is_some() {
            self.replace_existing(b, element, (buffer, start, len), index)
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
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
        (buffer, start, _): (ValueId, ValueId, ValueId),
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
        (from, from_start, count): (ValueId, ValueId, ValueId),
    ) -> [ValueId; 2] {
        let copies = self.copies.expect("growing by a sequence copies one");
        let from_run = (from, from_start, count);
        let turned = in_place(b, (buffer, start, len), from_run);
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
                let joined = self.prepend_copied(b, element, (buffer, start, len), from_run);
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
        (from, from_start, count): (ValueId, ValueId, ValueId),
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
            copy_run(b, (width, element.size), (last, into), count, true);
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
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
        copy_run(b, (width, element.size), (last, into), count, true);
        let rest = self.element(b, buffer, element.size, start);
        let after = b.binary(Binary::Add, front, count);
        let after = self.element(b, fresh, element.size, after);
        copy_run(b, (width, element.size), (rest, after), len, false);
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
        (buffer, from_start, count): (ValueId, ValueId, ValueId),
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
        (first, then): ((ValueId, ValueId, ValueId), (ValueId, ValueId, ValueId)),
        run: bool,
    ) -> [ValueId; 2] {
        match self.routines.get(&(Growth::Join, key(element))) {
            Some(&join) if !run => {
                let args = [first.0, first.1, first.2, then.0, then.1, then.2];
                let joined = b.call(join, &args);
                [joined[0], joined[1]]
            }
            _ => {
                let joining = if run { Joining::Run } else { Joining::After };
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
        (first, first_start, first_len): (ValueId, ValueId, ValueId),
        (then, then_start, then_len): (ValueId, ValueId, ValueId),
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
                        let first = (first, first_start, first_len);
                        let then = (then, then_start, then_len);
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
        (buffer, start, len): (ValueId, ValueId, ValueId),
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
        (first, first_start, first_len): (ValueId, ValueId, ValueId),
        (then, then_start, then_len): (ValueId, ValueId, ValueId),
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
        (first, first_start, first_len): (ValueId, ValueId, ValueId),
        (then, then_start, then_len): (ValueId, ValueId, ValueId),
    ) -> [ValueId; 2] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let copies = self.copies.expect("growing by a sequence copies one");
        let inside = run_of(b, (first_start, first_len), (then_start, then_len));
        self.release_where(b, (inside, true), then);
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
        self.release_where(b, (inside, false), then);
        [room, start]
    }

    /// Give up `buffer`'s claim where `condition` is `yes`.
    fn release_where(
        &self,
        b: &mut Builder<'_>,
        (condition, yes): (ValueId, bool),
        buffer: ValueId,
    ) {
        let release = |b: &mut Builder<'_>, here: bool| {
            if here {
                b.call(self.release, &[buffer]);
            }
            b.yield_(&[]);
        };
        b.if_(condition, &[], |b| release(b, yes), |b| release(b, !yes));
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
        first: (ValueId, ValueId, ValueId),
        then: (ValueId, ValueId, ValueId),
    ) -> [ValueId; 2] {
        let (first_buffer, first_start, first_len) = first;
        let (then_buffer, then_start, then_len) = then;
        let one = number(b, 1);
        let zero = number(b, 0);
        let refs = b.load(Width::Word, first_buffer, Offset::Words(1));
        let first_alone = b.compare(Relation::Equal, refs, one);
        let capacity = b.load(Width::Word, first_buffer, Offset::Words(CAPACITY));
        let end = b.binary(Binary::Add, first_start, first_len);
        let past = b.binary(Binary::Add, end, then_len);
        let short = b.compare(Relation::Less, capacity, past);
        let fits = b.binary(Binary::Sub, one, short);
        let after = b.binary(Binary::Mul, first_alone, fits);
        let refs = b.load(Width::Word, then_buffer, Offset::Words(1));
        let then_alone = b.compare(Relation::Equal, refs, one);
        let cramped = b.compare(Relation::Less, then_start, first_len);
        let roomy = b.binary(Binary::Sub, one, cramped);
        // Strictly longer: two of a length, as a stream's chunks read onto
        // what came before are, grow the first at its end, so a sequence
        // built at its end never switches ends and leaves blocks of every
        // size behind it.
        let longer = b.compare(Relation::Less, first_len, then_len);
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
        (first, first_start, first_len): (ValueId, ValueId, ValueId),
        (then, then_start, then_len): (ValueId, ValueId, ValueId),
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
        sequence: (ValueId, ValueId, ValueId),
        (from, count, to): (ValueId, ValueId, ValueId),
    ) -> [ValueId; 2] {
        let [owned, front] = self.own(b, element, sequence);
        let read = b.binary(Binary::Add, front, from);
        let read = self.element(b, owned, element.size, read);
        let written = b.binary(Binary::Add, front, to);
        let written = self.element(b, owned, element.size, written);
        if let Some(width) = self.copied_width(element) {
            copy_run(b, (width, element.size), (read, written), count, false);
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
            let first = (args[0], args[1], args[2]);
            let then = (args[3], args[4], args[5]);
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
        Growth::Join => unreachable!("a join routine is made from the routines it calls"),
    }
}

/// What every routine here calls on.
#[derive(Clone, Copy)]
struct Runtime {
    claims: Claims,
    /// Releases a buffer.
    release: FunctionId,
    /// Gives up the block an object lies in.
    block: FunctionId,
    allocate: FunctionId,
    small: Option<FunctionId>,
    /// `seq.move(source, dest, bytes)`.
    moving: FunctionId,
    /// `seq.give(object, descriptor, from, to)`.
    giving: FunctionId,
    /// `seq.claim(dest, count, stride, descriptor)`.
    claiming: FunctionId,
}

impl Runtime {
    const fn word_bits(self) -> u16 {
        self.claims.word_bits
    }

    /// Give up the claims in `from..to` using a nonzero element descriptor.
    fn release_elements(
        self,
        b: &mut Builder<'_>,
        (object, descriptor): (ValueId, ValueId),
        (from, to): (ValueId, ValueId),
    ) {
        b.call(self.giving, &[object, descriptor, from, to]);
    }

    /// Count elements `from` up to `to` of `object` as holding claims from
    /// now on, giving up what any of them held before.
    fn claim_slots(self, b: &mut Builder<'_>, object: ValueId, (from, to): (ValueId, ValueId)) {
        let low = b.load(Width::Word, object, Offset::Words(LOW));
        let high = b.load(Width::Word, object, Offset::Words(HIGH));
        let descriptor = b.load(Width::Word, object, Offset::Words(DESCRIPTOR));
        let stale_from = greater(b, low, from);
        let stale_to = lesser(b, high, to);
        self.release_elements(b, (object, descriptor), (stale_from, stale_to));
        let low = lesser(b, low, from);
        let high = greater(b, high, to);
        b.store(Width::Word, object, Offset::Words(LOW), low);
        b.store(Width::Word, object, Offset::Words(HIGH), high);
    }

    /// Reserve the destination before copying. Scalar layouts can use a fixed
    /// slot. Larger requests and outstanding owners fall back to the heap.
    fn destination(
        self,
        b: &mut Builder,
        total: ValueId,
        (element, description): (&Packed, Option<DataId>),
    ) -> (ValueId, ValueId, ValueId, ValueId) {
        let (stride, descriptor) = static_layout(b, element, description);
        let two = number(b, 2);
        let doubled = b.binary(Binary::Mul, total, two);
        let least = number(b, minimum_capacity(element.size));
        let capacity = greater(b, doubled, least);
        let word_bytes = u64::from(self.word_bits() / 8);
        let bytes = buffer_bytes(b, capacity, stride, word_bytes);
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
        b.store(Width::Word, fresh, Offset::Words(CAPACITY), capacity);
        b.store(Width::Word, fresh, Offset::Words(STRIDE), stride);
        b.store(Width::Word, fresh, Offset::Words(DESCRIPTOR), descriptor);
        (fresh, capacity, stride, descriptor)
    }

    /// A buffer of `layout` with room for `total` elements and as many
    /// again, and at least [`MINIMUM_CAPACITY`], holding the `len` elements
    /// from `start` of `object` where `placed` says, with claims to what
    /// they hold; the `total` less `len` beside them are counted as holding
    /// claims and free to write. `object` is given up.
    fn grown(
        self,
        b: &mut Builder<'_>,
        (object, start, len): (ValueId, ValueId, ValueId),
        total: ValueId,
        layout: (&Packed, Option<DataId>),
        placed: Placed,
    ) -> ValueId {
        let (fresh, capacity, stride, descriptor) = self.destination(b, total, layout);
        // Where the elements end is where they start and how many there
        // are: said outright for each placing, the end of the buffer or
        // the count, rather than added back up from the start.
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
        if layout.1.is_some() {
            b.store(Width::Word, fresh, Offset::Words(LOW), first);
            b.store(Width::Word, fresh, Offset::Words(HIGH), high);
        }
        let from = element_at(b, object, (stride, start), self.word_bits());
        let to = element_at(b, fresh, (stride, at), self.word_bits());
        let bytes = b.binary(Binary::Mul, len, stride);
        b.call(self.moving, &[from, to, bytes]);
        if layout.1.is_some() {
            claim_run(b, self, (to, len), (stride, descriptor));
        }
        b.call(self.release, &[object]);
        fresh
    }
}

/// The width a scalar `size` bytes wide is read and written as, where it
/// is one.
fn scalar_width(size: u64, word_bits: u16) -> Option<Width> {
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
fn copy_run(
    b: &mut Builder<'_>,
    (width, stride): (Width, u64),
    (read, write): (ValueId, ValueId),
    count: ValueId,
    backward: bool,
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
        let from = if backward {
            b.binary(Binary::Sub, from, step)
        } else {
            b.binary(Binary::Add, from, step)
        };
        let to = b.binary(Binary::Add, to, step);
        let next = [b.convert(A, from), b.convert(A, to)];
        b.continue_(&next);
    });
}

/// The greater of two words.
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
fn in_place(
    b: &mut Builder<'_>,
    (buffer, start, len): (ValueId, ValueId, ValueId),
    (from, from_start, count): (ValueId, ValueId, ValueId),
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

/// The lesser of two words.
fn lesser(b: &mut Builder<'_>, left: ValueId, right: ValueId) -> ValueId {
    let less = b.compare(Relation::Less, left, right);
    b.if_(less, &[W], |b| b.yield_(&[left]), |b| b.yield_(&[right]))[0]
}

/// Where element `index` of `object` begins, its elements `stride` apart.
fn element_at(
    b: &mut Builder<'_>,
    object: ValueId,
    (stride, index): (ValueId, ValueId),
    word_bits: u16,
) -> ValueId {
    let header = number(b, ELEMENTS * u64::from(word_bits / 8));
    let skipped = b.binary(Binary::Mul, index, stride);
    let bytes = b.binary(Binary::Add, header, skipped);
    byte_offset(b, object, bytes)
}

const SMALL_BYTES: u64 = 256;
const SCALAR_BUFFERS: u64 = 3;

/// A bounded alternative to arena growth for short scalar sequences.
/// Slots share the regular buffer header and are outside the heap arena ring. A claim of
/// zero makes a slot available. Every other count has its normal ownership
/// meaning, including in-place writes when only one sequence holds the slot.
fn scalar_workspace(p: &mut Program, heap: FunctionId) -> FunctionId {
    let slot_bytes = ELEMENTS * 8 + SMALL_BYTES;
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
pub(super) fn input_storage(p: &mut Program, capacity: u64) -> DataId {
    let bytes = (ELEMENTS * 8 + capacity).next_multiple_of(8);
    p.global(&vec![
        0;
        usize::try_from(2 * bytes).expect("bounded input size")
    ])
}

/// A slot is free when its last sequence or slice has released it. Like the
/// scalar workspace, these objects lie outside the heap's scanned arenas.
pub(super) fn acquire_input(
    b: &mut Builder<'_>,
    storage: DataId,
    limit: u64,
    fresh: impl FnOnce(&mut Builder) -> ValueId,
) -> ValueId {
    let first = b.address_of(storage);
    let offset = number(b, (ELEMENTS * 8 + limit).next_multiple_of(8));
    let second = byte_offset(b, first, offset);
    // A slot is laid out as `allocate` lays out a fresh buffer, whatever
    // the last sequence it held left in it: holding nothing, so nothing
    // reads a run of it as already written, and describing nothing.
    let object = |b: &mut Builder, at: ValueId| {
        let one = number(b, 1);
        let none = number(b, 0);
        let capacity = number(b, limit);
        b.store(Width::Word, at, Offset::Words(1), one);
        b.store(Width::Word, at, Offset::Words(CAPACITY), capacity);
        b.store(Width::Word, at, Offset::Words(LOW), capacity);
        b.store(Width::Word, at, Offset::Words(HIGH), none);
        b.store(Width::Word, at, Offset::Words(STRIDE), one);
        b.store(Width::Word, at, Offset::Words(DESCRIPTOR), none);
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

/// The bytes each element of a buffer one `stride` apart is allocated: its
/// stride, and a byte for an element that takes none, so that a sequence
/// is never longer than the memory holding it is bytes, which is what
/// bounds a length by a target's address space
/// ([`crate::platform::Routines::length`]).
fn allocated_stride(b: &mut Builder<'_>, stride: ValueId) -> ValueId {
    let zero = number(b, 0);
    let none = b.compare(Relation::Equal, stride, zero);
    b.binary(Binary::Add, stride, none)
}

fn buffer_bytes(b: &mut Builder, capacity: ValueId, stride: ValueId, word_bytes: u64) -> ValueId {
    let each = allocated_stride(b, stride);
    let elements = b.binary(Binary::Mul, capacity, each);
    let fixed = number(b, (ELEMENTS - 3) * word_bytes);
    b.binary(Binary::Add, elements, fixed)
}

/// Allocate a buffer with room for `capacity` elements one `stride` apart,
/// described by `descriptor`, holding none of them yet and claims for none.
/// `allocate` takes the bytes after the header's third word.
pub(super) fn allocate(
    b: &mut Builder<'_>,
    allocate: FunctionId,
    (stride, descriptor): (ValueId, ValueId),
    capacity: ValueId,
    word_bytes: u64,
) -> ValueId {
    let bytes = buffer_bytes(b, capacity, stride, word_bytes);
    let object = b.call_one(allocate, &[bytes]);
    let none = number(b, 0);
    b.store(Width::Word, object, Offset::Words(CAPACITY), capacity);
    b.store(Width::Word, object, Offset::Words(LOW), capacity);
    b.store(Width::Word, object, Offset::Words(HIGH), none);
    b.store(Width::Word, object, Offset::Words(STRIDE), stride);
    b.store(Width::Word, object, Offset::Words(DESCRIPTOR), descriptor);
    object
}

/// `seq.move(source, dest, bytes)`: copy a run of bytes, a word at a time
/// while a word is left and a byte at a time after.
fn define_move(program: &mut Program, word_bits: u16) -> FunctionId {
    let word = u64::from(word_bits / 8);
    let id = program.declare("seq.move", &[A, A, W], &[]);
    program.define(id, |b, args| {
        let (source, dest, bytes) = (args[0], args[1], args[2]);
        let zero = number(b, 0);
        let whole = number(b, word);
        let tail = b.binary(Binary::Mod, bytes, whole);
        let words = b.binary(Binary::Sub, bytes, tail);
        let copy = |b: &mut Builder<'_>, (from, to): (ValueId, ValueId), width, step| {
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
        copy(b, (zero, words), Width::Word, word);
        copy(b, (words, bytes), Width::Byte, 1);
        b.ret(&[]);
    });
    id
}

/// Release a buffer: where this is the last claim, every element it holds
/// claims for, then the block.
fn define_release(program: &mut Program, runtime: Runtime) {
    program.define(runtime.release, |b, args| {
        let object = args[0];
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = number(b, 1);
        let last = b.compare(Relation::Equal, refs, one);
        b.when(last, |b| {
            let descriptor = b.load(Width::Word, object, Offset::Words(DESCRIPTOR));
            b.when(descriptor, |b| {
                let low = b.load(Width::Word, object, Offset::Words(LOW));
                let high = b.load(Width::Word, object, Offset::Words(HIGH));
                runtime.release_elements(b, (object, descriptor), (low, high));
            });
        });
        b.call(runtime.block, &[object]);
        b.ret(&[]);
    });
}

/// `seq.reserve.n(object, start, len)`: room for one element of `element`
/// before the sequence of `len` from `start` of a buffer whose claim this
/// takes, answering a buffer nothing else holds whose element before where
/// the sequence then starts holds no claim.
fn define_reserve(
    program: &mut Program,
    id: FunctionId,
    (element, descriptor): (&Packed, Option<DataId>),
    runtime: Runtime,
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
                // Nothing else can see this buffer, so the element in front
                // of the sequence is ours: free it of whatever a longer
                // sequence left there, and count it as held from now on.
                if descriptor.is_some() {
                    let slot = b.binary(Binary::Sub, start, one);
                    runtime.claim_slots(b, object, (slot, start));
                }
                b.yield_(&[object]);
            },
            |b| {
                // Shared, or with no room in front: copy the sequence to the
                // end of a buffer with as much room again in front.
                let layout = (element, descriptor);
                let total = b.binary(Binary::Add, len, one);
                let fresh = runtime.grown(b, (object, start, len), total, layout, Placed::AtEnd);
                b.yield_(&[fresh]);
            },
        );
        b.ret(&result);
    });
}

/// A layout's stride and descriptor, known before the program runs, as the
/// words a buffer's header holds them in.
fn static_layout(
    b: &mut Builder<'_>,
    element: &Packed,
    descriptor: Option<DataId>,
) -> (ValueId, ValueId) {
    let stride = number(b, element.size);
    let described = match descriptor {
        Some(data) => {
            let at = b.address_of(data);
            b.convert(W, at)
        }
        None => number(b, 0),
    };
    (stride, described)
}

/// Define the copies growing by another sequence's elements calls.
fn define_copies(program: &mut Program, runtime: Runtime, reversed: &[u64]) -> Copies {
    let copy = program.declare("seq.copy", &[A, A, W, A], &[]);
    define_copy(program, copy, runtime);
    let copy_reversed = program.declare("seq.copy_reversed", &[A, A, W, A], &[]);
    define_copy_reversed(program, copy_reversed, runtime, reversed);
    let reverse = program.declare("seq.reverse", &[A, W, A], &[]);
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
fn define_room(
    program: &mut Program,
    id: FunctionId,
    (element, descriptor): (&Packed, Option<DataId>),
    runtime: Runtime,
) {
    program.define(id, |b, args| {
        let (target, start, len, count) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = b.load(Width::Word, target, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let both = b.both(alone, |b| {
            let short = b.compare(Relation::Less, start, count);
            b.binary(Binary::Sub, one, short)
        });
        b.exit_if(both, |b| {
            let first = b.binary(Binary::Sub, start, count);
            if descriptor.is_some() {
                runtime.claim_slots(b, target, (first, start));
            }
            b.ret(&[target]);
        });
        let layout = (element, descriptor);
        let total = b.binary(Binary::Add, len, count);
        let fresh = runtime.grown(b, (target, start, len), total, layout, Placed::AtEnd);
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
fn define_after(
    program: &mut Program,
    id: FunctionId,
    (element, descriptor): (&Packed, Option<DataId>),
    runtime: Runtime,
) {
    program.define(id, |b, args| {
        let (object, start, len, count) = (args[0], args[1], args[2], args[3]);
        let one = number(b, 1);
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let end = b.binary(Binary::Add, start, len);
        let past = b.binary(Binary::Add, end, count);
        let both = b.both(alone, |b| {
            let capacity = b.load(Width::Word, object, Offset::Words(CAPACITY));
            let short = b.compare(Relation::Less, capacity, past);
            b.binary(Binary::Sub, one, short)
        });
        b.exit_if(both, |b| {
            if descriptor.is_some() {
                runtime.claim_slots(b, object, (end, past));
            }
            b.ret(&[object]);
        });
        let layout = (element, descriptor);
        let total = b.binary(Binary::Add, len, count);
        let fresh = runtime.grown(b, (object, start, len), total, layout, Placed::AtStart);
        b.ret(&[fresh]);
    });
}

/// `seq.own.n(object, start, len, index)`: a buffer nothing else holds
/// holding the sequence of `len` from `start` of `object`, whose claim this
/// takes, with what its element `index` holds given up, free to write.
///
/// One nothing else holds is the answer. Otherwise its elements are copied
/// to the end of one with as much room again in front, and at least
/// [`MINIMUM_CAPACITY`], as a push would, each claimed again, and the
/// copy's element `index` gives up what it was just claimed for.
fn define_own(
    program: &mut Program,
    id: FunctionId,
    (element, descriptor): (&Packed, Option<DataId>),
    runtime: Runtime,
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
                    let layout = (element, descriptor);
                    let fresh = runtime.grown(b, (object, start, len), len, layout, Placed::AtEnd);
                    let capacity = b.load(Width::Word, fresh, Offset::Words(CAPACITY));
                    let first = b.binary(Binary::Sub, capacity, len);
                    b.yield_(&[fresh, first]);
                },
            );
            (result[0], result[1])
        };
        if descriptor.is_some() {
            let described = b.load(Width::Word, owned, Offset::Words(DESCRIPTOR));
            let at = b.binary(Binary::Add, first, index);
            let past = b.binary(Binary::Add, at, one);
            runtime.release_elements(b, (owned, described), (at, past));
        }
        b.ret(&[owned]);
    });
}

/// `seq.copy(source, dest, count, like)`: copy `count` elements of `like`'s
/// layout, taking another claim to what each holds. A layout of scalars is
/// a copy of bytes and nothing else.
fn define_copy(program: &mut Program, id: FunctionId, runtime: Runtime) {
    program.define(id, |b, args| {
        let (source, dest, count, like) = (args[0], args[1], args[2], args[3]);
        let stride = b.load(Width::Word, like, Offset::Words(STRIDE));
        let described = b.load(Width::Word, like, Offset::Words(DESCRIPTOR));
        let bytes = b.binary(Binary::Mul, count, stride);
        b.call(runtime.moving, &[source, dest, bytes]);
        claim_run(b, runtime, (dest, count), (stride, described));
        b.ret(&[]);
    });
}

/// `seq.copy_reversed(last, dest, count, like)`: copy `count` elements
/// ending with the one at `last`, last first, taking another claim to what
/// each holds.
fn define_copy_reversed(program: &mut Program, id: FunctionId, runtime: Runtime, strides: &[u64]) {
    program.define(id, |b, args| {
        let (last, dest, count, like) = (args[0], args[1], args[2], args[3]);
        let stride = b.load(Width::Word, like, Offset::Words(STRIDE));
        let described = b.load(Width::Word, like, Offset::Words(DESCRIPTOR));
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
            moved(b, runtime, (read, write), (stride, strides));
            let one = number(b, 1);
            let next = b.binary(Binary::Add, at, one);
            b.continue_(&[next]);
        });
        claim_run(b, runtime, (dest, count), (stride, described));
        b.ret(&[]);
    });
}

/// `seq.reverse(first, count, like)`: turn round, where they lie, the
/// `count` elements of `like`'s layout from `first`: the first and last
/// exchanged, then the second and the one before the last, until they meet.
/// Nothing is claimed or given up, since every element is still held once.
/// One element of `stride` bytes moved from `read` to `write`: an element
/// one, two, four or a word's bytes wide, of the widths `strides` says
/// elements copied so have, is read and written as one, and any other moved
/// by a call.
fn moved(
    b: &mut Builder<'_>,
    runtime: Runtime,
    (read, write): (ValueId, ValueId),
    (stride, strides): (ValueId, &[u64]),
) {
    // Only the widths elements copied so have, and only where a word has
    // room for the test: a 16-bit machine's call is smaller than its tests.
    let widths: Vec<(u64, Width)> = [
        (1, Width::Byte),
        (2, Width::Bits16),
        (4, Width::Bits32),
        (8, Width::Word),
    ]
    .into_iter()
    .filter(|&(bytes, _)| {
        runtime.word_bits() >= 32
            && bytes * 8 <= u64::from(runtime.word_bits())
            && strides.contains(&bytes)
    })
    .collect();
    each(b, runtime, (read, write, stride), &widths);
}

/// `moved` by the first of `widths` from the last, and by a call where
/// none is as wide as an element.
fn each(
    b: &mut Builder<'_>,
    runtime: Runtime,
    (read, write, stride): (ValueId, ValueId, ValueId),
    widths: &[(u64, Width)],
) {
    let Some((&(bytes, width), rest)) = widths.split_last() else {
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
            each(b, runtime, (read, write, stride), rest);
            b.yield_(&[]);
        },
    );
}

fn define_reverse(program: &mut Program, id: FunctionId, word_bits: u16) {
    let word = u64::from(word_bits / 8);
    program.define(id, |b, args| {
        let (first, count, like) = (args[0], args[1], args[2]);
        let stride = b.load(Width::Word, like, Offset::Words(STRIDE));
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
            exchange(b, (low, high), (zero, words), (Width::Word, word));
            exchange(b, (low, high), (words, stride), (Width::Byte, 1));
            let low_next = b.binary(Binary::Add, low_at, stride);
            let high_next = b.binary(Binary::Sub, high_at, stride);
            let low_next = b.convert(A, low_next);
            let high_next = b.convert(A, high_next);
            b.continue_(&[low_next, high_next]);
        });
        b.ret(&[]);
    });
}

/// Exchange the bytes from `from` to `to` of the elements at `low` and
/// `high`, `step` bytes of `width` at a time.
fn exchange(
    b: &mut Builder<'_>,
    (low, high): (ValueId, ValueId),
    (from, to): (ValueId, ValueId),
    (width, step): (Width, u64),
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

/// Take another claim to what each of `count` elements from `dest` holds,
/// as `described` lists, where it lists anything.
fn claim_run(
    b: &mut Builder<'_>,
    runtime: Runtime,
    (dest, count): (ValueId, ValueId),
    (stride, described): (ValueId, ValueId),
) {
    let zero = number(b, 0);
    let none = b.compare(Relation::Equal, described, zero);
    b.unless(none, |b| {
        b.call(runtime.claiming, &[dest, count, stride, described]);
    });
}

/// Take or give up, as `giving` says, the claims each element from `from`
/// up to `to` holds, where `element` says each lies, as the descriptor at
/// `descriptor` lists them. Where it lists one claim alone, a natural, as a
/// list of naturals' does, where it lies and what it is are read once
/// rather than once an element, and an immediate costs one test.
fn each_claim(
    b: &mut Builder<'_>,
    (claims, giving): (Claims, bool),
    descriptor: ValueId,
    (from, to): (ValueId, ValueId),
    element: &dyn Fn(&mut Builder<'_>, ValueId) -> ValueId,
) {
    let single = one_natural(b, descriptor);
    let walk = |b: &mut Builder<'_>, each: &mut dyn FnMut(&mut Builder<'_>, ValueId)| {
        each_element(b, (from, to), element, each);
    };
    b.if_(
        single,
        &[],
        |b| {
            let leaf = b.load(Width::Word, descriptor, Offset::Words(1));
            walk(b, &mut |b, place| {
                let place = byte_offset(b, place, leaf);
                let value = b.load(Width::Word, place, Offset::Words(0));
                if giving {
                    claims.release(b, NATURAL, value);
                } else {
                    let natural = number(b, NATURAL);
                    claims.claim(b, natural, value);
                }
            });
            b.yield_(&[]);
        },
        |b| {
            walk(b, &mut |b, place| {
                claims.each(b, (descriptor, place), &mut |b, kind, value| {
                    if giving {
                        claims.release_by_kind(b, kind, value);
                    } else {
                        claims.claim(b, kind, value);
                    }
                });
            });
            b.yield_(&[]);
        },
    );
}

/// One where the descriptor at `descriptor` lists one claim alone, a
/// natural.
fn one_natural(b: &mut Builder<'_>, descriptor: ValueId) -> ValueId {
    let count = b.load(Width::Word, descriptor, Offset::Words(0));
    let kind = b.load(Width::Word, descriptor, Offset::Words(2));
    let one = number(b, 1);
    let alone = b.compare(Relation::Equal, count, one);
    b.both(alone, |b| {
        let natural = number(b, NATURAL);
        b.compare(Relation::Equal, kind, natural)
    })
}

/// Do `each` with where each element from `from` up to `to` lies, as
/// `element` says.
fn each_element(
    b: &mut Builder<'_>,
    (from, to): (ValueId, ValueId),
    element: &dyn Fn(&mut Builder<'_>, ValueId) -> ValueId,
    each: &mut dyn FnMut(&mut Builder<'_>, ValueId),
) {
    b.loop_(&[from], &[], |b, state| {
        let at = state[0];
        let more = b.compare(Relation::Less, at, to);
        b.exit_unless(more, |b| b.break_(&[]));
        let place = element(b, at);
        each(b, place);
        let one = number(b, 1);
        let next = b.binary(Binary::Add, at, one);
        b.continue_(&[next]);
    });
}

/// `seq.give(object, descriptor, from, to)` gives up the claims elements
/// `from` up to `to` of `object` hold, and `seq.claim(dest, count, stride,
/// descriptor)` takes another claim to what each of the `count` elements
/// from `dest`, `stride` apart, holds, as the descriptor, never nought,
/// lists them: one routine each, which every release and copy of elements
/// holding claims calls.
fn define_claims(program: &mut Program, runtime: Runtime) {
    let word_bits = runtime.word_bits();
    program.define(runtime.giving, |b, args| {
        let (object, descriptor, from, to) = (args[0], args[1], args[2], args[3]);
        let descriptor = b.convert(A, descriptor);
        let stride = b.load(Width::Word, object, Offset::Words(STRIDE));
        each_claim(
            b,
            (runtime.claims, true),
            descriptor,
            (from, to),
            &|b, at| element_at(b, object, (stride, at), word_bits),
        );
        b.ret(&[]);
    });
    program.define(runtime.claiming, |b, args| {
        let (dest, count, stride, descriptor) = (args[0], args[1], args[2], args[3]);
        let descriptor = b.convert(A, descriptor);
        let zero = number(b, 0);
        each_claim(
            b,
            (runtime.claims, false),
            descriptor,
            (zero, count),
            &|b, at| {
                let distance = b.binary(Binary::Mul, at, stride);
                byte_offset(b, dest, distance)
            },
        );
        b.ret(&[]);
    });
}
