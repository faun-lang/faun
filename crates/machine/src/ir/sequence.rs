//! Runtime support for sequence buffers.
//! A slice shares its buffer and can change its start and length without
//! copying.
//! The buffer shares the natural allocator header, and word 2 is capacity.
//! Where elements hold claims, words 3 and 4 bound the slots counted as
//! holding them, and word 5 says which of its family's elements a buffer
//! holds, where the family has several.
//! Elements follow in [`super::packing`] layout: see [`Header`].
//! Only an unshared buffer permits writes in place.
//! Growth at the front copies the sequence to the end of the new buffer.
//! At least [`MINIMUM_CAPACITY`] elements keep copying bounded over repeated
//! pushes.

mod runtime;
use super::data_layout::element_at;
use runtime::copy_run;
use runtime::define_after;
use runtime::define_concat;
use runtime::define_copies;
use runtime::define_grow;
use runtime::define_own;
use runtime::define_release;
use runtime::define_reserve;
use runtime::define_room;
use runtime::define_takers;
use runtime::define_walkers;
use runtime::in_place;
use runtime::scalar_width;
use runtime::scalar_workspace;
use runtime::{CopyOrder, Destination, ElementLayout, Mover, Runtime, Walkers, room_for};
pub(super) use runtime::{acquire_input, allocate, input_storage};

use std::collections::BTreeMap;

use super::ListForm;
use super::block::Overlap;
use super::cell::{Claims, Families, Family, Last, Releases, byte_offset, number};
use super::natural::{Helper, Library as NaturalLibrary, SmallPaths};
use super::packing::Packed;
use super::{
    Alignment, Binary, BufferMove, BufferSlice, Builder, Class, FunctionId, Offset, Program,
    Relation, ShapeId, ValueId, Width,
};

const A: Class = Class::Address;
const W: Class = Class::Word;

use super::data_layout::CAPACITY;
pub(super) use super::data_layout::Header;
const LOW: i32 = 3;
pub(super) const HIGH: i32 = 4;
const VARIANT: i32 = 5;
pub(super) const DECIMAL_TAG: u64 = 1 << 63;
pub(super) const NEGATIVE_TAG: u64 = 1 << 62;
pub(super) const DECIMAL_FLAGS: u64 = DECIMAL_TAG | NEGATIVE_TAG;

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
    pub form: ListForm,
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
}

impl Held {
    /// What gives up the buffer.
    const fn last(&self) -> Last {
        Last {
            routine: self.buffer,
            code: None,
            internal: false,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Key {
    form: ListForm,
    stride: u64,
    managed: Vec<(u64, u64)>,
    held: Held,
}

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

#[derive(Clone, Copy)]
pub(super) struct ByteConcat {
    pub(super) checked: bool,
    pub(super) decimal: Option<u64>,
}

struct Writer {
    function: FunctionId,
    format: ByteConcat,
}

impl Writer {
    fn define(
        program: &mut Program,
        runtime: Runtime,
        fail: FunctionId,
        format: ByteConcat,
    ) -> Self {
        let function = define_concat(
            program,
            runtime,
            format.checked.then_some(fail),
            format.decimal,
        );
        Self { function, format }
    }

    fn total(&self, b: &mut Builder, parts: &[BufferSlice], dynamic: u32) -> ValueId {
        // The sum fits a word. Expose it to constant folding and reuse
        // instead of loading the lengths back from the descriptor table.
        let mut total = number(b, 0);
        for (at, part) in parts.iter().enumerate() {
            let len = if dynamic & (1 << at) == 0 {
                part.len
            } else {
                runtime::unmarked(b, part.len, self.format.decimal)
            };
            total = b.binary(Binary::Add, total, len);
        }
        total
    }
}

pub(super) struct Library {
    held: BTreeMap<(Family, ShapeId), Held>,
    walkers: BTreeMap<Key, Walkers>,
    routines: BTreeMap<(Growth, Key), FunctionId>,
    /// `seq.grow.n(object, start, len, total)` for each layout and placement.
    grows: BTreeMap<(Placed, Key), FunctionId>,
    concat: Option<Writer>,
    copies: Option<Copies>,
    moving: Mover,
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
    /// An inline slice has no header to inspect or claim to transfer.
    BothViews,
    FirstView,
    LastView,
    /// The second slice is one or two bytes of immutable static data.
    ShortStatic,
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

impl<'a> Element<'a> {
    fn address(
        self,
        b: &mut Builder<'_>,
        buffer: ValueId,
        index: ValueId,
        word_bits: u16,
    ) -> ValueId {
        self.form.read(b, buffer, self.packed, index, word_bits)
    }

    fn header(self) -> Header {
        self.form.header(self.packed)
    }

    fn claims(self) -> impl Iterator<Item = ((u64, u64), Last)> + 'a {
        self.packed
            .managed()
            .zip(self.held.leaves.iter().copied())
            .filter(|(_, last)| !last.internal)
    }

    /// The same, each with its index among the element's leaves.
    pub(super) fn claims_at(self) -> impl Iterator<Item = (usize, ((u64, u64), Last))> + 'a {
        let leaves = self.packed.leaves.iter().enumerate();
        leaves
            .filter(|(_, leaf)| leaf.kind != super::packing::SCALAR)
            .map(|(at, _)| at)
            .zip(self.claims_all())
            .filter(|(_, (_, last))| !last.internal)
    }

    fn claims_all(self) -> impl Iterator<Item = ((u64, u64), Last)> + 'a {
        self.packed.managed().zip(self.held.leaves.iter().copied())
    }

    /// What taking a claim to what an element holds depends on: how it is
    /// laid out, and the code the address of each cell it holds has.
    fn taken(self) -> (u64, Vec<(u64, u64)>, Vec<Option<u64>>) {
        let (managed, codes) = self.claims().map(|(leaf, last)| (leaf, last.code)).unzip();
        (self.packed.size, managed, codes)
    }
}

fn key(element: Element<'_>) -> Key {
    let packed = element.packed;
    Key {
        form: element.form,
        stride: element.form.step(packed),
        managed: element.claims().map(|(leaf, _)| leaf).collect(),
        held: element.held.clone(),
    }
}

impl Library {
    /// Reserve a managed buffer. Its initialized interval starts empty.
    pub(super) fn empty_room(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        count: ValueId,
    ) -> ValueId {
        let fresh = self
            .runtime
            .destination(
                b,
                count,
                ElementLayout {
                    element,
                    walkers: None,
                },
            )
            .fresh;
        let zero = number(b, 0);
        b.store(Width::Word, fresh, Offset::Words(LOW), zero);
        b.store(Width::Word, fresh, Offset::Words(HIGH), zero);
        fresh
    }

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
        let naturals = self.naturals_only(element);
        if element.claims().next().is_some() && !naturals {
            let room = b.call_one(reserve, &[buffer, start, len]);
            let front = self.started(b, element, BufferSlice::new(buffer, start, len), room, one);
            return [room, front];
        }
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let alone = b.compare(Relation::Equal, refs, one);
        let both = b.both(alone, |b| {
            let zero = number(b, 0);
            let room = b.compare(Relation::Less, zero, start);
            if !naturals {
                return room;
            }
            b.both(room, |b| {
                let slot = b.binary(Binary::Sub, start, one);
                self.fresh_slot(b, element, buffer, slot)
            })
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
                let sequence = BufferSlice::new(buffer, start, len);
                let front = self.reserved_front(b, element, sequence, room, naturals);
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
        let owned = if self.giving == SmallPaths::Call || element.claims().count() > INLINE_GIVING {
            b.call_one(own, &[buffer, start, len, index])
        } else if element.claims().next().is_some() {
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
        self.replaced_at(
            b,
            element,
            BufferSlice::new(buffer, start, len),
            owned,
            index,
        )
    }

    /// Where the sequence starts in `owned`, the buffer written, and where
    /// its element `index` lies.
    fn replaced_at(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
        owned: ValueId,
        index: ValueId,
    ) -> [ValueId; 3] {
        let zero = number(b, 0);
        let front = self.started(b, element, sequence, owned, zero);
        let at = b.binary(Binary::Add, front, index);
        let written = element.address(b, owned, at, self.word_bits);
        [owned, front, written]
    }

    /// Where a sequence starts in `room`, the routine's answer for one more
    /// element before it: a buffer it moved to, where nothing else could
    /// be written here, and otherwise, where a slot holding a claim may be
    /// written where it lies, either.
    fn reserved_front(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
        room: ValueId,
        naturals: bool,
    ) -> ValueId {
        let one = number(b, 1);
        if naturals {
            return self.started(b, element, sequence, room, one);
        }
        let capacity = element.header().capacity(b, room, self.word_bits);
        let longer = b.binary(Binary::Add, sequence.len, one);
        b.binary(Binary::Sub, capacity, longer)
    }

    /// Whether every leaf of `element` holding a claim is a natural, of an
    /// element its buffer's family holds alone, where claims are counted
    /// inline: a slot written with one is then written here where it holds
    /// nothing to give up, as [`Self::fresh_slot`] finds.
    fn naturals_only(&self, element: Element<'_>) -> bool {
        self.giving == SmallPaths::Inline
            && element.held.variant.is_none()
            && element.claims().next().is_some()
            && element
                .claims()
                .all(|((_, kind), _)| kind == super::packing::NATURAL)
    }

    /// Whether `slot` of `buffer`, just before its sequence, may be
    /// written without the routine: where it adjoins the slots counted as
    /// holding claims, they are made to count it; where it is one of them,
    /// it holds only naturals small enough to hold no claim, so nothing is
    /// given up. Otherwise the routine counts it and gives up what it holds.
    fn fresh_slot(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        buffer: ValueId,
        slot: ValueId,
    ) -> ValueId {
        let one = number(b, 1);
        let beside = b.binary(Binary::Add, slot, one);
        let low = b.load(Width::Word, buffer, Offset::Words(LOW));
        let adjoining = b.compare(Relation::Equal, beside, low);
        b.if_(
            adjoining,
            &[W],
            |b| {
                b.store(Width::Word, buffer, Offset::Words(LOW), slot);
                let yes = number(b, 1);
                b.yield_(&[yes]);
            },
            |b| {
                let high = b.load(Width::Word, buffer, Offset::Words(HIGH));
                let past = b.binary(Binary::Sub, slot, low);
                let counted = b.binary(Binary::Sub, high, low);
                let within = b.compare(Relation::Less, past, counted);
                let held = b.both(within, |b| self.immediate_at(b, element, buffer, slot));
                b.yield_(&[held]);
            },
        )[0]
    }

    /// Whether every natural `slot` of `buffer` holds is immediate.
    fn immediate_at(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        buffer: ValueId,
        slot: ValueId,
    ) -> ValueId {
        let place = element.address(b, buffer, slot, self.word_bits);
        let mut immediate = number(b, 1);
        for ((offset, _), _) in element.claims() {
            let bytes = number(b, offset);
            let leaf = byte_offset(b, place, bytes);
            let value = b.load(Width::Word, leaf, Offset::Words(0));
            let tag = b.convert(Class::fixed(1), value);
            let zero = number(b, 0);
            let small = b.compare(Relation::Equal, tag, zero);
            immediate = b.both(immediate, |_| small);
        }
        immediate
    }

    /// Whether [`Library::replace_keeping`] can write a replacement of
    /// `element` whose leaves `kept` keep the claim the element held:
    /// where the others are few enough to give up here.
    pub(super) fn keeps_claims(&self, element: Element<'_>, kept: &[usize]) -> bool {
        let others = element.claims_at().filter(|(leaf, _)| !kept.contains(leaf));
        self.giving == SmallPaths::Inline
            && !kept.is_empty()
            && kept
                .iter()
                .all(|leaf| element.claims_at().any(|(at, _)| at == *leaf))
            && others.count() <= INLINE_GIVING
    }

    /// As [`Library::replace`], where the new element's leaves `kept` are
    /// what the element replaced held there, and no claim was taken for
    /// them: in a buffer nothing else holds, the claim the old element
    /// held is the new one's, so only its other leaves are given up. A
    /// shared buffer is copied by the routine, which gives up the copy's
    /// claims to every leaf, and `reclaim` takes back each kept one's.
    pub(super) fn replace_keeping(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        index: ValueId,
        kept: &[usize],
        reclaim: impl Fn(&mut Builder<'_>, usize),
    ) -> [ValueId; 3] {
        let own = self.routines[&(Growth::Replace, key(element))];
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        let owned = b.if_(
            alone,
            &[A],
            |b| {
                let at = b.binary(Binary::Add, start, index);
                let place = element.address(b, buffer, at, self.word_bits);
                for (_, ((offset, kind), last)) in
                    element.claims_at().filter(|(leaf, _)| !kept.contains(leaf))
                {
                    let bytes = number(b, offset);
                    let leaf = byte_offset(b, place, bytes);
                    let known = b.load(Width::Word, leaf, Offset::Words(0));
                    self.claims.release_replaced(b, kind, known, last);
                }
                b.yield_(&[buffer]);
            },
            |b| {
                let fresh = b.call_one(own, &[buffer, start, len, index]);
                for &leaf in kept {
                    reclaim(b, leaf);
                }
                b.yield_(&[fresh]);
            },
        )[0];
        self.replaced_at(
            b,
            element,
            BufferSlice::new(buffer, start, len),
            owned,
            index,
        )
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
        b.if_(
            alone,
            &[A],
            |b| {
                let at = b.binary(Binary::Add, start, index);
                let place = element.address(b, buffer, at, self.word_bits);
                for ((offset, kind), last) in element.claims() {
                    let bytes = number(b, offset);
                    let leaf = byte_offset(b, place, bytes);
                    let known = b.load(Width::Word, leaf, Offset::Words(0));
                    self.claims.release_replaced(b, kind, known, last);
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
        let written = element.address(b, buffer, at, self.word_bits);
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
        let grow = self.grows[&(Placed::AtEnd, key(element))];
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        assert!(element.claims().next().is_none());
        let owned = b.if_(
            alone,
            &[A, W],
            |b| b.yield_(&[buffer, start]),
            |b| {
                // Scalar copies have no claim range. As in reserved,
                // ask the doubling helper for half the final length.
                let rounded = b.binary(Binary::Add, len, one);
                let half = b.shift(W, super::Direction::Down, rounded, 1);
                let fresh = b.call_one(grow, &[buffer, start, len, half]);
                let capacity = element.header().capacity(b, fresh, self.word_bits);
                let front = b.binary(Binary::Sub, capacity, len);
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
                if self.copied_width(element.packed).is_some() || self.bytes_turned_here(element) {
                    self.turn(b, element, from_run);
                } else {
                    let first = element.address(b, from, from_start, self.word_bits);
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
        let into = element.address(b, room, front, self.word_bits);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = element.address(b, from, last, self.word_bits);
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

    /// `count` elements of one scalar each, `stride` bytes apart, copied
    /// front to back from `from` to `to`.
    fn copy_forward(
        &self,
        b: &mut Builder<'_>,
        width: Width,
        stride: u64,
        run: BufferMove,
        overlap: Overlap,
    ) {
        // A loop of whole elements here costs less than a call to a shared
        // copy: fannkuch-redux ran 1.8% more instructions with the call.
        match self.moving {
            Mover::Block => {
                let step = number(b, stride);
                let bytes = b.binary(Binary::Mul, run.count, step);
                self.moving
                    .copy(b, BufferMove::new(run.from, bytes, run.to), overlap);
            }
            Mover::Shared { .. } | Mover::Routine(_) => {
                copy_run(b, width, stride, run, CopyOrder::Forward);
            }
        }
    }

    /// Whether a sequence of `element` is turned round a byte at a time
    /// where it is turned: on a 16-bit machine, whose exchange of a byte is
    /// short, while the routine's general stride walks a word loop and a
    /// byte loop for each pair.
    const fn bytes_turned_here(&self, element: Element<'_>) -> bool {
        self.word_bits == 16 && element.form.step(element.packed) == 1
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
            },
        );
        let front = b.binary(Binary::Sub, capacity, total);
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let last = b.binary(Binary::Sub, past, one);
        let last = element.address(b, buffer, last, self.word_bits);
        let into = element.address(b, fresh, front, self.word_bits);
        copy_run(
            b,
            width,
            element.packed.size,
            BufferMove::new(last, count, into),
            CopyOrder::Reverse,
        );
        let rest = element.address(b, buffer, start, self.word_bits);
        let after = b.binary(Binary::Add, front, count);
        let after = element.address(b, fresh, after, self.word_bits);
        let run = BufferMove::new(rest, len, after);
        self.copy_forward(b, width, element.packed.size, run, Overlap::Disjoint);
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
    /// [`Library::copied_width`] gives a width, or
    /// [`Library::bytes_turned_here`] says is turned here; any other
    /// through the routine.
    pub(super) fn turn(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice {
            buffer,
            start: from_start,
            len: count,
        }: BufferSlice,
    ) {
        let first = element.address(b, buffer, from_start, self.word_bits);
        let step = element.form.step(element.packed);
        let width = if step == u64::from(self.word_bits / 8) {
            Width::Word
        } else if self.bytes_turned_here(element) {
            Width::Byte
        } else if let Some(width) = self.copied_width(element.packed) {
            width
        } else {
            let copies = self.copies.expect("growing by a sequence copies one");
            let stride = number(b, element.form.step(element.packed));
            b.call(copies.reverse, &[first, count, stride]);
            return;
        };
        // An empty sequence leaves the last index below the first, avoiding an
        // extra join.
        let one = number(b, 1);
        let past = b.binary(Binary::Add, from_start, count);
        let at = b.binary(Binary::Sub, past, one);
        let last = element.address(b, buffer, at, self.word_bits);
        let stride = number(b, element.form.step(element.packed));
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
        match join {
            JoinBuffer::BothViews => {
                let len = b.binary(Binary::Add, first.len, then.len);
                let buffer = self.fixed_pieces(b, element, &[first, then], len);
                [buffer, number(b, 0)]
            }
            JoinBuffer::FirstView => {
                self.place(b, element, then, [first], super::reserved::End::Front)
            }
            JoinBuffer::LastView => {
                self.place(b, element, first, [then], super::reserved::End::Back)
            }
            JoinBuffer::ShortStatic => self.append_short(b, element, first, then),
            JoinBuffer::Shared => self.extended(b, element, first, then, Joining::Run),
            JoinBuffer::Separate => {
                let Some(&routine) = self.routines.get(&(Growth::Join, key(element))) else {
                    return self.extended(b, element, first, then, Joining::After);
                };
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
        }
    }

    /// Reserve at the writable end of the owned slice before copying
    /// borrowed byte ranges. The holder lives through the copy.
    pub(super) fn place<const N: usize>(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        first: BufferSlice,
        parts: [BufferSlice; N],
        end: super::reserved::End,
    ) -> [ValueId; 2] {
        let mut count = parts[0].len;
        for part in &parts[1..] {
            count = b.binary(Binary::Add, count, part.len);
        }
        let [room, start] = self.reserved(b, element, first, count, end);
        let (start, offset) = match end {
            super::reserved::End::Back => (start, b.binary(Binary::Add, start, first.len)),
            super::reserved::End::Front => {
                let at = b.binary(Binary::Sub, start, count);
                (at, at)
            }
        };
        let mut into = element.address(b, room, offset, self.word_bits);
        for part in parts {
            let address = element.address(b, part.buffer, part.start, self.word_bits);
            self.moving.copy(
                b,
                BufferMove::new(address, part.len, into),
                Overlap::Disjoint,
            );
            into = byte_offset(b, into, part.len);
        }
        [room, start]
    }

    // Copy both ends. A one-byte slice writes the same byte twice.
    // The source is immortal and cannot alias the writable destination.
    fn append_short(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        first: BufferSlice,
        then: BufferSlice,
    ) -> [ValueId; 2] {
        let [room, start] = self.reserved(b, element, first, then.len, super::reserved::End::Back);
        let end = b.binary(Binary::Add, start, first.len);
        let one = b.constant(W, 1);
        let last = b.binary(Binary::Sub, then.len, one);
        let tail = b.binary(Binary::Add, then.start, last);
        let dest = b.binary(Binary::Add, end, last);
        for (from, to) in [(then.start, end), (tail, dest)] {
            let src = element.address(b, then.buffer, from, self.word_bits);
            let into = element.address(b, room, to, self.word_bits);
            let byte = b.load(Width::Byte, src, Offset::Bytes(0));
            b.store(Width::Byte, into, Offset::Bytes(0), byte);
        }
        [room, start]
    }

    /// A short native copy becomes loads and stores. A longer template
    /// saves enough descriptor stores to pay for a second decimal loop
    /// and up to two variable copies alongside the short pieces.
    fn short_pieces(&self, b: &Builder, parts: &[BufferSlice]) -> bool {
        if matches!(self.moving, Mover::Routine(_)) {
            return false;
        }
        let mut loops = 0;
        let mut copies = 0;
        for part in parts {
            // A length can reach here narrowed to the one value it has.
            let len = b.constant_through(part.len);
            if b.class(part.buffer).is_number() {
                loops += usize::from(len != Some(1));
            } else if !len.is_some_and(|n| super::block::is_short(n, self.word_bits)) {
                copies += 1;
            }
        }
        (loops <= 1 && copies == 0)
            || (loops <= 2 && copies <= 2 && parts.len() >= loops + copies + 4)
    }

    fn fixed_pieces(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        parts: &[BufferSlice],
        total: ValueId,
    ) -> ValueId {
        let fresh = self.runtime.byte_destination(b, total);
        self.fill_pieces(b, element, parts, fresh, None);
        fresh
    }

    pub(super) fn wrap(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        parts: &[BufferSlice],
        index: usize,
    ) -> Option<ValueId> {
        if !self.short_pieces(b, parts) {
            return None;
        }
        let buffer = parts[index].buffer;
        self.fill_pieces(b, element, parts, buffer, Some(index));
        Some(buffer)
    }

    fn fill_pieces(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        parts: &[BufferSlice],
        fresh: ValueId,
        skip: Option<usize>,
    ) {
        let header = number(b, Header::Scalar.words() * u64::from(self.word_bits / 8));
        let mut cursor = byte_offset(b, fresh, header);
        for (index, part) in parts.iter().enumerate() {
            if Some(index) == skip {
                cursor = byte_offset(b, cursor, part.len);
                continue;
            }
            if b.class(part.buffer).is_number() {
                if b.constant_value(part.len) == Some(1) {
                    let zero = number(b, u64::from(b'0'));
                    let digit = b.binary(Binary::Add, zero, part.buffer);
                    b.store(Width::Byte, cursor, Offset::Bytes(0), digit);
                } else {
                    // Each quotient is at most the input, but may be zero.
                    let class = b.class(part.buffer).down_to_zero();
                    let class = if class.fits(W, b.word()) { class } else { W };
                    let value = b.convert(class, part.buffer);
                    runtime::write_decimal(b, cursor, part.len, value);
                }
            } else {
                let address = element.address(b, part.buffer, part.start, self.word_bits);
                self.moving.copy(
                    b,
                    BufferMove::new(address, part.len, cursor),
                    Overlap::Disjoint,
                );
            }
            cursor = byte_offset(b, cursor, part.len);
        }
    }

    pub(super) fn concat_bytes(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        parts: &[BufferSlice],
        dynamic: u32,
    ) -> ValueId {
        let writer = self
            .concat
            .as_ref()
            .expect("byte concatenation was requested");
        if dynamic == 0 && !writer.format.checked && self.short_pieces(b, parts) {
            let total = writer.total(b, parts, dynamic);
            return self.fixed_pieces(b, element, parts, total);
        }
        let word_bytes = u32::from(self.word_bits / 8);
        let words = u32::try_from(parts.len() * 2).expect("the piece table fits a frame");
        let align = Alignment::new(word_bytes).expect("words are a power of two bytes");
        let descriptors = b.frame(words * word_bytes, align);
        for (index, part) in parts.iter().enumerate() {
            let at = i32::try_from(index * 2).expect("a piece index fits an offset");
            let (from, len) = if b.class(part.buffer).is_number() {
                let tag = number(b, DECIMAL_TAG);
                (part.buffer, b.binary(Binary::Or, part.len, tag))
            } else {
                let address = element.address(b, part.buffer, part.start, self.word_bits);
                let data = if dynamic & (1 << index) == 0 {
                    address
                } else {
                    let tag = number(b, DECIMAL_TAG);
                    let borrow = b.compare(Relation::Less, part.len, tag);
                    let borrow = b.convert(Class::fixed(1), borrow);
                    let address = b.convert(W, address);
                    b.select_at(W, borrow, address, part.start)
                };
                (data, part.len)
            };
            b.store(Width::Word, descriptors, Offset::Words(at), from);
            b.store(Width::Word, descriptors, Offset::Words(at + 1), len);
        }
        let bytes = number(b, u64::from(words * word_bytes));
        if writer.format.checked {
            b.call_one(writer.function, &[descriptors, bytes])
        } else {
            let total = writer.total(b, parts, dynamic);
            b.call_one(writer.function, &[descriptors, bytes, total])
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
        let [room, front] = if element.claims().next().is_some() {
            let room = b.call_one(after, &[sequence.buffer, sequence.start, sequence.len, one]);
            [room, kept_start(b, sequence.buffer, room, sequence.start)]
        } else {
            // The inline path requires scalar elements and an unshared buffer
            // with spare space.
            let refs = b.load(Width::Word, sequence.buffer, Offset::Words(1));
            let alone = b.compare(Relation::Equal, refs, one);
            let both = b.both(alone, |b| {
                has_room_after(b, sequence, element.header(), self.word_bits)
            });
            in_place_or_after(b, Growing { after, one }, sequence, both)
        };
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = element.address(b, room, end, self.word_bits);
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
        let room = has_room_after(b, sequence, element.header(), self.word_bits);
        let [room, front] = in_place_or_after(b, Growing { after, one }, sequence, room);
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = element.address(b, room, end, self.word_bits);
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
                let capacity = element.header().capacity(b, fresh, self.word_bits);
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
                    let capacity = element.header().capacity(b, buffer, self.word_bits);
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

    /// Start a short, empty byte builder after the space its consumer
    /// may need. Keep the ordinary growth path for larger reservations.
    pub(super) fn prefixed(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        count: ValueId,
        prefix: u8,
        minimum: u8,
    ) -> Option<[ValueId; 2]> {
        if element.header() != Header::Scalar || element.packed.size != 1 {
            return None;
        }
        let total = b.constant_value(count)?.checked_add(u64::from(prefix))?;
        if total > runtime::SMALL_BYTES {
            return None;
        }
        let capacity = number(b, total.max(u64::from(minimum)));
        let buffer = self.runtime.byte_destination(b, capacity);
        Some([buffer, number(b, u64::from(prefix))])
    }

    pub(super) fn append_digits(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        first: BufferSlice,
        value: ValueId,
        digits: ValueId,
    ) -> [ValueId; 2] {
        let after = self.routines[&(Growth::Extend, key(element))];
        let room = b.call_one(after, &[first.buffer, first.start, first.len, digits]);
        let start = kept_start(b, first.buffer, room, first.start);
        let end = b.binary(Binary::Add, start, first.len);
        let into = element.address(b, room, end, self.word_bits);
        runtime::write_decimal(b, into, digits, value);
        [room, start]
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
        let into = element.address(b, room, end, self.word_bits);
        let from = element.address(b, then, then_start, self.word_bits);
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
        let into = element.address(b, room, end, self.word_bits);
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
        let from = element.address(b, source[0], source[1], self.word_bits);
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
            let capacity = element.header().capacity(b, first.buffer, self.word_bits);
            let past = b.binary(Binary::Add, end, then.len);
            let short = b.compare(Relation::Less, capacity, past);
            b.binary(Binary::Sub, one, short)
        });
        let joined = b.if_(
            after,
            &[A, W],
            |b| {
                // Slots holding claims are claimed by the extending routine.
                if element.claims().next().is_some() {
                    let joined = self.joined(b, element, first, then);
                    b.yield_(&joined);
                    return;
                }
                let into = element.address(b, first.buffer, end, self.word_bits);
                let from = element.address(b, then.buffer, then.start, self.word_bits);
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
        let into = element.address(b, room, front, self.word_bits);
        let from = element.address(b, first, first_start, self.word_bits);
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
        self.moving
            .copy(b, BufferMove::new(from, bytes, to), Overlap::Disjoint);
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
        let read = element.address(b, owned, read, self.word_bits);
        let written = b.binary(Binary::Add, front, to);
        let written = element.address(b, owned, written, self.word_bits);
        if let Some(width) = self.copied_width(element.packed) {
            let run = BufferMove::new(read, count, written);
            self.copy_forward(b, width, element.packed.size, run, Overlap::Downward);
            return [owned, front];
        }
        let stride = number(b, element.packed.size);
        let bytes = b.binary(Binary::Mul, count, stride);
        let run = BufferMove::new(read, bytes, written);
        self.moving.copy(b, run, Overlap::Downward);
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
                let capacity = element.header().capacity(b, room, self.word_bits);
                let longer = b.binary(Binary::Add, len, added);
                let front = b.binary(Binary::Sub, capacity, longer);
                b.yield_(&[front]);
            },
        )[0]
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
fn has_room_after(
    b: &mut Builder<'_>,
    BufferSlice { buffer, start, len }: BufferSlice,
    header: Header,
    word_bits: u16,
) -> ValueId {
    let capacity = header.capacity(b, buffer, word_bits);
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
    /// of `family`, in order.
    fn claimed(self, family: Family) -> impl Iterator<Item = ShapeId> {
        self.families
            .elements(family)
            .filter(move |shape| self.holds_claims(family, *shape))
    }

    fn claims(self, family: Family, shape: ShapeId) -> impl Iterator<Item = Last> {
        self.packed[shape.index()]
            .leaves
            .iter()
            .enumerate()
            .filter(|(_, leaf)| leaf.kind != super::packing::SCALAR)
            .map(move |(index, _)| {
                let index = u32::try_from(index).expect("a leaf index fits 32 bits");
                self.releases.of(self.families.child(family, shape, index))
            })
    }

    fn holds_claims(self, family: Family, shape: ShapeId) -> bool {
        self.claims(family, shape).any(|last| !last.internal)
    }

    fn held(self, family: Family, shape: ShapeId) -> Held {
        // A buffer says which element it holds among those of every type
        // it shares a family with, since a value of any of them may be it.
        let alike = || {
            self.families
                .elements_alike(family)
                .filter(|shape| self.holds_claims(family, *shape))
        };
        let several = alike().nth(1).is_some();
        let variant = alike()
            .position(|claimed| claimed == shape)
            .filter(|_| several)
            .map(|at| u64::try_from(at).expect("a variant fits a word"));
        let leaves = self.claims(family, shape).collect();
        // A buffer known to hold elements holding nothing is given up as
        // its block, whatever else its family's buffers hold.
        let family = self.holds_claims(family, shape).then_some(family);
        Held {
            buffer: self.releases.of(family).routine,
            leaves,
            variant,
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
            form: self.families.list_form(family).expect("a buffer family"),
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
        if !objects.holds_claims(family, shape) || walkers.contains_key(&key(element)) {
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
        let elements: Vec<(Option<u64>, Walkers)> = objects
            .claimed(family)
            .map(|shape| {
                let element = objects.element(held, family, shape);
                (element.held.variant, walkers[&key(element)])
            })
            .collect();
        let scalars = objects
            .families
            .elements(family)
            .any(|shape| !objects.holds_claims(family, shape));
        match objects.families.list_form(family).expect("a buffer family") {
            ListForm::Slice => define_release(program, runtime, release, (&elements, scalars)),
        }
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
    concat: Option<ByteConcat>,
) -> Library {
    let word_bits = config.word_bits;
    let runtime = Runtime {
        claims,
        block: naturals.release,
        allocate: naturals.require(Helper::Allocate),
        extend: extend_where_appended(program, naturals, needed),
        small: (config.heap.is_requested() && word_bits == 64)
            .then(|| scalar_workspace(program, naturals.require(Helper::Allocate))),
        moving: Mover::of(program, config),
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
        concat: concat.map(|format| Writer::define(program, runtime, naturals.fail, format)),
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
        .map(|(_, key)| key.stride)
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
    match (layout.element.form, growth) {
        (ListForm::Slice, Growth::Push) => {
            let id = program.declare(&format!("seq.reserve.{n}"), &[A, W, W], &[A]);
            define_reserve(program, id, layout, grow);
            id
        }
        (ListForm::Slice, Growth::Prepend) => {
            let id = program.declare(&format!("seq.room.{n}"), &[A, W, W, W], &[A]);
            define_room(program, id, layout, grow);
            id
        }
        (ListForm::Slice, Growth::Extend) => {
            let id = program.declare(&format!("seq.after.{n}"), &[A, W, W, W], &[A]);
            define_after(program, id, layout, runtime, grow);
            id
        }
        (ListForm::Slice, Growth::Replace) => {
            let id = program.declare(&format!("seq.own.{n}"), &[A, W, W, W], &[A]);
            define_own(program, id, layout, runtime, grow);
            id
        }
        (ListForm::Slice, Growth::Join) => {
            unreachable!("the join routine must be built from its callees")
        }
    }
}
