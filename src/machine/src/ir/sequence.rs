//! Runtime support for sequence buffers.
//!
//! A buffer starts with the two words of the allocator's header, its block size
//! and its count. Word 2 is its capacity. If the elements hold claims, words 3
//! and 4 give the range of slots counted as holding them. Word 5 is then the
//! variant, which says which of its family's element types the buffer holds, if
//! the family has several. The elements follow, laid out as in
//! [`super::packing`]. See [`Header`].
//!
//! A slice shares its buffer, so its start and length can change without a
//! copy. Only an unshared buffer is written in place. Growth at the front
//! copies the sequence to the end of the new buffer. A new buffer has room for
//! at least [`MINIMUM_CAPACITY`] elements, or fewer if they are wide, so that
//! repeated pushes copy a bounded amount.

mod runtime;
use super::data_layout::element_at;
pub(super) use runtime::allocate;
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

/// Keeps very short sequences from being copied again and again as they grow.
const MINIMUM_CAPACITY: u64 = 8;

/// The byte limit keeps short sequences of wide elements in the small-block
/// lists.
const MINIMUM_BYTES: u64 = 192;

fn minimum_capacity(size: u64) -> u64 {
    (MINIMUM_BYTES / size.max(1)).clamp(1, MINIMUM_CAPACITY)
}

/// The most claims an element can hold for them to be released inline when it
/// is replaced. Above this, a call releases the old element.
const INLINE_GIVING: usize = 2;

/// The limit where the new element keeps some of the old one's claims. It is
/// higher because the call would release those too, and each would have to be
/// taken again.
const INLINE_GIVING_BESIDE_KEPT: usize = 3;

/// How a sequence's elements are laid out, and the routines that release its
/// buffer and the claims they hold.
#[derive(Clone, Copy)]
pub(super) struct Element<'a> {
    pub form: ListForm,
    pub packed: &'a Packed,
    pub held: &'a Held,
}

/// The routines that release a buffer and the claims an element of it holds.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Held {
    /// Releases the buffer when its claim may be the last.
    pub buffer: FunctionId,
    /// The routine for each leaf that holds a claim, in the layout's order.
    leaves: Vec<Last>,
    /// The position of this element type among those of its family that hold
    /// claims. `None` if it holds none or is the only one.
    variant: Option<u64>,
}

impl Held {
    const fn last(&self) -> Last {
        Last {
            routine: self.buffer,
            code: None,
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
    /// Joins two sequences by growing whichever is cheaper. The second grows at
    /// its front if the first has no room after it. Used only if the target
    /// includes join routines, and `Extend` otherwise.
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
        // Add the lengths here so that constant folding can use the sum. The
        // routine would have to load them back from the descriptor table. The
        // sum fits a word.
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
    /// Both slices are borrowed bytes, with no header to read and no claim to
    /// transfer.
    BothViews,
    FirstView,
    LastView,
    /// The second slice is one or two bytes of immutable static data. Its
    /// length is only known at run time.
    ShortStatic,
    Separate,
    Shared,
}

#[derive(Clone, Copy)]
enum Joining {
    After,
    Either,
    /// The second sequence is part of the first's buffer. It is copied to the
    /// space after the first.
    Run,
}

/// The end of a grown buffer that the sequence is copied to. `AtEnd` leaves
/// room for elements added in front, and `AtStart` for those added after.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Placed {
    AtEnd,
    AtStart,
}

impl Placed {
    /// Only a sequence that grows at its front needs room there. Any other copy
    /// starts at zero, a constant that later reads can fold.
    const fn of(growth: Growth) -> Self {
        if matches!(growth, Growth::Extend | Growth::Replace) {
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
        self.packed.managed().zip(self.held.leaves.iter().copied())
    }

    /// Returns [`Self::claims`], each with its index among the element's
    /// leaves.
    pub(super) fn claims_at(self) -> impl Iterator<Item = (usize, ((u64, u64), Last))> + 'a {
        let leaves = self.packed.leaves.iter().enumerate();
        leaves
            .filter(|(_, leaf)| leaf.kind != super::packing::SCALAR)
            .map(|(at, _)| at)
            .zip(self.claims())
    }

    /// Returns everything that the code taking an element's claims depends on:
    /// its size, the leaves that hold claims, and the code in each cell's
    /// address. Elements that agree on these share a routine.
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
    /// Reserves a managed buffer with no slots counted as holding claims.
    pub(super) fn empty_room(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        count: ValueId,
    ) -> ValueId {
        let zero = number(b, 0);
        self.fresh_room(b, element, count, zero)
    }

    /// Reserves a managed buffer of `count` elements, with every slot counted
    /// as holding claims. Before anything reads the buffer, the caller must
    /// write each slot with a value that holds none.
    pub(super) fn counted_room(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        count: ValueId,
    ) -> ValueId {
        self.fresh_room(b, element, count, count)
    }

    /// Reserves a managed buffer for `count` elements and counts the first
    /// `counted` slots as holding claims.
    fn fresh_room(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        count: ValueId,
        counted: ValueId,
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
        b.store(Width::Word, fresh, Offset::Words(HIGH), counted);
        fresh
    }

    /// Returns the routines that release a buffer of `family` holding elements
    /// of `shape`.
    ///
    /// # Panics
    /// If the program writes no element of the shape to the family.
    pub(super) fn held(&self, family: Family, shape: ShapeId) -> &Held {
        &self.held[&(family, shape)]
    }

    /// Makes room for one element before the sequence, consuming the claim to
    /// its buffer. Returns an unshared buffer and the index to write the
    /// element at, which is where the longer sequence starts.
    ///
    /// If the elements hold no claims, the common case is inlined: an unshared
    /// buffer with room in front is used as it is. A scalar that a longer
    /// sequence left there needs no release. Every other case calls the
    /// routine.
    ///
    /// # Panics
    /// If the layout was not declared when the library was appended.
    pub(super) fn room(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        is_unique: bool,
    ) -> [ValueId; 2] {
        let reserve = self.routines[&(Growth::Push, key(element))];
        let one = number(b, 1);
        if element.claims().next().is_some() {
            let room = b.call_one(reserve, &[buffer, start, len]);
            let front = self.started(b, element, BufferSlice::new(buffer, start, len), room, one);
            return [room, front];
        }
        let has_room = |b: &mut Builder<'_>| {
            let zero = number(b, 0);
            b.compare(Relation::Less, zero, start)
        };
        let is_in_place = if is_unique {
            has_room(b)
        } else {
            let refs = b.load(Width::Word, buffer, Offset::Words(1));
            let alone = b.compare(Relation::Equal, refs, one);
            b.both(alone, has_room)
        };
        let result = b.if_(
            is_in_place,
            &[A, W],
            |b| {
                let front = b.binary(Binary::Sub, start, one);
                b.yield_(&[buffer, front]);
            },
            |b| {
                // The inline test already ruled out reusing the prefix.
                let longer = b.binary(Binary::Add, len, one);
                let room = b.call_one(reserve, &[buffer, start, len, longer]);
                let capacity = element.header().capacity(b, room, self.word_bits);
                let front = b.binary(Binary::Sub, capacity, longer);
                b.yield_(&[room, front]);
            },
        );
        [result[0], result[1]]
    }

    /// Prepares element `index`, which must be below the sequence's length, to
    /// be overwritten. Consumes the claim to the buffer and releases what the
    /// element held.
    ///
    /// Returns an unshared buffer, where the sequence starts in it, and the
    /// address of the element. For elements with few claims the unshared
    /// case can release them inline.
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
        let slice = BufferSlice::new(buffer, start, len);
        let claims = element.held.leaves.len();
        if self.giving == SmallPaths::Call || claims > INLINE_GIVING {
            let own = self.routines[&(Growth::Replace, key(element))];
            let owned = b.call_one(own, &[buffer, start, len, index]);
            return self.replaced_at(b, element, slice, owned, index);
        }
        if claims > 0 {
            return self.replace_keeping(b, element, slice, index, &[], |_, _| {});
        }
        // A short copy may need room for an append. On wider records the
        // pending stores compete with the copy's arguments for registers.
        let short = b
            .constant_value(len)
            .is_some_and(|n| n <= minimum_capacity(element.packed.size));
        if !short && element.packed.units.len() <= 2 {
            let [owned, first] = self.own(b, element, slice);
            return self.replace_unique(b, element, BufferSlice::new(owned, first, len), index);
        }
        let owned = self.replace_scalar(b, element, slice, index);
        self.replaced_at(b, element, slice, owned, index)
    }

    /// Returns `owned`, where the sequence starts in it, and the address of
    /// element `index`. The start only changes if `owned` is a copy, which
    /// starts at zero.
    fn replaced_at(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
        owned: ValueId,
        index: ValueId,
    ) -> [ValueId; 3] {
        let zero = number(b, 0);
        let was = b.convert(W, sequence.buffer);
        let is = b.convert(W, owned);
        let same = b.compare(Relation::Equal, was, is);
        let front = b.if_(
            same,
            &[W],
            |b| b.yield_(&[sequence.start]),
            |b| b.yield_(&[zero]),
        )[0];
        let at = b.binary(Binary::Add, front, index);
        let written = element.address(b, owned, at, self.word_bits);
        [owned, front, written]
    }

    /// Returns whether [`Library::replace_keeping`] can replace an element
    /// whose leaves `kept` keep the old element's claims. The other leaves must
    /// be few enough to release inline.
    pub(super) fn keeps_claims(&self, element: Element<'_>, kept: &[usize]) -> bool {
        let others = element.claims_at().filter(|(leaf, _)| !kept.contains(leaf));
        self.giving == SmallPaths::Inline
            && !kept.is_empty()
            && kept
                .iter()
                .all(|leaf| element.claims_at().any(|(at, _)| at == *leaf))
            && others.count() <= INLINE_GIVING_BESIDE_KEPT
    }

    pub(super) fn release_except(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        place: ValueId,
        kept: &[usize],
    ) {
        for (_, ((offset, kind), last)) in
            element.claims_at().filter(|(leaf, _)| !kept.contains(leaf))
        {
            let bytes = number(b, offset);
            let leaf = byte_offset(b, place, bytes);
            let known = b.load(Width::Word, leaf, Offset::Words(0));
            self.claims.release_replaced(b, kind, known, last);
        }
    }

    /// Does what [`Library::replace`] does, for a new element whose leaves
    /// `kept` hold the same values as the old element's. The caller has taken
    /// no claim for those leaves.
    ///
    /// In an unshared buffer, the new element takes over the old one's claims
    /// to them, and only the other leaves are released. A shared buffer is
    /// copied by the routine, which releases the copy's claim to every leaf of
    /// the element. `reclaim` then takes each kept one again.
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
        // The shared path always copies to the front of a fresh buffer.
        // Return the start here to avoid comparing the buffers afterwards.
        let owned = b.if_(
            alone,
            &[A, W],
            |b| {
                let at = b.binary(Binary::Add, start, index);
                let place = element.address(b, buffer, at, self.word_bits);
                self.release_except(b, element, place, kept);
                b.yield_(&[buffer, start]);
            },
            |b| {
                let fresh = b.call_one(own, &[buffer, start, len, index]);
                for &leaf in kept {
                    reclaim(b, leaf);
                }
                let zero = number(b, 0);
                b.yield_(&[fresh, zero]);
            },
        );
        self.replace_unique(b, element, BufferSlice::new(owned[0], owned[1], len), index)
    }

    /// Returns the buffer for a wide scalar record or a short scalar list
    /// that may grow. Only a shared buffer needs the call.
    fn replace_scalar(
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
            |b| b.yield_(&[buffer]),
            |b| {
                let fresh = b.call_one(own, &[buffer, start, len, index]);
                b.yield_(&[fresh]);
            },
        )[0]
    }

    /// Does what [`Library::replace`] does for a buffer known to be unshared at
    /// compile time, so there is no test and no copy. The caller releases what
    /// the element held.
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

    /// Makes the sequence's buffer unshared, consuming the claim to it. A
    /// shared buffer is copied, as it is before an element is replaced. Returns
    /// the buffer and where the sequence starts in it.
    ///
    /// The elements must hold no claims.
    pub(super) fn own(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
    ) -> [ValueId; 2] {
        let grow = self.grows[&(Placed::AtStart, key(element))];
        let refs = b.load(Width::Word, buffer, Offset::Words(1));
        let one = number(b, 1);
        let alone = b.compare(Relation::Equal, refs, one);
        assert!(element.claims().next().is_none());
        let owned = b.if_(
            alone,
            &[A, W],
            |b| b.yield_(&[buffer, start]),
            |b| {
                // The routine makes room for `len` elements beyond the total it
                // is passed. A total of zero gives a copy without spare room.
                let zero = number(b, 0);
                let fresh = b.call_one(grow, &[buffer, start, len, zero]);
                b.yield_(&[fresh, zero]);
            },
        );
        [owned[0], owned[1]]
    }

    /// Does what [`Self::own`] does for scalar elements that will be appended
    /// to. A copy has spare room after it, as an append would leave.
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

    /// Prepends the reverse of `from` to the sequence in `buffer`, consuming
    /// the claims to both. Returns the buffer and where the joined sequence
    /// starts in it.
    ///
    /// `from` is reversed in place if the sequence is empty and nothing else
    /// holds `from`. A loop that builds its result backwards and then reverses
    /// it therefore needs one buffer. The same happens if `from` is directly in
    /// front of the sequence in the same buffer and nothing else holds that.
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

    /// Prepends the reverse of `from` by copying its last element first, so the
    /// reversed sequence is never built on its own.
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

    /// Copies elements of one scalar each, `stride` bytes apart, starting with
    /// the first.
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

    /// Returns whether a sequence of bytes is reversed by an inline loop.
    ///
    /// A 16-bit machine can swap two bytes in little code, while the routine
    /// handles any stride and runs a word loop and a byte loop for each pair.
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

    /// Prepends the reverse of one run of `buffer` to another run of it, by
    /// copying both to a new buffer with room in front. The two runs have one
    /// claim between them, which this consumes.
    ///
    /// [`Library::copied_width`] must give the element a width.
    ///
    /// [`Library::prepend_copied`] needs a claim for each run. One is enough
    /// here, because nothing is written to the buffer that the runs are read
    /// from.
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
        let room = room_for(b, len, total, element.packed);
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

    /// Reverses the `count` elements from `from_start` of `buffer` in place.
    ///
    /// Elements of one word are swapped by a loop inlined here, because
    /// reversing a few elements costs less than the call. The same goes for
    /// elements that [`Library::copied_width`] gives a width, and for bytes if
    /// [`Library::bytes_turned_here`] is true. The routine reverses any others.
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
        // For an empty sequence the last address is below the first, so the
        // loop exits at once and needs no test of its own.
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

    /// Joins `first` and `then`, consuming the claims to both buffers. Returns
    /// the buffer and where the joined sequence starts in it.
    ///
    /// If one is empty, the result is the other. If the buffer of `first` is
    /// unshared and has room, `then` is written after it. Otherwise both are
    /// copied to the start of a buffer with room after.
    ///
    /// If the layout has a join routine, this calls it. The routine can also
    /// write `first` before `then`. It does so if nothing else holds `then`,
    /// and `then` has room in front or is strictly longer. A sequence built by
    /// joining pieces in front of it is therefore copied a bounded number of
    /// times.
    ///
    /// [`JoinBuffer::Shared`] means that both are in the same buffer value, as
    /// in `out.concat(out.drop(k).keep(n))`. This then consumes one claim for
    /// the two and joins them inline, as [`Library::joined_run`] does.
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
                self.place(b, element, then, &[first], super::reserved::End::Front)
            }
            JoinBuffer::LastView => {
                self.place(b, element, first, &[then], super::reserved::End::Back)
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

    /// Makes room at `end` of the owned slice, then copies the borrowed bytes
    /// of `parts` there in order. Whatever owns those bytes must live until
    /// they are copied.
    pub(super) fn place(
        &self,
        b: &mut Builder,
        element: Element<'_>,
        first: BufferSlice,
        parts: &[BufferSlice],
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
        for &part in parts {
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

    // Copies the first and the last byte, which are the same byte if there is
    // only one. The source is static data, so it can't overlap the destination.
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

    /// Returns whether to write the pieces inline. The alternative is to store
    /// a table of them and call a routine. A short copy of known length is only
    /// a few loads and stores.
    ///
    /// With four or more of those, the stores saved also pay for a second
    /// decimal loop and up to two copies of unknown length.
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
                    // The decimal loop divides the value until it may be zero,
                    // so its class must include zero.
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

    /// Does what [`Library::extend`] does, inline. `joining` says how to join
    /// two sequences if neither is empty.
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
                if !matches!(joining, Joining::Run) {
                    b.call(element.held.buffer, &[first]);
                }
                b.yield_(&[then, then_start]);
            },
            |b| {
                let no_then = b.compare(Relation::Equal, then_len, zero);
                let joined = b.if_(
                    no_then,
                    &[A, W],
                    |b| {
                        if !matches!(joining, Joining::Run) {
                            b.call(element.held.buffer, &[then]);
                        }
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

    /// Makes room for one element after the sequence, consuming the claim to
    /// its buffer. Returns an unshared buffer, where the sequence starts in it,
    /// and the address to write the element at.
    ///
    /// An unshared buffer with room after the sequence is used as it is.
    /// Otherwise the routine makes room, and moves the sequence if it has to.
    ///
    /// # Panics
    /// If the layout was not said to be extended.
    pub(super) fn after(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
    ) -> [ValueId; 3] {
        let after = || self.routines[&(Growth::Extend, key(element))];
        let one = number(b, 1);
        let managed = element.claims().next().is_some();
        let [room, front] = if managed && self.giving != SmallPaths::Inline {
            extended_start(b, after(), sequence, one)
        } else {
            let refs = b.load(Width::Word, sequence.buffer, Offset::Words(1));
            let alone = b.compare(Relation::Equal, refs, one);
            let room = b.both(alone, |b| {
                has_room_after(b, sequence, element.header(), self.word_bits)
            });
            if managed {
                // Only extend the range of slots that hold claims at its end.
                // After a `keep`, the next slot can still hold a claim, which
                // the routine has to release.
                let end = b.binary(Binary::Add, sequence.start, sequence.len);
                let high = Offset::Words(HIGH);
                let fits = b.both(room, |b| {
                    let held = b.load(Width::Word, sequence.buffer, high);
                    b.compare(Relation::Equal, end, held)
                });
                let result = b.if_(
                    fits,
                    &[A, W],
                    |b| {
                        let past = b.binary(Binary::Add, end, one);
                        b.store(Width::Word, sequence.buffer, high, past);
                        b.yield_(&[sequence.buffer, sequence.start]);
                    },
                    |b| {
                        let grown = extended_start(b, after(), sequence, one);
                        b.yield_(&grown);
                    },
                );
                [result[0], result[1]]
            } else {
                self.after_scalar(b, element, sequence, room)
            }
        };
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = element.address(b, room, end, self.word_bits);
        [room, front, into]
    }

    /// A scalar list that fails the inline check must grow. It has no
    /// claims to release and never slides, so skip the same tests in
    /// `seq.after`. The sequence starts at zero even if it grows in place.
    fn after_scalar(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        fits: ValueId,
    ) -> [ValueId; 2] {
        let grow = self.grows[&(Placed::AtStart, key(element))];
        let result = b.if_(
            fits,
            &[A, W],
            |b| b.yield_(&[buffer, start]),
            |b| {
                let one = number(b, 1);
                let total = b.binary(Binary::Add, len, one);
                let room = b.call_one(grow, &[buffer, start, len, total]);
                let zero = number(b, 0);
                b.yield_(&[room, zero]);
            },
        );
        [result[0], result[1]]
    }

    /// Does what [`Self::after`] does for scalar elements in a buffer known to
    /// be unshared, so its count isn't tested.
    pub(super) fn after_unique(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        sequence: BufferSlice,
    ) -> [ValueId; 3] {
        let room = has_room_after(b, sequence, element.header(), self.word_bits);
        let [room, front] = self.after_scalar(b, element, sequence, room);
        let end = b.binary(Binary::Add, front, sequence.len);
        let into = element.address(b, room, end, self.word_bits);
        [room, front, into]
    }

    /// Makes room for `count` more elements at `end` of the sequence, consuming
    /// the claim to its buffer. The elements must hold no claims. Returns an
    /// unshared buffer and where the sequence starts in it.
    pub(super) fn reserved(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        BufferSlice { buffer, start, len }: BufferSlice,
        count: ValueId,
        end: super::reserved::End,
    ) -> [ValueId; 2] {
        let back = end == super::reserved::End::Back;
        let grow = self.grows[&(end.placed(), key(element))];
        let one = number(b, 1);
        let moved = |b: &mut Builder<'_>| {
            let total = b.binary(Binary::Add, len, count);
            let fresh = b.call_one(grow, &[buffer, start, len, total]);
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

    /// Allocates a buffer for `count` elements that will be added at `end`.
    /// Returns it and where the empty sequence starts in it. The slots are
    /// counted as holding claims.
    pub(super) fn begun(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        count: ValueId,
        end: super::reserved::End,
    ) -> [ValueId; 2] {
        let layout = ElementLayout {
            element,
            walkers: self.walkers.get(&key(element)).copied(),
        };
        // Request only two slots for a singleton on the heap. A workspace
        // slot can hold more. Leave room to grow at either end.
        if end == super::reserved::End::Front
            && b.constant_value(count) == Some(1)
            && self.runtime.small.is_some()
            && element.header() == Header::Scalar
            && matches!(element.packed.size, 2 | 4 | 8)
        {
            let two = number(b, 2);
            let destination = self.runtime.destination(b, two, layout);
            let bit = b.constant(Class::fixed(1), 1);
            let middle = b.binary(Binary::ShiftDown, destination.capacity, bit);
            let end = b.binary(Binary::Add, middle, count);
            return [destination.fresh, end];
        }
        self.runtime.begin(b, count, layout, end.placed())
    }

    /// Allocates a buffer for a short byte builder that starts empty. The first
    /// `prefix` bytes are left free for whatever consumes the result.
    ///
    /// Returns `None` for larger reservations, which grow in the ordinary way.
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

    /// Joins two sequences, neither of them empty, by copying the second after
    /// the first.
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
        let [room, start] = extended_start(
            b,
            after,
            BufferSlice::new(first, first_start, first_len),
            then_len,
        );
        let end = b.binary(Binary::Add, start, first_len);
        let into = element.address(b, room, end, self.word_bits);
        let from = element.address(b, then, then_start, self.word_bits);
        self.copy(b, element, BufferMove::new(from, then_len, into));
        b.call(element.held.buffer, &[then]);
        [room, start]
    }

    /// Joins two sequences, neither of them empty, that are in the same buffer
    /// value and have one claim between them.
    ///
    /// In `out.concat(out.drop(k).keep(n))`, the second is a run of the first,
    /// and one claim is enough. If nothing else holds the buffer and it has
    /// room, the run is copied to the space after the first. Otherwise the
    /// first is copied and the run is read from the copy.
    ///
    /// A second sequence that is not such a run could be overwritten by that.
    /// This then takes a claim for it, which makes the buffer shared, so the
    /// first is copied to a new one.
    fn joined_run(
        &self,
        b: &mut Builder<'_>,
        element: Element<'_>,
        first: BufferSlice,
        then: BufferSlice,
    ) -> [ValueId; 2] {
        let before = b.compare(Relation::Less, then.start, first.start);
        let outside = b.if_(
            before,
            &[W],
            |b| b.yield_(&[before]),
            |b| {
                let first_end = b.binary(Binary::Add, first.start, first.len);
                let then_end = b.binary(Binary::Add, then.start, then.len);
                let past = b.compare(Relation::Less, first_end, then_end);
                b.yield_(&[past]);
            },
        )[0];
        let joined = b.if_(
            outside,
            &[A, W],
            |b| {
                self.claims
                    .retain(b, super::packing::BUFFER, then.buffer, None);
                let joined = self.joined(b, element, first, then);
                b.yield_(&joined);
            },
            |b| {
                let after = self.routines[&(Growth::Extend, key(element))];
                let [room, start] = extended_start(b, after, first, then.len);
                let end = b.binary(Binary::Add, start, first.len);
                let into = element.address(b, room, end, self.word_bits);
                let offset = b.binary(Binary::Sub, then.start, first.start);
                let at = b.binary(Binary::Add, start, offset);
                let from = element.address(b, room, at, self.word_bits);
                self.copy(b, element, BufferMove::new(from, then.len, into));
                b.yield_(&[room, start]);
            },
        );
        [joined[0], joined[1]]
    }

    /// Joins two sequences, neither of them empty. The first is extended in
    /// place if its buffer is unshared and has room. Otherwise
    /// [`Library::joined_elsewhere`] may grow the second at its front.
    ///
    /// A long sequence built by joining pieces in front of it then grows there,
    /// as one built by joining pieces after it grows at its end.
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
                // The extending routine also counts the new slots as holding
                // claims.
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

    /// Joins `first` and `then` if `first` can't be extended in place. Writes
    /// `first` before `then` if nothing else holds `then`, and `then` has room
    /// or is longer. Otherwise extends a copy of `first`.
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
        // If the lengths are equal, extend the first sequence. A stream of
        // equal chunks then grows one end, without leaving blocks of each size
        // behind.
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

    /// Writes `first` before `then`, whose buffer must be unshared. If there is
    /// no room in front, `then` is copied to a buffer that has it.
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

    /// Copies `count` elements to `to`, in an unshared buffer, and takes
    /// another claim to whatever each one holds.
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

    /// Returns where a sequence starts after `added` elements are put before it
    /// and its buffer has become `room`. In the same buffer, that is `added`
    /// slots earlier.
    ///
    /// A new buffer is filled from its end, so the start is its capacity less
    /// the new length.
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

/// Returns whether the buffer has a slot after the sequence.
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

// The routine can move managed elements to the front of their own buffer, so it
// returns where they start. Scalars keep their start unless they are copied.
fn extended_start(
    b: &mut Builder,
    after: FunctionId,
    slice: BufferSlice,
    count: ValueId,
) -> [ValueId; 2] {
    let result = b.call(after, &[slice.buffer, slice.start, slice.len, count]);
    let room = result[0];
    let start = result
        .get(1)
        .copied()
        .unwrap_or_else(|| kept_start(b, slice.buffer, room, slice.start));
    [room, start]
}

/// Returns where a sequence starts after room is made behind it: at `start` in
/// the same buffer, and at zero in the new one it was copied to.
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

#[derive(Clone, Copy)]
pub(super) struct Objects<'a> {
    pub families: &'a Families,
    pub releases: &'a Releases,
    pub packed: &'a [Packed],
}

impl Objects<'_> {
    /// Returns the shapes of the elements written to buffers of `family`, in
    /// order, leaving out those that hold no claims.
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
        self.claims(family, shape).next().is_some()
    }

    fn held(self, family: Family, shape: ShapeId) -> Held {
        // Buffers of every type that shares a family with this one may be the
        // same value, so the variants are numbered across all of them.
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
        // If its elements hold no claims, a buffer is released as a plain
        // block, even if other buffers of its family hold some.
        let family = self.holds_claims(family, shape).then_some(family);
        Held {
            buffer: self.releases.of(family).routine,
            leaves,
            variant,
        }
    }
}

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

/// Defines the routines that walk the claims of an element, once for each
/// layout that has any.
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

/// Defines the routines that `objects` declares for releasing buffers.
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

/// Defines the routines that release buffers, which `objects` declares, and
/// those that grow sequences. Each entry of `needed` is a kind of growth, the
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
        inline_small: config.inline_small,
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

/// Defines `nat.extend` if any sequence grows at its end and the heap grows.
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
                .or_insert_with(|| define_grow(program, n, layout, runtime, Placed::of(growth)));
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

/// The number in a growth routine's name, and the routine it calls for a larger
/// buffer.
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
        // Scalar pushes check for a free slot at the call site. Only
        // managed pushes need a routine to release the slot's old claims.
        (ListForm::Slice, Growth::Push) if layout.walkers.is_none() => grow,
        (ListForm::Slice, Growth::Push) => {
            let id = program.declare(&format!("seq.reserve.{n}"), &[A, W, W], &[A]);
            define_reserve(program, id, layout, runtime.word_bits(), grow);
            id
        }
        (ListForm::Slice, Growth::Prepend) => {
            let id = program.declare(&format!("seq.room.{n}"), &[A, W, W, W], &[A]);
            define_room(program, id, layout, grow);
            id
        }
        (ListForm::Slice, Growth::Extend) => {
            let results: &[Class] = if runtime.slides(layout) {
                &[A, W]
            } else {
                &[A]
            };
            let id = program.declare(&format!("seq.after.{n}"), &[A, W, W, W], results);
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
