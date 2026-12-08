use super::{
    Binary, Builder, CellLibrary, Chunks, Class, Exit, Helper, Inline, InputStorage, Known,
    Library, Offset, Op, Packed, Plan, Program, RegionId, SequenceLibrary, ShapeId, Shapes,
    Terminator, Unit, ValueId, Width, Word, always_small, constant_factor, helper_for, managed,
    natural, region, representation, sequence, word,
};
use crate::ir::cell::{Built, Families, Family};
use crate::ir::model::Comparison;
use crate::ir::packing::{TextLeaf, TextPart};
use crate::ir::reserved::{Counted, End};
use crate::ir::reuse::{Reuse, Site};
use crate::ir::uniqueness::{Owned, Rewrite};
use crate::ir::{BufferMove, BufferPosition, BufferSlice, Direction, Relation};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
};

use rustc_hash::FxHashMap as HashMap;

/// Where a value was read from: a cell, the shape it was read as, and the
/// leaf.
#[derive(Clone, Copy)]
pub(super) struct Field {
    cell: ValueId,
    shape: ShapeId,
    index: u32,
}

/// The claims a run of instructions takes on fields of one cell before
/// giving the cell up: their places in the region, the values claimed, and
/// the place of the release.
struct Destructure {
    claims: Vec<(usize, ValueId)>,
    release: usize,
}

#[derive(Clone, Copy)]
struct Payload {
    object: ValueId,
    offset: u64,
}

impl Payload {
    const fn new(object: ValueId, offset: u64) -> Self {
        Self { object, offset }
    }
}

struct PackedField<'a> {
    layout: &'a Packed,
    index: u32,
}

#[derive(Clone, Copy)]
enum BufferOwnership {
    Unique,
    Unknown,
}

pub(super) struct Pass<'a> {
    pub(super) checked_words: crate::ir::bounds::CheckedWords,
    pub(super) read_room: Option<InputStorage>,
    pub(super) plan: Plan,
    pub(super) chunks: Option<Chunks>,
    pub(super) constructing: Cell<bool>,
    pub(super) nullable_builder: Cell<bool>,
    /// The chunks of each root's tree, as the word that heads their list.
    pub(super) root_heads: RefCell<BTreeMap<ValueId, ValueId>>,
    /// For each arm of a branch whose results are roots, the places of
    /// those it yields: it yields their chunks after everything else.
    pub(super) merging: RefCell<HashMap<RegionId, Vec<usize>>>,
    /// Which parameters each function owns, by function and position.
    pub(super) owned: Vec<Vec<bool>>,
    /// Each value read out of a cell's field so far: the cell, its shape
    /// and the leaf, for a release that takes a cell apart.
    pub(super) fields: RefCell<BTreeMap<ValueId, Field>>,
    pub(super) source: &'a Program,
    pub(super) library: Library,
    pub(super) cells: Option<CellLibrary>,
    pub(super) shapes: Shapes,
    /// The cells each cell value can be.
    pub(super) families: Families,
    pub(super) sequences: Option<SequenceLibrary>,
    pub(super) word_bytes: u64,
    pub(super) constants: BTreeMap<ValueId, Known>,
    pub(super) divisors: BTreeMap<ValueId, Word>,
    // Validation establishes globally unique SSA definitions and lexical use.
    // Mapping is monotonic across functions and sibling regions, not path-local.
    // Cells let the builder's two sequential branch callbacks share this table
    // without cloning it or borrowing a whole Pass mutably.
    pub(super) values: Vec<Cell<Option<ValueId>>>,
    /// Which replacements write a buffer nothing else holds, and which
    /// loops make theirs one on entry.
    pub(super) unique: crate::ir::uniqueness::Unique,
    pub(super) reserved: crate::ir::reserved::Reserved,
    /// Which cells are built in the block of one given up.
    pub(super) reuse: Reuse,
    /// The block kept at each place a cell is given up, as a word, which is
    /// zero where something else still holds the cell.
    pub(super) blocks: RefCell<HashMap<Site, Block>>,
    /// The sequences of bytes read out of slots so far in the region being
    /// written, so that reading one's buffer, start and length asks once
    /// whether the slot holds the bytes.
    pub(super) texts: RefCell<HashMap<TextRead, SlotRead>>,
}

/// What a slot read gave: the sequence's buffer, start and length, the
/// element the slot lies in, and whether the slot holds the bytes.
#[derive(Clone, Copy)]
pub(super) struct SlotRead {
    leaves: [ValueId; 3],
    element: ValueId,
    inline: ValueId,
}

/// A slot read: the element's buffer and index, and where the slot lies in
/// the element.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) struct TextRead {
    buffer: ValueId,
    start: ValueId,
    slot: u64,
}

/// A cell to build: its constructor, and which of its tag's shapes in its
/// family it is.
#[derive(Clone, Copy)]
struct Constructor {
    built: Built,
    variant: u64,
}

struct NewBlock {
    at: ValueId,
    header: Written,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Written {
    Yes,
    No,
}

/// A block kept: the cell it held, and a word, its address or zero.
#[derive(Clone, Copy)]
pub(super) struct Block {
    cell: ValueId,
    at: ValueId,
}

impl Pass<'_> {
    pub(super) fn word_bits(&self) -> u16 {
        u16::try_from(self.word_bytes * 8).expect("a word's bits fit u16")
    }

    /// A comparison of two naturals, which writes `result`.
    fn natural_comparison(
        &self,
        b: &mut Builder,
        compared: Comparison,
        result: ValueId,
    ) -> ValueId {
        let Comparison {
            relation,
            left,
            right,
        } = compared;
        let (x, y) = (self.value(left), self.value(right));
        if let Some(&limit) = self.checked_words.limits.get(&result) {
            natural::below_power_of_two(b, x, limit, self.word_bits())
        } else if let Some(immediate) = self.immediate(left, right) {
            self.library
                .compare_with_immediate(b, relation, x, y, immediate)
        } else {
            self.library.compare(b, relation, x, y)
        }
    }

    /// Which of two naturals are known never to be objects: a constant
    /// below half a word, or a number of a class that is.
    fn immediate(&self, left: ValueId, right: ValueId) -> Option<natural::Immediate> {
        let is_immediate = |value: ValueId| match self.divisors.get(&value) {
            Some(&Word::Constant(n)) => n < self.library.half,
            Some(&Word::Scalar(from)) => always_small(self.source.class(from), self.word_bits()),
            None => false,
        };
        match (is_immediate(left), is_immediate(right)) {
            (true, true) => Some(natural::Immediate::Both),
            (true, false) => Some(natural::Immediate::Left),
            (false, true) => Some(natural::Immediate::Right),
            (false, false) => None,
        }
    }

    /// Rebuild every function body into `output`.
    pub(super) fn define_bodies(&self, output: &mut Program) {
        for (id, function) in self.source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            self.nullable_builder
                .set(self.plan.nullable.builders.contains(&id));
            self.constructing.set(self.plan.constructors.contains(&id));
            let entry = id == self.source.entry();
            output.define(id, |b, params| {
                if entry {
                    self.shapes.statics.relocate(b);
                }
                self.region(b, body, params);
            });
        }
    }

    pub(super) fn value(&self, old: ValueId) -> ValueId {
        self.values[old.index()]
            .get()
            .expect("validated SSA operand has been rebuilt")
    }

    fn mapped(&self, old: ValueId, new: ValueId) {
        assert!(
            self.values[old.index()].replace(Some(new)).is_none(),
            "each SSA definition is rebuilt once"
        );
    }

    /// A loop parameter carrying a region's root releases the same chunks.
    fn carry_root_heads(&self, initial: crate::ir::Range, body: RegionId) {
        let params = self.source.values(self.source.region(body).params);
        let mut heads = self.root_heads.borrow_mut();
        for (root, &param) in self.source.values(initial).iter().zip(params) {
            if self.plan.roots.contains(&param)
                && let Some(&head) = heads.get(root)
            {
                heads.insert(param, head);
            }
        }
    }

    fn release_value(&self, b: &mut Builder, old: ValueId) {
        if let Some(&head) = self.root_heads.borrow().get(&old) {
            b.call(self.chunks.expect("region root").release, &[head]);
        } else {
            let family = self.is_cell(old).then(|| self.families.of_value(old));
            self.release(b, self.source.class(old), self.value(old), family);
        }
    }

    fn retained(&self, b: &mut Builder, class: Class, value: ValueId) -> ValueId {
        match class {
            Class::Natural => self.library.retain_value(b, value),
            Class::Cell(_) | Class::Buffer(_) => self.library.retain_object(b, value),
            _ => value,
        }
    }

    /// A prepend of runs of one buffer value, which holds one claim for
    /// the two, as `p.take(n).reverse().concat(p.drop(n))` does: a front
    /// nothing else holds turned round where it lies, and otherwise a
    /// claim taken for the second run and the prepend written as ever.
    fn prepend_own(
        &self,
        b: &mut Builder,
        shape: ShapeId,
        onto: BufferSlice,
        from: BufferSlice,
    ) -> [ValueId; 2] {
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let element = self.shapes.packed(shape);
        let own = sequence::Library::own_front(b, onto, from);
        let joined = b.if_(
            own,
            &[Class::Address, Class::Word],
            |b| {
                sequences.turn(b, element, from);
                b.yield_(&[from.buffer, from.start]);
            },
            |b| {
                if sequences.copied_width(element).is_some() {
                    let joined = sequences.prepend_fresh(b, element, onto, from);
                    b.yield_(&joined);
                    return;
                }
                // Held twice now, the front is not turned where it lies.
                self.library.retain_object(b, onto.buffer);
                let joined = sequences.prepend_copied(b, element, onto, from);
                b.yield_(&joined);
            },
        );
        [joined[0], joined[1]]
    }

    fn is_cell(&self, old: ValueId) -> bool {
        self.source.class(old).is_cell()
    }

    /// Give up a claim to `value`, of `class`; a cell's of `family`.
    fn release(&self, b: &mut Builder, class: Class, value: ValueId, family: Option<Family>) {
        let last = match class {
            Class::Natural => return self.library.release_value(b, value),
            Class::Cell(_) => self
                .cells
                .as_ref()
                .expect("cell helpers were requested")
                .releases
                .of(family),
            Class::Buffer(_) => {
                self.sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .release
            }
            _ => return,
        };
        self.library.release_object(b, value, last);
    }

    /// The constructor building `cell`, of `tag` and `shape`. Nothing
    /// reads the variant of a cell built in a region, which is never given
    /// up alone.
    fn constructor(&self, cell: ValueId, tag: u32, shape: ShapeId) -> Constructor {
        let built = Built { tag, shape };
        let variant = if self.constructing.get() {
            0
        } else {
            self.families.variant(self.families.of_value(cell), built)
        };
        Constructor { built, variant }
    }

    /// Build one object from fields whose claims it takes.
    fn construct_cell(
        &self,
        b: &mut Builder,
        constructor: Constructor,
        claimed: &[ValueId],
    ) -> ValueId {
        let Built { tag, shape } = constructor.built;
        if self.nullable_builder.get() {
            return self.nullable_cell(b, shape, claimed);
        }
        // Without fields every one is the same, and none is allocated.
        if claimed.is_empty() {
            return b.address_of(self.shapes.bare[&tag]);
        }
        let packed = self.shapes.packed(shape);
        let object = if self.constructing.get() {
            let bytes = region::node_bytes(packed, self.shapes.header);
            let bytes = b.constant(Class::Word, bytes);
            let node = b.call_one(self.chunks.expect("region constructor").allocate, &[bytes]);
            self.store_header(b, node, constructor);
            node
        } else {
            self.new_cell(b, constructor)
        };
        let fields = self.fields_at();
        Self::store_leaves(b, Payload::new(object, fields), packed, claimed);
        object
    }

    /// A new block for a cell, holding its header.
    fn new_cell(&self, b: &mut Builder, constructor: Constructor) -> ValueId {
        let block = self.new_block(b, constructor);
        if block.header == Written::No {
            self.store_header(b, block.at, constructor);
        }
        block.at
    }

    /// A new block for a cell. Where cells share word 0 its allocator
    /// writes the header.
    fn new_block(&self, b: &mut Builder, constructor: Constructor) -> NewBlock {
        let header = self.shapes.header;
        let Built { tag, shape } = constructor.built;
        let fields = self.shapes.packed(shape).size;
        if let Some(shared) = header.shared(fields, tag, constructor.variant) {
            let blocks = self.library.shared_cell.expect("cells share word 0");
            return NewBlock {
                at: shared.allocate(b, blocks),
                header: Written::Yes,
            };
        }
        let bytes = b.constant(Class::Word, header.capacity(fields));
        let library = self.cells.as_ref().expect("cell helpers were requested");
        NewBlock {
            at: b.call_one(library.allocate, &[bytes]),
            header: Written::No,
        }
    }

    fn store_header(&self, b: &mut Builder, object: ValueId, constructor: Constructor) {
        let tag = constructor.built.tag;
        self.shapes
            .header
            .store(b, object, tag, constructor.variant);
    }

    /// Build a cell of `fields` in `block`, or in a new one where there is
    /// none. What the cell given up there already held is only written to a
    /// new one.
    fn construct_in(
        &self,
        b: &mut Builder,
        block: Block,
        constructor: Constructor,
        fields: &[ValueId],
    ) -> ValueId {
        let shape = constructor.built.shape;
        let claimed: Vec<_> = fields.iter().map(|&old| self.value(old)).collect();
        let read = self.fields.borrow();
        let lies = |index: usize| {
            read.get(&fields[index]).is_some_and(|field| {
                (field.cell, field.shape) == (block.cell, shape)
                    && usize::try_from(field.index) == Ok(index)
            })
        };
        let units = &self.shapes.packed(shape).units;
        let (kept, written): (Vec<_>, Vec<_>) = units.iter().partition(|unit| unit.all(lies));
        let payload = self.fields_at();
        let object = b.if_(
            block.at,
            &[Class::Address],
            |b| {
                let object = b.convert(Class::Address, block.at);
                b.yield_(&[object]);
            },
            |b| {
                let object = self.new_block(b, constructor).at;
                Self::store_units(b, Payload::new(object, payload), kept, &claimed);
                b.yield_(&[object]);
            },
        )[0];
        // After both arms, so that the one reusing a block stays empty: a
        // new block that came with its header is written it once more.
        self.store_header(b, object, constructor);
        Self::store_units(b, Payload::new(object, payload), written, &claimed);
        object
    }

    fn nullable_cell(&self, b: &mut Builder, shape: ShapeId, fields: &[ValueId]) -> ValueId {
        if fields.is_empty() {
            return b.constant(Class::Address, 0);
        }
        let packed = self.shapes.packed(shape);
        // Even fields requiring zero bits must yield a non-null pointer.
        let size = packed.size.max(1).next_multiple_of(self.word_bytes);
        let bytes = b.constant(Class::Word, size);
        let chunks = self.chunks.expect("region constructor");
        let object = b.call_one(chunks.allocate, &[bytes]);
        Self::store_leaves(
            b,
            Payload::new(object, chunks.payload_offset),
            packed,
            fields,
        );
        object
    }

    /// Where an object's fields begin, in bytes from its start.
    fn fields_at(&self) -> u64 {
        self.shapes.header.fields()
    }

    /// Store each leaf of `packed` from `values`, the first `at` bytes past
    /// `object`.
    fn store_leaves(b: &mut Builder, payload: Payload, packed: &Packed, values: &[ValueId]) {
        Self::store_units(b, payload, &packed.units, values);
    }

    fn store_units<'u>(
        b: &mut Builder,
        Payload { object, offset: at }: Payload,
        units: impl IntoIterator<Item = &'u Unit>,
        values: &[ValueId],
    ) {
        for unit in units {
            let offset = i32::try_from(at + unit.offset).expect("checked object layout");
            let value = unit.value(b, values);
            b.store(unit.width, object, Offset::Bytes(offset), value);
        }
    }

    /// Load leaf `index` of `packed`, the first `at` bytes past `object`,
    /// as `old_result` is read. A caller-rooted cell field may be borrowed.
    fn load_leaf(
        &self,
        b: &mut Builder,
        old_result: ValueId,
        payload: Payload,
        field: PackedField<'_>,
    ) -> ValueId {
        Self::load_leaf_as(b, self.source.class(old_result), payload, field)
    }

    /// The leaf `index` of `packed`, `at` bytes past `object`, read as
    /// `class`.
    fn load_leaf_as(
        b: &mut Builder,
        class: Class,
        Payload { object, offset: at }: Payload,
        PackedField {
            layout: packed,
            index,
        }: PackedField<'_>,
    ) -> ValueId {
        let leaf = packed.leaves[usize::try_from(index).expect("checked leaf index")];
        let represented = representation(class);
        let Some(width) = leaf.width else {
            // What takes no room can only be zero.
            return b.constant(represented, 0);
        };
        let offset = i32::try_from(at + leaf.offset).expect("checked object layout");
        // A leaf a load reads whole holds what was written there, which was
        // of its class: read as that, nothing is taken off it.
        if leaf.shift == 0 && leaf.mask.is_none() && matches!(represented, Class::Bounded(_)) {
            return b.load_as(width, object, Offset::Bytes(offset), represented);
        }
        let value = b.load(width, object, Offset::Bytes(offset));
        let value = leaf.unpacked(b, value);
        let value = if represented == Class::Word {
            value
        } else {
            b.convert(represented, value)
        };
        // The claim a managed field's value holds is its own instruction.
        let _ = class;
        value
    }

    /// Push one element, whose leaves' claims it takes, onto a sequence
    /// whose buffer's claim it takes: make room in front of the sequence,
    /// then write there. The buffer and where the longer sequence starts.
    pub(super) fn push(
        &self,
        b: &mut Builder,
        sequence: BufferSlice,
        shape: ShapeId,
        claimed: &[ValueId],
    ) -> [ValueId; 2] {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let claimed = &self.slotted(b, packed, claimed);
        let [room, front] = sequences.room(b, packed, sequence);
        let element = sequences.element(b, room, packed, front);
        Self::store_leaves(b, Payload::new(element, 0), packed, claimed);
        [room, front]
    }

    /// The sequence followed by the element whose leaves are `claimed`:
    /// written after it in a buffer nothing else holds with room.
    fn append(
        &self,
        b: &mut Builder,
        sequence: BufferSlice,
        ownership: BufferOwnership,
        shape: ShapeId,
        claimed: &[ValueId],
    ) -> [ValueId; 2] {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let claimed = &self.slotted(b, packed, claimed);
        let [room, start, element] = if matches!(ownership, BufferOwnership::Unique) {
            sequences.after_unique(b, packed, sequence)
        } else {
            sequences.after(b, packed, sequence)
        };
        Self::store_leaves(b, Payload::new(element, 0), packed, claimed);
        [room, start]
    }

    /// The sequence with element `index` replaced by the one whose leaves
    /// are `claimed`: written where it lies in a buffer nothing else holds.
    /// Replace element `index` of a sequence, where `unique` says nothing
    /// else holds its buffer, so nothing need ask.
    fn replace(
        &self,
        b: &mut Builder,
        operands: crate::ir::Range,
        shape: ShapeId,
        result: ValueId,
    ) -> [ValueId; 2] {
        let operands = self.source.values(operands);
        let buffer = self.value(operands[0]);
        let [start, len, index] = [1, 2, 3].map(|at| word(b, self.value(operands[at])));
        let sequence = BufferSlice::new(buffer, start, len);
        let claimed: Vec<_> = operands[4..].iter().map(|&old| self.value(old)).collect();
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let claimed = self.slotted(b, packed, &claimed);
        let Some(unchanged) = self.unique.replaced.get(&result) else {
            let [owned, front, element] = sequences.replace(b, packed, sequence, index);
            Self::store_leaves(b, Payload::new(element, 0), packed, &claimed);
            return [owned, front];
        };
        let [owned, front, element] = sequences.replace_unique(b, packed, sequence, index);
        let units = packed
            .units
            .iter()
            .filter(|unit| !self.is_unchanged_unit(unit, shape, unchanged));
        Self::store_units(b, Payload::new(element, 0), units, &claimed);
        [owned, front]
    }

    fn is_unchanged_unit(&self, unit: &Unit, shape: ShapeId, unchanged: &[usize]) -> bool {
        let classes = self.source.shaped(shape);
        let packed = self.shapes.packed(shape);
        let bits = unit.width.bytes(self.word_bits()) * 8;
        // A packed or padded store could clear bits the field reads did not
        // see. A slot is stored whole: what it holds of the same start or
        // length may be other words.
        unit.all(|leaf| {
            unchanged.binary_search(&leaf).is_ok()
                && packed.text_leaf(leaf, self.word_bits()).is_none()
                && (classes[leaf] == Class::fixed(bits)
                    || classes[leaf] == Class::Word && bits == self.word_bits())
        })
    }

    /// A loop's initial state, with each buffer it rewrites every time round
    /// made one nothing else holds, where it may not be: its start beside
    /// it moves with it where it is copied. A buffer the loop reserves room
    /// in on entry is made one then.
    fn owned_on_entry(
        &self,
        b: &mut Builder,
        body: RegionId,
        mut initial: Vec<ValueId>,
    ) -> Vec<ValueId> {
        let Some(owning) = self.unique.owned.get(&body) else {
            return initial;
        };
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let reserved = self
            .reserved
            .loops
            .get(&body)
            .map(|counted| counted.sequence);
        for &Owned { at, shape, by } in owning {
            if reserved == Some(at) {
                continue;
            }
            let packed = self.shapes.packed(shape);
            let (start, len) = (word(b, initial[at + 1]), word(b, initial[at + 2]));
            let sequence = BufferSlice::new(initial[at], start, len);
            let [owned, front] = match by {
                Rewrite::Replacing => sequences.own(b, packed, sequence),
                Rewrite::Appending => sequences.own_to_append(b, packed, sequence),
            };
            initial[at] = owned;
            initial[at + 1] = if b.class(initial[at + 1]) == Class::Word {
                front
            } else {
                b.convert(b.class(initial[at + 1]), front)
            };
        }
        initial
    }

    /// A counted loop's first state, its list made a buffer nothing else
    /// holds with room for every element the loop is to write.
    fn reserved_on_entry(
        &self,
        b: &mut Builder,
        body: RegionId,
        mut initial: Vec<ValueId>,
    ) -> Vec<ValueId> {
        let Some(&Counted {
            sequence: at,
            count,
            end,
            shape,
        }) = self.reserved.loops.get(&body)
        else {
            return initial;
        };
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let (start, len) = (word(b, initial[at + 1]), word(b, initial[at + 2]));
        let count = word(b, initial[count]);
        let sequence = BufferSlice::new(initial[at], start, len);
        let [room, front] = sequences.reserved(b, self.shapes.packed(shape), sequence, count, end);
        initial[at] = room;
        initial[at + 1] = if b.class(initial[at + 1]) == Class::Word {
            front
        } else {
            b.convert(b.class(initial[at + 1]), front)
        };
        initial
    }

    /// One element written at `end` of a sequence a counted loop made room
    /// for before it began.
    fn write_reserved(
        &self,
        b: &mut Builder,
        BufferSlice { buffer, start, len }: BufferSlice,
        end: End,
        shape: ShapeId,
        claimed: &[ValueId],
    ) -> Vec<ValueId> {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let (front, at) = match end {
            End::Front => {
                let one = b.constant(Class::Word, 1);
                let front = b.binary(Binary::Sub, start, one);
                (front, front)
            }
            End::Back => (start, b.binary(Binary::Add, start, len)),
        };
        let claimed = &self.slotted(b, packed, claimed);
        let element = sequences.element(b, buffer, packed, at);
        Self::store_leaves(b, Payload::new(element, 0), packed, claimed);
        vec![buffer, front]
    }

    /// The leaves of an element of `packed`, with each sequence of bytes
    /// as the three words its slot holds: the bytes themselves where they
    /// fit. Read before the element's buffer is asked for, so that a
    /// sequence read out of that buffer no longer holds it.
    fn slotted(&self, b: &mut Builder, packed: &Packed, claimed: &[ValueId]) -> Vec<ValueId> {
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let mut leaves = claimed.to_vec();
        for first in packed.text_slots() {
            let held = [leaves[first], leaves[first + 1], leaves[first + 2]];
            let read = self
                .texts
                .borrow()
                .iter()
                .find(|(_, slot)| slot.leaves == held)
                .map(|(read, slot)| (*read, *slot));
            let slot = if let Some((read, slot)) = read {
                self.slot_moved(b, read, slot)
            } else {
                let (start, len) = (word(b, held[1]), word(b, held[2]));
                sequences.text_slot(b, BufferSlice::new(held[0], start, len))
            };
            leaves[first..first + 3].copy_from_slice(&slot);
        }
        leaves
    }

    /// The three words of the slot `read` was read from, to store in
    /// another: the same words. Where they hold the bytes, the sequence
    /// read out was a view of the slot's buffer, whose claim is given up.
    fn slot_moved(&self, b: &mut Builder, read: TextRead, slot: SlotRead) -> [ValueId; 3] {
        let word_bytes = u64::from(self.word_bits() / 8);
        let at = |words: u64| {
            Offset::Bytes(i32::try_from(read.slot + words * word_bytes).expect("checked layout"))
        };
        let words = b.if_(
            slot.inline,
            &[Class::Address, Class::Word, Class::Word],
            |b| {
                let first = b.load(Width::Word, slot.element, at(0));
                let first = b.convert(Class::Address, first);
                let second = b.load(Width::Word, slot.element, at(1));
                let last = b.load(Width::Word, slot.element, at(2));
                let sequences = self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested");
                self.library
                    .release_object(b, slot.leaves[0], sequences.release);
                b.yield_(&[first, second, last]);
            },
            |b| b.yield_(&slot.leaves),
        );
        [words[0], words[1], words[2]]
    }

    /// One leaf of the sequence of bytes the slot `text` of element `start`
    /// of `buffer` holds. Bytes the slot holds itself are read where they
    /// lie: the sequence is a view of `buffer`, starting as far past a
    /// buffer of bytes' first element as the slot lies.
    fn text_field(
        &self,
        b: &mut Builder,
        BufferPosition { buffer, start }: BufferPosition,
        packed: &Packed,
        text: TextLeaf,
    ) -> ValueId {
        let read = TextRead {
            buffer,
            start,
            slot: text.slot,
        };
        let known = self.texts.borrow().get(&read).copied();
        let SlotRead { leaves, .. } = known.unwrap_or_else(|| {
            let slot = self.text_leaves(b, read, packed);
            self.texts.borrow_mut().insert(read, slot);
            slot
        });
        match text.part {
            TextPart::Buffer => leaves[0],
            TextPart::Start => leaves[1],
            TextPart::Length => leaves[2],
        }
    }

    fn text_leaves(
        &self,
        b: &mut Builder,
        TextRead {
            buffer,
            start,
            slot,
        }: TextRead,
        packed: &Packed,
    ) -> SlotRead {
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let word_bits = self.word_bits();
        let word_bytes = u64::from(word_bits / 8);
        let start = word(b, start);
        let element = sequences.element(b, buffer, packed, start);
        let at = |words: u64| {
            Offset::Bytes(i32::try_from(slot + words * word_bytes).expect("checked layout"))
        };
        // Read whole, the last word is the length of a sequence apart.
        let last = b.load(Width::Word, element, at(2));
        let inline = b.shift(Class::Word, Direction::Down, last, word_bits - 1);
        let leaves = b.if_(
            inline,
            &[Class::Address, Class::Word, Class::Word],
            |b| {
                // As far past a buffer of bytes' first element as the slot.
                let headers =
                    sequence::Header::of(packed).words() - sequence::Header::Scalar.words();
                let stride = b.constant(Class::Word, packed.size);
                let before = b.binary(Binary::Mul, start, stride);
                let within = b.constant(Class::Word, headers * word_bytes + slot);
                let from = b.binary(Binary::Add, before, within);
                let len = sequence::inline_length(b, last, word_bits);
                b.yield_(&[buffer, from, len]);
            },
            |b| {
                let held = b.load(Width::Word, element, at(0));
                let held = b.convert(Class::Address, held);
                let from = b.load(Width::Word, element, at(1));
                b.yield_(&[held, from, last]);
            },
        );
        SlotRead {
            leaves: [leaves[0], leaves[1], leaves[2]],
            element,
            inline,
        }
    }

    /// Read one leaf of element `start` of a buffer, holding a claim to it.
    fn buffer_field(
        &self,
        b: &mut Builder,
        old_result: ValueId,
        BufferPosition { buffer, start }: BufferPosition,
        shape: ShapeId,
        index: u32,
    ) -> ValueId {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let leaf = usize::try_from(index).expect("checked leaf index");
        if let Some(text) = packed.text_leaf(leaf, self.word_bits()) {
            return self.text_field(b, BufferPosition::new(buffer, start), packed, text);
        }
        let start = word(b, start);
        let element = sequences.element(b, buffer, packed, start);
        self.load_leaf(
            b,
            old_result,
            Payload::new(element, 0),
            PackedField {
                layout: packed,
                index,
            },
        )
    }

    fn cell_field(
        &self,
        b: &mut Builder,
        old_result: ValueId,
        cell: ValueId,
        shape: ShapeId,
        index: u32,
    ) -> ValueId {
        let packed = self.shapes.packed(shape);
        let fields = if self.plan.nullable.cells.contains_key(&cell) {
            self.chunks.expect("region reader").payload_offset
        } else {
            self.fields_at()
        };
        self.load_leaf(
            b,
            old_result,
            Payload::new(self.value(cell), fields),
            PackedField {
                layout: packed,
                index,
            },
        )
    }

    /// Walk one region, writing each instruction for the target, a claim
    /// taken or given up among them.
    pub(super) fn region(&self, b: &mut Builder, region: RegionId, params: &[ValueId]) {
        let old = self.source.region(region);
        for (&old, &new) in self.source.values(old.params).iter().zip(params) {
            self.mapped(old, new);
        }
        self.free_unused(b, region);
        // What an enclosing region read is still what its slots hold.
        let outside = self.texts.borrow().clone();
        self.region_ops(b, region);
        self.texts.replace(outside);
    }

    fn region_ops(&self, b: &mut Builder, region: RegionId) {
        let old = self.source.region(region);
        let ops: Vec<_> = self.source.walk(region).collect();
        let mut deferred = BTreeSet::new();
        let mut fused = BTreeMap::new();
        for (at, &(op, results)) in ops.iter().enumerate() {
            if deferred.remove(&at) {
                continue;
            }
            if let Some(taken) = self.find_destructure(&ops, at) {
                deferred.extend(taken.claims.iter().skip(1).map(|&(place, _)| place));
                let claimed: Vec<_> = taken.claims.iter().map(|&(_, value)| value).collect();
                fused.insert(taken.release, claimed);
                continue;
            }
            if let (Some(claimed), Op::Release { value }) = (fused.remove(&at), *op) {
                self.release_destructured_cell(b, (region, at), value, &claimed);
                continue;
            }
            if let (Some(&shape), Op::Release { value }) = (self.reuse.kept.get(&(region, at)), *op)
            {
                self.keep_block(b, (region, at), value, shape, &[]);
                continue;
            }
            let fresh = self.op(b, *op, results);
            for (&old, new) in results.iter().zip(fresh) {
                self.mapped(old, new);
            }
        }
        if let Some(terminator) = old.terminator {
            self.exit(b, region, terminator);
        }
    }

    /// Whether the claim at `at` begins a run taking a cell apart: claims
    /// of fields read out of one cell, among reads of its fields and tag
    /// and constants, then the cell given up. Only such reads lie between,
    /// so nothing in the run sees a count the claims would change.
    fn find_destructure(&self, ops: &[(&Op, &[ValueId])], at: usize) -> Option<Destructure> {
        let Op::Claim { .. } = *ops[at].0 else {
            return None;
        };
        if self.library.counting.is_none() || self.cells.is_none() {
            return None;
        }
        let mut read = BTreeMap::new();
        let mut parent = None;
        let mut claims = Vec::new();
        for (place, &(op, results)) in ops.iter().enumerate().skip(at) {
            match *op {
                Op::Claim { value } => {
                    let cell = read
                        .get(&value)
                        .copied()
                        .or_else(|| self.fields.borrow().get(&value).map(|field| field.cell))?;
                    if *parent.get_or_insert(cell) != cell {
                        return None;
                    }
                    claims.push((place, value));
                }
                Op::CellField { cell, .. } => {
                    read.insert(results[0], cell);
                }
                Op::CellTag { .. } | Op::Constant { .. } => {}
                Op::Release { value } if Some(value) == parent => {
                    let plain = !self.plan.nullable.cells.contains_key(&value)
                        && !self.root_heads.borrow().contains_key(&value)
                        && !self.constructing.get()
                        && !self.nullable_builder.get();
                    return plain.then_some(Destructure {
                        claims,
                        release: place,
                    });
                }
                _ => return None,
            }
        }
        None
    }

    /// Give up a cell whose fields `claimed` were just read out of it and
    /// claimed. Where nothing else holds the cell, its claims to those
    /// fields pass to the values read, so neither is counted: the other
    /// fields it holds are given up and its block freed. Otherwise the
    /// fields are claimed and the cell's count taken down, as they were.
    fn release_destructured_cell(
        &self,
        b: &mut Builder,
        site: Site,
        cell: ValueId,
        claimed: &[ValueId],
    ) {
        let shape = self.fields.borrow()[&claimed[0]].shape;
        if self.reuse.kept.contains_key(&site) {
            self.keep_block(b, site, cell, shape, claimed);
            return;
        }
        let object = self.value(cell);
        let unique = Self::held_once(b, object);
        b.if_(
            unique,
            &[],
            |b| {
                self.empty_destructured_cell(b, cell, shape, claimed);
                b.call(self.library.release, &[object]);
                b.yield_(&[]);
            },
            |b| {
                self.share_destructured_cell(b, cell, claimed);
                b.yield_(&[]);
            },
        );
    }

    /// Give up a cell of `shape`, keeping its block for one built later
    /// where nothing else holds it.
    fn keep_block(
        &self,
        b: &mut Builder,
        site: Site,
        cell: ValueId,
        shape: ShapeId,
        claimed: &[ValueId],
    ) {
        let object = self.value(cell);
        let unique = Self::held_once(b, object);
        let at = b.if_(
            unique,
            &[Class::Word],
            |b| {
                self.empty_destructured_cell(b, cell, shape, claimed);
                let block = b.convert(Class::Word, object);
                b.yield_(&[block]);
            },
            |b| {
                self.share_destructured_cell(b, cell, claimed);
                let none = b.constant(Class::Word, 0);
                b.yield_(&[none]);
            },
        )[0];
        let block = Block { cell, at };
        self.blocks.borrow_mut().insert(site, block);
    }

    /// Free the blocks kept for a cell this region turned out not to build.
    fn free_unused(&self, b: &mut Builder, region: RegionId) {
        for site in self.reuse.unused.get(&region).into_iter().flatten() {
            let at = self.blocks.borrow()[site].at;
            b.when(at, |b| {
                let object = b.convert(Class::Address, at);
                b.call(self.library.release, &[object]);
            });
        }
    }

    fn held_once(b: &mut Builder, object: ValueId) -> ValueId {
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = b.constant(Class::Word, 1);
        b.compare(Relation::Equal, refs, one)
    }

    /// Claim the fields read out of a cell something else still holds, and
    /// give up one claim to it, which is never the last. Most cells taken
    /// apart are held once, so this favours size.
    fn share_destructured_cell(&self, b: &mut Builder, cell: ValueId, claimed: &[ValueId]) {
        for &value in claimed {
            match self.source.class(value) {
                Class::Natural => {
                    self.library.retain_value(b, self.value(value));
                }
                _ => {
                    b.call(self.library.retain, &[self.value(value)]);
                }
            }
        }
        b.call(self.library.release, &[self.value(cell)]);
    }

    /// Empty a cell of `shape` nothing else holds, whose claims to the
    /// fields `claimed` pass to them, giving up the other fields it holds.
    fn empty_destructured_cell(
        &self,
        b: &mut Builder,
        cell: ValueId,
        shape: ShapeId,
        claimed: &[ValueId],
    ) {
        let object = self.value(cell);
        let fields = self.fields.borrow();
        let packed = self.shapes.packed(shape);
        for (index, &class) in self.source.shaped(shape).iter().enumerate() {
            if !managed(class) {
                continue;
            }
            let index = u32::try_from(index).expect("checked leaf index");
            let mut transferred = claimed
                .iter()
                .filter(|&&value| fields[&value].index == index);
            if transferred.next().is_some() {
                // The cell's claim is the first's; any more are claims of
                // their own.
                for &again in transferred {
                    self.retained(b, class, self.value(again));
                }
            } else {
                let at = self.fields_at();
                let value = Self::load_leaf_as(
                    b,
                    class,
                    Payload::new(object, at),
                    PackedField {
                        layout: packed,
                        index,
                    },
                );
                let family = self.families.of_value(cell);
                let child = self.families.child(family, shape, index);
                self.release(b, class, value, child);
            }
        }
    }

    fn exit(&self, b: &mut Builder, region: RegionId, terminator: Terminator) {
        let leaving = self.source.values(terminator.values);
        let mut outgoing: Vec<_> = leaving.iter().map(|&old| self.value(old)).collect();
        if terminator.exit == Exit::Yield
            && let Some(places) = self.merging.borrow().get(&region)
        {
            outgoing.extend(self.yielded_heads(b, leaving, places));
        }
        match terminator.exit {
            Exit::Yield => b.yield_(&outgoing),
            Exit::Return => b.ret(&outgoing),
            Exit::Continue => b.continue_(&outgoing),
            Exit::Break => b.break_(&outgoing),
        }
    }

    /// A call of `function`, which builds or reads the tree of any root
    /// among `olds`. A constructor adds to the root's chunks, and its
    /// result takes them all. A reader owning the root is its last use.
    fn call(
        &self,
        b: &mut Builder,
        function: crate::ir::FunctionId,
        olds: &[ValueId],
        results: &[ValueId],
    ) -> Vec<ValueId> {
        let args: Vec<_> = olds.iter().map(|&old| self.value(old)).collect();
        let passed = |old: &ValueId| self.root_heads.borrow().get(old).copied();
        let Some(&root) = results.iter().find(|root| self.plan.roots.contains(root)) else {
            let fresh = b.call(function, &args);
            let owned = olds.iter().zip(&self.owned[function.index()]);
            for (old, _) in owned.filter(|&(_, &owned)| owned) {
                if let Some(head) = passed(old) {
                    b.call(self.chunks.expect("region root").release, &[head]);
                }
            }
            return fresh;
        };
        let chunks = self.chunks.expect("region root");
        if let Some(head) = olds.iter().find_map(passed) {
            chunks.attach(b, head);
        }
        let fresh = b.call(function, &args);
        let head = chunks.detach(b);
        self.root_heads.borrow_mut().insert(root, head);
        fresh
    }

    /// A branch, which yields the chunks of each root among its results.
    fn branch(
        &self,
        b: &mut Builder,
        condition: ValueId,
        arms: [RegionId; 2],
        results: &[ValueId],
    ) -> Vec<ValueId> {
        let mut classes: Vec<_> = results
            .iter()
            .map(|&old| representation(self.source.class(old)))
            .collect();
        let is_root = |&(_, root): &(usize, &ValueId)| self.plan.roots.contains(root);
        let roots: Vec<_> = results.iter().enumerate().filter(is_root).collect();
        if !roots.is_empty() {
            classes.resize(classes.len() + roots.len(), Class::Word);
            let places: Vec<_> = roots.iter().map(|&(place, _)| place).collect();
            let mut merging = self.merging.borrow_mut();
            merging.insert(arms[0], places.clone());
            merging.insert(arms[1], places);
        }
        let mut fresh = b.if_(
            condition,
            &classes,
            |b| self.region(b, arms[0], &[]),
            |b| self.region(b, arms[1], &[]),
        );
        let heads = fresh.split_off(results.len());
        let mut root_heads = self.root_heads.borrow_mut();
        root_heads.extend(roots.iter().map(|&(_, &root)| root).zip(heads));
        fresh
    }

    /// The chunks of each root `yielded` holds at `places`, which are
    /// none for an object laid out before the program runs.
    fn yielded_heads(
        &self,
        b: &mut Builder,
        yielded: &[ValueId],
        places: &[usize],
    ) -> Vec<ValueId> {
        let heads = self.root_heads.borrow();
        let head = |&place: &usize| {
            let known = heads.get(&yielded[place]).copied();
            known.unwrap_or_else(|| b.constant(Class::Word, 0))
        };
        places.iter().map(head).collect()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive operation dispatch keeps scalar cloning beside each representation rewrite"
    )]
    pub(super) fn op(&self, b: &mut Builder, op: Op, results: &[ValueId]) -> Vec<ValueId> {
        let v = |old| self.value(old);
        let classes = || {
            results
                .iter()
                .map(|&old| representation(self.source.class(old)))
                .collect::<Vec<_>>()
        };
        let one = match op {
            Op::Constant { .. } | Op::NaturalConstant(_)
                if self.source.class(results[0]) == Class::Natural =>
            {
                match self.constants[&results[0]] {
                    Known::Small(n) => self.library.small(b, n).expect("a small constant"),
                    Known::Object(data) => Library::constant_handle(b, data),
                }
            }
            Op::Constant { value } => b.constant(self.source.class(results[0]), value),
            Op::NaturalConstant(data) => b.natural_constant_at(data),
            Op::AddressOf(data) => b.address_of(data),
            Op::Cell { tag, fields, shape }
                if let Some(site) = self.reuse.built.get(&results[0]) =>
            {
                let block = self.blocks.borrow()[site];
                let constructor = self.constructor(results[0], tag, shape);
                self.construct_in(b, block, constructor, self.source.values(fields))
            }
            Op::Cell { tag, fields, shape } => {
                let claimed: Vec<_> = self
                    .source
                    .values(fields)
                    .iter()
                    .map(|&old| v(old))
                    .collect();
                let constructor = self.constructor(results[0], tag, shape);
                self.construct_cell(b, constructor, &claimed)
            }
            Op::CellTag { cell } => match self.plan.nullable.cells.get(&cell) {
                Some(tags) => tags.read(b, v(cell)),
                None => self.shapes.header.tag(b, v(cell)),
            },
            Op::CellField { cell, index, shape } => {
                self.fields
                    .borrow_mut()
                    .insert(results[0], Field { cell, shape, index });
                self.cell_field(b, results[0], cell, shape, index)
            }
            Op::BufferEmpty { shape } => self.shapes.empty(b, shape),
            Op::Known(id) => self.shapes.statics.address(b, id),
            Op::BufferRoom { count, shape } => {
                let allocate = self
                    .cells
                    .as_ref()
                    .expect("cell helpers were requested")
                    .allocate;
                let size = self.shapes.packed(shape).size;
                let storage = self
                    .read_room
                    .as_ref()
                    .filter(|room| size == 1 && room.bounds.contains_key(&count));
                let count = word(b, v(count));
                let stride = b.constant(Class::Word, size);
                let fresh = |b: &mut Builder| {
                    sequence::allocate(b, allocate, stride, count, self.word_bytes)
                };
                if let Some(storage) = storage {
                    sequence::acquire_input(b, storage.data, storage.capacity, fresh)
                } else {
                    fresh(b)
                }
            }
            Op::BufferAt {
                buffer,
                start,
                shape,
            } => {
                let start = word(b, v(start));
                self.sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .element(b, v(buffer), self.shapes.packed(shape), start)
            }
            // What it holds is released after it, as after any last use.
            Op::Keep { .. } => return Vec::new(),
            Op::Claim { value } => {
                self.retained(b, self.source.class(value), v(value));
                return Vec::new();
            }
            Op::Release { value } => {
                self.release_value(b, value);
                return Vec::new();
            }
            Op::BufferPush { operands, shape } => {
                let operands = self.source.values(operands);
                let buffer = v(operands[0]);
                let (start, len) = (word(b, v(operands[1])), word(b, v(operands[2])));
                let claimed: Vec<_> = operands[3..].iter().map(|&old| v(old)).collect();
                if self.reserved.written.contains(&results[0]) {
                    let sequence = BufferSlice::new(buffer, start, len);
                    return self.write_reserved(b, sequence, End::Front, shape, &claimed);
                }
                return self
                    .push(b, BufferSlice::new(buffer, start, len), shape, &claimed)
                    .to_vec();
            }
            Op::BufferAppend { operands, shape } => {
                let operands = self.source.values(operands);
                let buffer = v(operands[0]);
                let (start, len) = (word(b, v(operands[1])), word(b, v(operands[2])));
                let claimed: Vec<_> = operands[3..].iter().map(|&old| v(old)).collect();
                if self.reserved.written.contains(&results[0]) {
                    let sequence = BufferSlice::new(buffer, start, len);
                    return self.write_reserved(b, sequence, End::Back, shape, &claimed);
                }
                let ownership = if self.unique.appended.contains(&results[0]) {
                    BufferOwnership::Unique
                } else {
                    BufferOwnership::Unknown
                };
                let sequence = BufferSlice::new(buffer, start, len);
                return self
                    .append(b, sequence, ownership, shape, &claimed)
                    .to_vec();
            }
            Op::BufferReplace { operands, shape } => {
                return self.replace(b, operands, shape, results[0]).to_vec();
            }
            Op::BufferMove { operands, shape } => {
                let operands = self.source.values(operands);
                let buffer = v(operands[0]);
                let [start, len, from, count, to] =
                    [1, 2, 3, 4, 5].map(|at| word(b, v(operands[at])));
                return self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .move_within(
                        b,
                        self.shapes.packed(shape),
                        BufferSlice::new(buffer, start, len),
                        BufferMove::new(from, count, to),
                    )
                    .to_vec();
            }
            Op::BufferPrepend { operands, shape } => {
                let operands = self.source.values(operands);
                let [buffer, from] = [v(operands[0]), v(operands[3])];
                let [start, len, from_start, count] =
                    [1, 2, 4, 5].map(|at| word(b, v(operands[at])));
                let onto = BufferSlice::new(buffer, start, len);
                let reversed = BufferSlice::new(from, from_start, count);
                if operands[0] == operands[3] {
                    return self.prepend_own(b, shape, onto, reversed).to_vec();
                }
                return self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .prepend(b, self.shapes.packed(shape), onto, reversed)
                    .to_vec();
            }
            Op::BufferExtend { operands, shape } => {
                let operands = self.source.values(operands);
                let [first, then] = [v(operands[0]), v(operands[3])];
                let [first_start, first_len, then_start, then_len] =
                    [1, 2, 4, 5].map(|at| word(b, v(operands[at])));
                return self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .extend(
                        b,
                        self.shapes.packed(shape),
                        BufferSlice::new(first, first_start, first_len),
                        BufferSlice::new(then, then_start, then_len),
                        if operands[0] == operands[3] {
                            sequence::JoinBuffer::Shared
                        } else {
                            sequence::JoinBuffer::Separate
                        },
                    )
                    .to_vec();
            }
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            } => self.buffer_field(
                b,
                results[0],
                BufferPosition::new(v(buffer), v(start)),
                shape,
                index,
            ),
            Op::Binary { op, left, right } if self.source.class(left) == Class::Natural => match op
            {
                Binary::Add => self.library.inline(b, Inline::Add, v(left), v(right)),
                Binary::Sub | Binary::Monus => {
                    self.library.inline(b, Inline::Monus, v(left), v(right))
                }
                Binary::Mul if let Some(scaled) = constant_factor(&self.divisors, left, right) => {
                    self.library
                        .scaled(b, v(left), v(right), v(scaled.other), scaled.factor)
                }
                Binary::ShiftUp | Binary::ShiftDown => {
                    let function = self.library.require(helper_for(op, right, &self.divisors));
                    // A distance read as a natural here is this call's own,
                    // and let go after it.
                    let (by, own) = match self.source.class(right) {
                        Class::Natural => (v(right), false),
                        class if always_small(class, self.word_bits()) => {
                            let number = word(b, v(right));
                            (Library::small_word(b, number), false)
                        }
                        _ => {
                            let from = self.library.require(Helper::FromWord);
                            let number = word(b, v(right));
                            (self.library.promoted(b, from, number), true)
                        }
                    };
                    let moved = b.call_one(function, &[v(left), by]);
                    if own {
                        self.library.release_value(b, by);
                    }
                    moved
                }
                _ => {
                    let function = self.library.require(helper_for(op, right, &self.divisors));
                    let divisor = match self.divisors.get(&right) {
                        Some(&Word::Scalar(value)) if matches!(op, Binary::Div | Binary::Mod) => {
                            word(b, v(value))
                        }
                        Some(&Word::Constant(value)) if matches!(op, Binary::Div | Binary::Mod) => {
                            b.constant(Class::Word, value)
                        }
                        _ => v(right),
                    };
                    if matches!(op, Binary::Div | Binary::Mod) && self.divisors.contains_key(&right)
                    {
                        // A remainder is below a divisor that is not
                        // zero: where every divisor is no more than half
                        // a word, it is an immediate.
                        let most = match self.divisors[&right] {
                            Word::Constant(value) => value.checked_sub(1),
                            Word::Scalar(value) => self
                                .source
                                .class(value)
                                .facts()
                                .filter(|facts| facts.low > 0)
                                .and_then(|facts| facts.high)
                                .map(|high| high - 1),
                        };
                        let small = most
                            .filter(|&most| op == Binary::Mod && most < self.library.half)
                            .map(|most| {
                                Class::Bounded(barb::Bounds {
                                    low: 0,
                                    high: Some(most),
                                })
                            });
                        self.library
                            .by_word(b, op, function, v(left), divisor, small)
                    } else {
                        b.call_one(function, &[v(left), divisor])
                    }
                }
            },
            Op::Binary { op, left, right } => {
                b.binary_at(self.source.class(results[0]), op, v(left), v(right))
            }
            Op::Float { float, operands } => {
                let operands: Vec<_> = self
                    .source
                    .values(operands)
                    .iter()
                    .map(|&old| v(old))
                    .collect();
                b.float(float, &operands)
            }
            Op::Count { count, value } => b.count(count, v(value)),
            // A shift is never over a natural, so there is no helper for it
            // and nothing to choose between here.
            Op::Shift {
                direction,
                value,
                by,
            } => b.shift(self.source.class(results[0]), direction, v(value), by),
            Op::Compare {
                relation,
                left,
                right,
            } if self.source.class(left) == Class::Natural => self.natural_comparison(
                b,
                Comparison {
                    relation,
                    left,
                    right,
                },
                results[0],
            ),
            Op::Compare {
                relation,
                left,
                right,
            } => b.compare(relation, v(left), v(right)),
            Op::Convert { value } => {
                let class = self.source.class(results[0]);
                match (self.source.class(value), class) {
                    (Class::Natural, Class::Natural) | (Class::Cell(_), Class::Cell(_)) => v(value),
                    // A number narrower than half a word is an immediate.
                    (from, Class::Natural) if always_small(from, self.word_bits()) => {
                        let number = word(b, v(value));
                        Library::small_word(b, number)
                    }
                    (_, Class::Natural) => {
                        let number = word(b, v(value));
                        let from = self.library.require(Helper::FromWord);
                        self.library.promoted(b, from, number)
                    }
                    (Class::Natural, _) if self.checked_words.unbox.contains(&results[0]) => {
                        let number = natural::unwrapped(b, v(value));
                        b.convert(class, number)
                    }
                    (Class::Natural, _) => {
                        let helper = self.library.require(Helper::ToWord);
                        let word = self.library.narrowed(b, helper, v(value));
                        if class == Class::Word {
                            word
                        } else {
                            b.convert(class, word)
                        }
                    }
                    _ => b.convert(class, v(value)),
                }
            }
            Op::Load {
                width,
                address,
                offset,
            } => b.load_as(width, v(address), offset, self.source.class(results[0])),
            Op::Store {
                width,
                address,
                offset,
                value,
            } => {
                b.store(width, v(address), offset, v(value));
                return Vec::new();
            }
            Op::Call {
                function,
                args: operands,
            } => return self.call(b, function, self.source.values(operands), results),
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                return self.branch(b, v(condition), [then_region, else_region], results);
            }
            Op::Loop { initial, body } => {
                let initial_roots = initial;
                let initial: Vec<_> = self
                    .source
                    .values(initial)
                    .iter()
                    .zip(self.source.values(self.source.region(body).params))
                    .map(|(&old, &parameter)| {
                        let value = v(old);
                        // Builder derives loop parameter classes from initial
                        // values. Valid IR may initialize a wider carried slot
                        // from a narrower scalar, so preserve the declared slot.
                        let class = representation(self.source.class(parameter));
                        if b.class(value) == class {
                            value
                        } else {
                            b.convert(class, value)
                        }
                    })
                    .collect();
                self.carry_root_heads(initial_roots, body);
                let initial = self.owned_on_entry(b, body, initial);
                let initial = self.reserved_on_entry(b, body, initial);
                return b.loop_(&initial, &classes(), |b, params| {
                    self.region(b, body, params);
                });
            }
        };
        vec![one]
    }
}
