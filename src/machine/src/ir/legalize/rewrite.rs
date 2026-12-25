use super::{
    Binary, Builder, CellForm, CellLibrary, Chunks, Class, Exit, Helper, Inline, Known, Library,
    Offset, Op, Packed, Plan, Program, RegionId, SequenceLibrary, ShapeId, Shapes, Terminator,
    Unit, ValueId, Width, Word, always_small, constant_factor, helper_for, managed, natural,
    places, region, representation, sequence, word,
};
use crate::ir::cell::{Built, CodeTag, Families, Family};
use crate::ir::data_layout::{Chosen, StorageSite as Storage};
use crate::ir::model::Comparison;
use crate::ir::reserved::End;
use crate::ir::reuse::{Reuse, Site};
use crate::ir::uniqueness::{Owned, Rewrite};
use crate::ir::{BufferMove, BufferPosition, BufferSlice, FunctionId, Relation};
use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
};

use barb::places::PlaceId;
use rustc_hash::FxHashMap as HashMap;

mod map;

struct Piece<'a> {
    values: &'a [ValueId],
    results: &'a [ValueId],
    shape: ShapeId,
    borrowed: bool,
}

/// Slices appended to one list, one after another.
struct PieceRun<'a> {
    pieces: Vec<Piece<'a>>,
    /// The length before each piece but the first.
    sums: Vec<ValueId>,
    /// Which operations are the literals laid out between the appends.
    known: Vec<usize>,
    /// How many operations the run takes up.
    ops: usize,
}

struct Sum {
    left: ValueId,
    right: ValueId,
    releases: usize,
}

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

/// What earlier instructions of a region left for later ones.
#[derive(Default)]
struct Ahead {
    /// The instructions already written.
    deferred: BTreeSet<usize>,
    /// The releases of cells whose fields were claimed on taking them apart.
    fused: BTreeMap<usize, Vec<ValueId>>,
}

pub(super) struct Pass<'a> {
    // Collect the selected operations for one function only when reporting.
    pub(super) sites: Option<RefCell<Vec<Chosen>>>,
    pub(super) byte_borrows: crate::ir::data_layout::ByteBorrows,
    /// Each natural known to be immediate in a region, claimed there for
    /// nothing.
    pub(super) small_within: BTreeSet<(RegionId, ValueId)>,
    pub(super) plan: Plan,
    pub(super) chunks: Option<Chunks>,
    pub(super) cell_form: Cell<CellForm>,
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
    pub(super) uses: std::cell::OnceCell<Vec<usize>>,
    pub(super) immortal: std::cell::OnceCell<Vec<bool>>,
    /// The lists that loops add to.
    pub(super) accumulators: std::cell::OnceCell<rustc_hash::FxHashSet<ValueId>>,
    /// The claims a replacement keeps from the element it replaces, each
    /// by where the program would take it, so none is taken there.
    pub(super) kept_claims: std::cell::OnceCell<rustc_hash::FxHashSet<(RegionId, usize)>>,
    pub(super) digits: Option<crate::ir::fronts::DecimalAppends>,
    pub(super) take_sum: Option<FunctionId>,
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
    /// The constant each value read from a list's element is, where it is
    /// always one.
    pub(super) agreed_fields: Vec<Option<u64>>,
    pub(super) reserved: crate::ir::reserved::Reserved,
    /// Which cells are built in the block of one given up.
    pub(super) reuse: Reuse,
    /// What copies the cell given up at each place [`Reuse::copied`] names.
    pub(super) copies: HashMap<Site, FunctionId>,
    /// The block kept at each place a cell is given up, as a word, which is
    /// zero where something else still holds the cell.
    pub(super) blocks: RefCell<HashMap<Site, Block>>,
    /// What is known of each cell's tag where the code being written runs.
    pub(super) tags: RefCell<KnownTags>,
}

/// The tag of each cell known where the code being written runs: one built
/// here, or one whose tag a branch being written has tested; and what
/// would tell a branch so.
#[derive(Default)]
pub(super) struct KnownTags {
    of_cell: HashMap<ValueId, u32>,
    /// The cell each tag read is of.
    reads: HashMap<ValueId, ValueId>,
    constants: HashMap<ValueId, u64>,
    /// The cell and the tag each comparison asks whether the cell has.
    tests: HashMap<ValueId, (ValueId, u32)>,
    /// Each tag read, as the address holds it, where it holds one.
    codes: HashMap<ValueId, CodeTag>,
}

impl KnownTags {
    /// Note what `op`, writing `results`, tells of a tag.
    fn note(&mut self, op: Op, results: &[ValueId]) {
        let [result] = results[..] else { return };
        match op {
            Op::Cell { tag, .. } => {
                self.of_cell.insert(result, tag);
            }
            Op::CellTag { cell } => {
                self.reads.insert(result, cell);
            }
            Op::Constant { value } => {
                self.constants.insert(result, value);
            }
            Op::Compare {
                relation: Relation::Equal,
                left,
                right,
            } => {
                let (Some(&cell), Some(&tag)) = (self.reads.get(&left), self.constants.get(&right))
                else {
                    return;
                };
                if let Ok(tag) = u32::try_from(tag) {
                    self.tests.insert(result, (cell, tag));
                }
            }
            _ => {}
        }
    }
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
    /// Whether it is a copy where something else held the cell, so that it
    /// is never zero.
    is_copied: bool,
}

impl Pass<'_> {
    pub(super) fn word_bits(&self) -> u16 {
        u16::try_from(self.word_bytes * 8).expect("a word's bits fit u16")
    }

    /// A comparison of two naturals.
    fn natural_comparison(&self, b: &mut Builder, compared: Comparison) -> ValueId {
        let Comparison {
            relation,
            left,
            right,
        } = compared;
        let (x, y) = (self.value(left), self.value(right));
        if let Some(immediate) = self.immediate(left, right) {
            self.library
                .compare_with_immediate(b, relation, x, y, immediate)
        } else if self.is_laid_out(right) {
            self.library
                .compare_with_object(b, relation, x, y, natural::Side::Right)
        } else if self.is_laid_out(left) {
            self.library
                .compare_with_object(b, relation, x, y, natural::Side::Left)
        } else {
            self.library.compare(b, relation, x, y)
        }
    }

    /// Whether `value` is a constant too large for an immediate.
    fn is_laid_out(&self, value: ValueId) -> bool {
        matches!(self.constants.get(&value), Some(Known::Object(_)))
    }

    fn is_immediate(&self, value: ValueId) -> bool {
        match self.divisors.get(&value) {
            Some(&Word::Constant(n)) => n < self.library.half,
            Some(&Word::Scalar(from)) => always_small(self.source.class(from), self.word_bits()),
            None => false,
        }
    }

    fn immediate(&self, left: ValueId, right: ValueId) -> Option<natural::Immediate> {
        match (self.is_immediate(left), self.is_immediate(right)) {
            (true, true) => Some(natural::Immediate::Both),
            (true, false) => Some(natural::Immediate::Left),
            (false, true) => Some(natural::Immediate::Right),
            (false, false) => None,
        }
    }

    fn record(&self, b: &Builder, site: Storage) {
        self.choose(b.writing(), site, None);
    }

    /// Record how `list`, a value of the source program, is changed.
    fn record_change(&self, b: &Builder, site: Storage, list: ValueId) {
        self.choose(b.writing(), site, Some(list));
    }

    /// Record how `list` is made ready for a loop that changes it as its
    /// parameter `carried`. The loop may be of a definition that was called
    /// where the loop is.
    fn record_entry(&self, b: &Builder, site: Storage, list: ValueId, carried: ValueId) {
        let at = self.source.place_of(carried).or_else(|| b.writing());
        self.choose(at, site, Some(list));
    }

    fn choose(&self, at: Option<PlaceId>, site: Storage, list: Option<ValueId>) {
        if let Some(sites) = &self.sites {
            sites.borrow_mut().push(Chosen { site, at, list });
        }
    }

    /// Rebuild every function body into `output`.
    pub(super) fn define_bodies(
        &mut self,
        output: &mut Program,
        mut report: Option<&mut crate::ir::Report>,
    ) {
        if self.share_sums() {
            self.take_sum = self.library.consuming_sum(output);
        }
        self.sites = report.as_ref().map(|_| RefCell::default());
        for (id, function) in self.source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            self.cell_form.set(CellForm::in_function(&self.plan, id));
            let entry = id == self.source.entry();
            output.define(id, |b, params| {
                if entry {
                    self.shapes.statics.relocate(b);
                }
                if let Some(map) = self.reusable_map(id) {
                    self.record(b, Storage::Map);
                    self.map(b, body, params, map);
                } else {
                    self.region(b, body, params);
                }
            });
            if let (Some(report), Some(sites)) = (&mut report, &mut self.sites) {
                report.sites(id, sites.get_mut().drain(..));
            }
        }
    }

    /// Write a routine for each kind of cell [`Reuse::copied`] names.
    pub(super) fn define_copies(&mut self, output: &mut Program) {
        let mut routines: BTreeMap<(Built, u64), FunctionId> = BTreeMap::new();
        for &(site, built) in &self.reuse.copied {
            let constructor = self.constructor(built.cell, built.tag, built.shape);
            let next = routines.len();
            let routine = *routines
                .entry((constructor.built, constructor.variant))
                .or_insert_with(|| {
                    let name = match next {
                        0 => "cell.copy".to_owned(),
                        n => format!("cell.copy.{}", n + 1),
                    };
                    let routine = output.declare(&name, &[Class::Address], &[Class::Address]);
                    output.define(routine, |b, args| self.copy_cell(b, args[0], constructor));
                    routine
                });
            self.copies.insert(site, routine);
        }
    }

    /// Give up a claim to the cell at `object`, never the last, for a new
    /// one holding the same fields.
    fn copy_cell(&self, b: &mut Builder, object: ValueId, constructor: Constructor) {
        let shape = constructor.built.shape;
        let packed = self.shapes.packed(shape);
        let copy = self.new_cell(b, constructor);
        let (from, to) = (
            Payload::new(object, self.fields_at()),
            Payload::new(copy, self.fields_at()),
        );
        for unit in &packed.units {
            let class = match unit.width {
                Width::Bits64 => Class::fixed(64),
                _ => Class::Word,
            };
            let at = |payload: Payload| {
                let bytes = i32::try_from(payload.offset + unit.offset);
                Offset::Bytes(bytes.expect("checked object layout"))
            };
            let held = b.load_as(unit.width, from.object, at(from), class);
            b.store(unit.width, to.object, at(to), held);
        }
        let claims = self
            .cells
            .as_ref()
            .expect("cell helpers were requested")
            .claims;
        for (index, &class) in self.source.shaped(shape).iter().enumerate() {
            if managed(class) {
                let index = u32::try_from(index).expect("checked leaf index");
                let field = PackedField {
                    layout: packed,
                    index,
                };
                let value = Self::load_leaf_as(b, class, to, field);
                claims.retain(b, super::super::packing::kind(class), value, None);
            }
        }
        b.call(self.library.release, &[object]);
        b.ret(&[copy]);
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
        if self.byte_borrows.contains(old) {
            return;
        }
        if let Some(&head) = self.root_heads.borrow().get(&old) {
            b.call(self.chunks.expect("region root").release, &[head]);
        } else {
            let family = self.families.find(old);
            let code = self.code_of(old);
            self.release(b, self.source.class(old), self.value(old), (family, code));
        }
    }

    /// Take another claim to `old`, of `class`.
    fn retained(&self, b: &mut Builder, class: Class, old: ValueId) {
        if self.byte_borrows.contains(old) {
            return;
        }
        let value = self.value(old);
        match class {
            Class::Natural => {
                self.library.retain_value(b, value);
            }
            Class::Cell(_) => {
                let code = self.code_of(old);
                let object = self.shapes.header.counted(b, value, code, true);
                self.library.retain_object(b, object);
            }
            Class::Buffer(_) => {
                self.list_form(old).claim(b, &self.library, value);
            }
            _ => {}
        }
    }

    /// A prepend of runs of one buffer value, which holds one claim for
    /// the two, as `p.take(n).reverse().concat(p.drop(n))` does: a front
    /// nothing else holds turned round where it lies, and otherwise a
    /// claim taken for the second run and the prepend written as ever.
    fn prepend_own(
        &self,
        b: &mut Builder,
        element: sequence::Element<'_>,
        onto: BufferSlice,
        from: BufferSlice,
    ) -> [ValueId; 2] {
        let sequences = self.sequence_library();
        let own = sequence::Library::own_front(b, onto, from);
        let joined = b.if_(
            own,
            &[Class::Address, Class::Word],
            |b| {
                sequences.turn(b, element, from);
                b.yield_(&[from.buffer, from.start]);
            },
            |b| {
                if sequences.copied_width(element.packed).is_some() {
                    let joined = sequences.prepend_fresh(b, element, onto, from);
                    b.yield_(&joined);
                    return;
                }
                // Held twice now, the front is not turned where it lies.
                self.library
                    .retain_object(b, natural::Counted::block(onto.buffer));
                let joined = sequences.prepend_copied(b, element, onto, from);
                b.yield_(&joined);
            },
        );
        [joined[0], joined[1]]
    }

    /// What gives up an object of `family`.
    fn last(&self, family: Option<Family>) -> crate::ir::cell::Last {
        self.cells
            .as_ref()
            .expect("cell helpers were requested")
            .releases
            .of(family)
    }

    fn empty_buffer(
        &self,
        b: &mut Builder,
        result: ValueId,
        count: ValueId,
        shape: ShapeId,
    ) -> ValueId {
        self.record(b, Storage::Room);
        let allocate = self
            .cells
            .as_ref()
            .expect("cell helpers were requested")
            .allocate;
        let size = self.shapes.packed(shape).size;
        let count = word(b, self.value(count));
        if self.shapes.packed(shape).managed().next().is_some() {
            let element = self.element(result, shape);
            return self
                .sequences
                .as_ref()
                .expect("buffer helpers")
                .empty_room(b, element, count);
        }
        let stride = b.constant(Class::Word, size);
        sequence::allocate(b, allocate, stride, count, self.word_bytes)
    }

    fn join_buffer(&self, operands: &[ValueId], shape: ShapeId) -> sequence::JoinBuffer {
        let views = [0, 3].map(|i| self.byte_borrows.contains(operands[i]));
        match views {
            [true, true] => return sequence::JoinBuffer::BothViews,
            [true, false] => return sequence::JoinBuffer::FirstView,
            [false, true] => return sequence::JoinBuffer::LastView,
            _ => {}
        }
        if operands[0] == operands[3] {
            return sequence::JoinBuffer::Shared;
        }
        let literal_byte_slice = self.element(operands[0], shape).packed.size == 1
            && self.list_form(operands[0]) == super::ListForm::Slice
            && self.immortal.get_or_init(|| super::immortal(self.source))[operands[3].index()];
        if !literal_byte_slice {
            return sequence::JoinBuffer::Separate;
        }
        let short =
            |bytes| bytes > 0 && crate::ir::block::is_short(bytes, self.source.word().bits());
        if self.source.constant_value(operands[5]).is_some_and(short) {
            // A few loads and stores, and no claim to give up.
            sequence::JoinBuffer::LastView
        } else if matches!(
            self.source.class(operands[5]),
            Class::Bounded(barb::Bounds {
                low: 1,
                high: Some(2)
            })
        ) {
            sequence::JoinBuffer::ShortStatic
        } else {
            sequence::JoinBuffer::Separate
        }
    }

    /// What the elements of `shape` are in the buffer `old`.
    fn element(&self, old: ValueId, shape: ShapeId) -> sequence::Element<'_> {
        let sequences = self.sequence_library();
        sequence::Element {
            form: self.list_form(old),
            packed: self.shapes.packed(shape),
            held: sequences.held(self.families.of_value(old), shape),
        }
    }

    fn list_form(&self, buffer: ValueId) -> super::ListForm {
        self.list_form_for_family(self.families.find(buffer))
    }

    fn list_form_for_family(&self, family: Option<Family>) -> super::ListForm {
        family
            .and_then(|family| self.families.list_form(family))
            .expect("a buffer family")
    }

    /// Give up a claim to `value`, of `class`; a cell's or a buffer's of
    /// `family`, and a cell's whose address holds `code` where that is
    /// known.
    fn release(
        &self,
        b: &mut Builder,
        class: Class,
        value: ValueId,
        (family, code): (Option<Family>, Option<u64>),
    ) {
        match class {
            Class::Natural => self.library.release_value(b, value),
            Class::Cell(_) => {
                let last = self.last(family).routine;
                let to_block = last == self.library.release;
                let object = self.shapes.header.counted(b, value, code, to_block);
                self.library.release_object(b, object, last);
            }
            Class::Buffer(_) => {
                let last = self.last(family).routine;
                let form = family
                    .and_then(|family| self.families.list_form(family))
                    .unwrap_or_default();
                form.release(b, &self.library, value, last);
            }
            _ => {}
        }
    }

    /// The constructor building `cell`, of `tag` and `shape`. Nothing
    /// reads the variant of a cell built in a region, which is never given
    /// up alone.
    fn constructor(&self, cell: ValueId, tag: u32, shape: ShapeId) -> Constructor {
        let built = Built { tag, shape };
        let variant = if self.cell_form.get().is_regional() {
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
        let packed = self.shapes.packed(shape);
        let object = match self.cell_form.get().constructor(!claimed.is_empty()) {
            CellForm::NullableRegion => return self.nullable_cell(b, shape, claimed),
            // Without fields every one is the same, and none is allocated.
            CellForm::Static => {
                let block = b.address_of(self.shapes.bare[&tag]);
                return self.shapes.header.tagged(b, block, tag, 0);
            }
            CellForm::Region => {
                self.record(b, Storage::Region);
                let bytes = region::node_bytes(packed, self.shapes.header);
                let bytes = b.constant(Class::Word, bytes);
                let node = b.call_one(self.chunks.expect("region constructor").allocate, &[bytes]);
                self.store_header(b, node, constructor);
                node
            }
            CellForm::Counted => {
                self.record(b, Storage::Counted);
                self.new_cell(b, constructor)
            }
        };
        let fields = self.fields_at();
        Self::store_leaves(b, Payload::new(object, fields), packed, claimed);
        self.tagged(b, object, constructor)
    }

    /// The value of the cell `constructor` built at `block`.
    fn tagged(&self, b: &mut Builder, block: ValueId, constructor: Constructor) -> ValueId {
        self.shapes
            .header
            .tagged(b, block, constructor.built.tag, constructor.variant)
    }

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
        if let Some(runs) = &self.shapes.runs {
            let size = runs.size_of(self.shapes.packed(shape));
            return NewBlock {
                at: runs.allocate(b, size),
                header: Written::Yes,
            };
        }
        if let Some(shared) = header.shared(fields, tag, constructor.variant)
            && let Some(blocks) = self.library.shared_cell.or_else(|| {
                assert!(
                    !header.shares_word_0(),
                    "a cell sharing word 0 has its allocator"
                );
                None
            })
        {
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
        if block.is_copied {
            let object = b.convert(Class::Address, block.at);
            self.store_header(b, object, constructor);
            Self::store_units(b, Payload::new(object, payload), written, |at| claimed[at]);
            return self.tagged(b, object, constructor);
        }
        let object = b.if_(
            block.at,
            &[Class::Address],
            |b| {
                let object = b.convert(Class::Address, block.at);
                b.yield_(&[object]);
            },
            |b| {
                let object = self.new_block(b, constructor).at;
                Self::store_units(b, Payload::new(object, payload), kept, |at| claimed[at]);
                b.yield_(&[object]);
            },
        )[0];
        // After both arms, so that the one reusing a block stays empty: a
        // new block that came with its header is written it once more.
        self.store_header(b, object, constructor);
        Self::store_units(b, Payload::new(object, payload), written, |at| claimed[at]);
        self.tagged(b, object, constructor)
    }

    fn nullable_cell(&self, b: &mut Builder, shape: ShapeId, fields: &[ValueId]) -> ValueId {
        if fields.is_empty() {
            return b.constant(Class::Address, 0);
        }
        self.record(b, Storage::Region);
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

    /// Where the fields of `cell` begin.
    fn payload(&self, b: &mut Builder, cell: ValueId) -> Payload {
        let block = self
            .shapes
            .header
            .block(b, self.value(cell), self.code_of(cell));
        Payload::new(block.at, block.bytes(self.fields_at()))
    }

    /// Where an object's fields begin, in bytes from its start.
    fn fields_at(&self) -> u64 {
        self.shapes.header.fields()
    }

    /// Store each leaf of `packed` from `values`, the first `at` bytes past
    /// `object`.
    fn store_leaves(b: &mut Builder, payload: Payload, packed: &Packed, values: &[ValueId]) {
        packed.write(b, payload.object, payload.offset, values);
    }

    fn store_units<'u>(
        b: &mut Builder,
        Payload { object, offset: at }: Payload,
        units: impl IntoIterator<Item = &'u Unit>,
        values: impl Fn(usize) -> ValueId + Copy,
    ) {
        for unit in units {
            let offset = i32::try_from(at + unit.offset).expect("checked object layout");
            let value = unit.value_from(b, values);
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
        let index = usize::try_from(index).expect("checked leaf index");
        if let Some(value) = packed.read_stored(b, object, at, index) {
            return value;
        }
        if packed.whole_child && index == 2 {
            let offset = i32::try_from(at + packed.leaves[0].offset).expect("checked offset");
            let child = b.load(Width::Word, object, Offset::Bytes(offset));
            let child = b.convert(Class::Address, child);
            return b.load(Width::Word, child, Offset::Words(sequence::HIGH));
        }
        let leaf = packed.leaves[index];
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
    fn push(
        &self,
        b: &mut Builder,
        sequence: BufferSlice,
        ownership: BufferOwnership,
        element: sequence::Element<'_>,
        claimed: &[ValueId],
    ) -> [ValueId; 2] {
        let sequences = self.sequence_library();
        let is_unique = matches!(ownership, BufferOwnership::Unique);
        let [room, front] = sequences.room(b, element, sequence, is_unique);
        let at = element.form.read(
            b,
            room,
            element.packed,
            front,
            self.shapes.header.word_bits(),
        );
        element.form.write(b, at, element.packed, claimed);
        [room, front]
    }

    /// Whether the push or append answering `result` is to a buffer nothing
    /// else holds, noted in the storage report.
    fn grown(&self, b: &Builder, result: ValueId, buffer: ValueId) -> BufferOwnership {
        let (ownership, site) = if self.unique.grown.contains(&result) {
            (BufferOwnership::Unique, Storage::AppendUnique)
        } else {
            (BufferOwnership::Unknown, Storage::Extend)
        };
        self.record_change(b, site, buffer);
        ownership
    }

    /// The sequence followed by the element whose leaves are `claimed`:
    /// written after it in a buffer nothing else holds with room.
    fn append(
        &self,
        b: &mut Builder,
        sequence: BufferSlice,
        ownership: BufferOwnership,
        element: sequence::Element<'_>,
        claimed: &[ValueId],
    ) -> [ValueId; 2] {
        let packed = element.packed;
        let sequences = self.sequence_library();
        let [room, start, element] = if matches!(ownership, BufferOwnership::Unique) {
            sequences.after_unique(b, element, sequence)
        } else {
            sequences.after(b, element, sequence)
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
        let sequences = self.sequence_library();
        let kept = self.unique.kept.get(&result).map_or(&[][..], Vec::as_slice);
        let typed = self.element(operands[0], shape);
        let [owned, front, element] = if self.unique.replaced.contains_key(&result) {
            self.record_change(b, Storage::ReplaceUnique, operands[0]);
            let written = sequences.replace_unique(b, typed, sequence, index);
            let mut retained = self.retained_leaves(result);
            // A refill follows a logical clear which already gave up
            // the old claims, even though the bytes are still there, but
            // for those of the leaves it left alone.
            if self.unique.cleared.contains(&operands[0]) {
                retained.extend((0..claimed.len()).filter(|leaf| !kept.contains(leaf)));
            }
            sequences.release_except(b, typed, written[2], &retained);
            written
        } else if let Some(leaves) = self.keeping(result) {
            self.record_change(b, Storage::Replace, operands[0]);
            let at: Vec<_> = leaves.iter().map(|&(leaf, _)| leaf).collect();
            let reclaim = |b: &mut Builder, leaf: usize| {
                let (_, value) = leaves[at.iter().position(|&at| at == leaf).expect("kept")];
                self.retained(b, self.source.class(value), value);
            };
            sequences.replace_keeping(b, typed, sequence, index, &at, reclaim)
        } else {
            self.record_change(b, Storage::Replace, operands[0]);
            sequences.replace(b, typed, sequence, index)
        };
        if self.unique.cleared.contains(&result) {
            return [owned, front];
        }
        let payload = Payload::new(element, 0);
        if packed.has_stored() || kept.is_empty() {
            Self::store_leaves(b, payload, packed, &claimed);
            return [owned, front];
        }
        self.store_kept(b, element, shape, kept, &claimed);
        [owned, front]
    }

    const fn sequence_library(&self) -> &SequenceLibrary {
        self.sequences
            .as_ref()
            .expect("buffer helpers were requested")
    }

    fn retained_leaves(&self, result: ValueId) -> Vec<usize> {
        self.keeping(result)
            .unwrap_or_default()
            .iter()
            .map(|&(leaf, _)| leaf)
            .collect()
    }

    /// The leaves of replacement `result` that keep the claim the element
    /// it replaces held, each with the value read from it, where the
    /// replacement is written so.
    fn keeping(&self, result: ValueId) -> Option<&[(usize, ValueId)]> {
        let kept = self.unique.kept_claims.get(&result)?;
        let leaves: Vec<_> = kept.leaves.iter().map(|&(leaf, _)| leaf).collect();
        let keeps = kept
            .leaves
            .iter()
            .all(|&(_, value)| !self.byte_borrows.contains(value))
            && self
                .sequences
                .as_ref()?
                .keeps_claims(self.element(kept.buffer, kept.shape), &leaves);
        keeps.then_some(kept.leaves.as_slice())
    }

    /// Whether `op` at `place` takes or gives up a claim that needs no
    /// counting: to a natural known there to be immediate, or one a
    /// replacement keeps.
    fn claim_uncounted(&self, place: (RegionId, usize), op: Op) -> bool {
        matches!(op, Op::Claim { value } | Op::Release { value }
            if self.small_within.contains(&(place.0, value)))
            || (matches!(op, Op::Claim { .. }) && self.claim_kept(place))
    }

    /// Whether the claim taken at `place` is one a replacement keeps from
    /// the element it replaces.
    fn claim_kept(&self, place: (RegionId, usize)) -> bool {
        self.kept_claims
            .get_or_init(|| {
                let replacements = self.unique.kept_claims.iter();
                replacements
                    .filter(|&(&result, _)| self.keeping(result).is_some())
                    .flat_map(|(_, kept)| kept.claims.iter().copied())
                    .collect()
            })
            .contains(&place)
    }

    /// The leaves of a replaced element but those `kept`, read from it
    /// unchanged. A copy holds the element as it was, so in place or not,
    /// those are there already: a unit of only such is left alone, and
    /// one with some has only the others written in.
    fn store_kept(
        &self,
        b: &mut Builder,
        element: ValueId,
        shape: ShapeId,
        kept: &[usize],
        claimed: &[ValueId],
    ) {
        let classes = self.source.shaped(shape);
        let is_kept = |leaf: usize| kept.binary_search(&leaf).is_ok();
        for unit in &self.shapes.packed(shape).units {
            if unit.all(is_kept) {
                continue;
            }
            let offset = Offset::Bytes(i32::try_from(unit.offset).expect("checked object layout"));
            let merged = |b: &mut Builder| {
                if unit.all(|leaf| !is_kept(leaf)) {
                    return None;
                }
                let old = b.load(unit.width, element, offset);
                unit.merged(b, classes, old, is_kept, |at| claimed[at])
            };
            let value = merged(b).unwrap_or_else(|| unit.value(b, claimed));
            b.store(unit.width, element, offset, value);
        }
    }

    /// A loop's initial state, with each buffer it rewrites every time round
    /// made one nothing else holds, where it may not be: its start beside
    /// it moves with it where it is copied. A buffer the loop reserves room
    /// in on entry is made one then.
    fn owned_on_entry(
        &self,
        roots: &[ValueId],
        b: &mut Builder,
        body: RegionId,
        mut initial: Vec<ValueId>,
    ) -> Vec<ValueId> {
        let Some(owning) = self.unique.owned.get(&body) else {
            return initial;
        };
        let sequences = self.sequence_library();
        let reserved = self
            .reserved
            .loops
            .get(&body)
            .map(|counted| counted.sequence);
        let params = self.source.values(self.source.region(body).params);
        for &Owned { at, shape, by } in owning {
            if reserved == Some(at.buffer) {
                continue;
            }
            let element = self.element(params[at.buffer], shape);
            let (start, len) = (word(b, initial[at.start]), word(b, initial[at.len]));
            let sequence = BufferSlice::new(initial[at.buffer], start, len);
            self.record_entry(b, Storage::LoopCopy, roots[at.buffer], params[at.buffer]);
            let [owned, front] = match by {
                Rewrite::Replacing => sequences.own(b, element, sequence),
                Rewrite::Appending => sequences.own_to_append(b, element, sequence),
            };
            initial[at.buffer] = owned;
            initial[at.start] = if b.class(initial[at.start]) == Class::Word {
                front
            } else {
                b.convert(b.class(initial[at.start]), front)
            };
        }
        initial
    }

    /// Neither the product nor the rounded buffer size may wrap before
    /// unchecked writes. A zero dimension contributes no elements.
    fn reserve_product(
        &self,
        b: &mut Builder,
        [rows, cols]: [ValueId; 2],
        sequence: BufferSlice,
        element: sequence::Element<'_>,
        end: End,
    ) -> [ValueId; 2] {
        let BufferSlice { buffer, start, len } = sequence;
        let high = b.binary(Binary::MulHigh, rows, cols);
        b.fail_if(high, self.library.fail);
        let count = b.binary(Binary::Mul, rows, cols);
        let max = u64::MAX >> (64 - self.word_bits());
        let header = element.form.header(element.packed).words() * self.word_bytes;
        let limit = max.saturating_sub(header) / element.packed.size.max(1);
        let limit = b.constant(Class::Word, limit.saturating_sub(1));
        // The capacity check also includes the slice offset. A wrapped
        // end could otherwise make a short buffer look large enough.
        let used = b.binary(Binary::Add, start, len);
        let remaining = b.binary(Binary::Monus, limit, used);
        let too_many = b.compare(Relation::Less, remaining, count);
        b.fail_if(too_many, self.library.fail);
        let sequences = self.sequence_library();
        let result = b.if_(
            count,
            &[Class::Address, Class::Word],
            |b| {
                let room = sequences.reserved(b, element, sequence, count, end);
                b.yield_(&room);
            },
            |b| b.yield_(&[buffer, start]),
        );
        [result[0], result[1]]
    }

    /// A counted loop's first state, its list made a buffer nothing else
    /// holds with room for every element the loop is to write.
    fn reserved_on_entry(
        &self,
        roots: &[ValueId],
        b: &mut Builder,
        body: RegionId,
        mut initial: Vec<ValueId>,
    ) -> Vec<ValueId> {
        let Some(plan) = self.reserved.loops.get(&body) else {
            return initial;
        };
        let at = plan.sequence;
        let (end, prefix, minimum) = (plan.end, plan.prefix, plan.minimum);
        let sequences = self.sequence_library();
        let (start, len) = (word(b, initial[at + 1]), word(b, initial[at + 2]));
        let count = plan
            .counts
            .iter()
            .map(|&count| word(b, initial[count]))
            .collect::<Vec<_>>()
            .into_iter()
            .reduce(|least, count| {
                let fewer = b.compare(Relation::Less, count, least);
                let fewer = b.convert(Class::fixed(1), fewer);
                b.select(fewer, count, least)
            })
            .expect("a counted loop has a count");
        let sequence = BufferSlice::new(initial[at], start, len);
        let params = self.source.values(self.source.region(body).params);
        let element = self.element(params[at], plan.shape);
        self.record_entry(b, Storage::LoopReserve, roots[at], params[at]);
        let fresh = end == End::Back
            && (prefix != 0 || minimum != 0)
            && self.starts_empty(b, roots[at], len);
        let [room, front] = if let Some(width) = plan.width {
            let width = word(b, initial[width]);
            self.reserve_product(b, [count, width], sequence, element, end)
        } else if fresh && let Some(room) = sequences.prefixed(b, element, count, prefix, minimum) {
            self.reserved.prefixed.borrow_mut().insert(body);
            room
        } else {
            self.reserve(b, roots[at], element, sequence, count, end)
        };
        initial[at] = room;
        initial[at + 1] = b.convert(b.class(initial[at + 1]), front);
        initial
    }

    fn concat(
        &self,
        b: &mut Builder,
        operands: crate::ir::Range,
        shape: ShapeId,
        dynamic: u32,
        result: ValueId,
    ) -> ValueId {
        let operands = self.source.values(operands);
        let element = self.element(operands[0], shape);
        let parts: Vec<_> = operands
            .as_chunks::<3>()
            .0
            .iter()
            .map(|part| {
                BufferSlice::new(
                    self.value(part[0]),
                    word(b, self.value(part[1])),
                    word(b, self.value(part[2])),
                )
            })
            .collect();
        let sequences = self.sequence_library();
        if let Some(&(body, index)) = self.reserved.pieces.get(&result)
            && self.reserved.prefixed.borrow().contains(&body)
            && let Some(buffer) = sequences.wrap(b, element, &parts, index)
        {
            self.reserved.transferred.set(Some(operands[3 * index]));
            return buffer;
        }
        sequences.concat_bytes(b, element, &parts, dynamic)
    }

    /// Whether the sequence of `len` in `root` is the empty list in the
    /// image, whose buffer has no room and no claims to count.
    fn starts_empty(&self, b: &Builder, root: ValueId, len: ValueId) -> bool {
        b.constant_value(len) == Some(0)
            && self.immortal.get_or_init(|| super::immortal(self.source))[root.index()]
    }

    /// The sequence `root` holds with room for `count` more elements at its
    /// `end`: the buffer, nothing else holds, and where it starts there. One
    /// that starts empty has nothing to copy or give up.
    fn reserve(
        &self,
        b: &mut Builder,
        root: ValueId,
        element: sequence::Element<'_>,
        sequence: BufferSlice,
        count: ValueId,
        end: End,
    ) -> [ValueId; 2] {
        let sequences = self.sequence_library();
        if self.starts_empty(b, root, sequence.len) {
            sequences.begun(b, element, count, end)
        } else {
            sequences.reserved(b, element, sequence, count, end)
        }
    }

    /// One element written at `end` of a sequence that has room for it.
    fn write_reserved(
        &self,
        b: &mut Builder,
        BufferSlice { buffer, start, len }: BufferSlice,
        end: End,
        (shape, form): (ShapeId, super::ListForm),
        claimed: &[ValueId],
    ) -> Vec<ValueId> {
        let packed = self.shapes.packed(shape);
        self.record(b, Storage::ReservedWrite);
        let (front, at) = match end {
            End::Front => {
                let one = b.constant(Class::Word, 1);
                let front = b.binary(Binary::Sub, start, one);
                (front, front)
            }
            End::Back => (start, b.binary(Binary::Add, start, len)),
        };
        let element = form.read(b, buffer, packed, at, self.shapes.header.word_bits());
        form.write(b, element, packed, claimed);
        vec![buffer, front]
    }

    /// A fresh buffer of `count` copies of an element, as one fill: of a
    /// one-byte element, or of a wider one that is zero, every byte of which
    /// is zero.
    fn repeat(
        &self,
        b: &mut Builder,
        result: ValueId,
        count: ValueId,
        fields: &[ValueId],
        zero: bool,
        shape: ShapeId,
    ) -> ValueId {
        let form = self.list_form(result);
        let packed = self.shapes.packed(shape);
        assert!(
            packed.size == 1 || zero,
            "lowering repeats only an element of one byte, or zero"
        );
        let stride = b.constant(Class::Word, packed.size);
        let fresh = if packed.managed().next().is_some() {
            // Zeros are naturals holding no claims, so every slot is
            // counted from the start, as after that many pushes.
            let element = self.element(result, shape);
            self.sequences
                .as_ref()
                .expect("buffer helpers")
                .counted_room(b, element, count)
        } else {
            let allocate = self
                .cells
                .as_ref()
                .expect("cell helpers were requested")
                .allocate;
            sequence::allocate(b, allocate, stride, count, self.word_bytes)
        };
        let start = b.constant(Class::Word, 0);
        let first = form.read(b, fresh, packed, start, self.shapes.header.word_bits());
        let (bytes, byte) = if packed.size == 1 {
            let byte = packed
                .units
                .first()
                .map_or(start, |unit| unit.value(b, fields));
            (count, b.convert(Class::fixed(8), byte))
        } else {
            (
                b.binary(Binary::Mul, count, stride),
                b.constant(Class::fixed(8), 0),
            )
        };
        let fill = crate::ir::block::Block::new(crate::ir::block::BlockKind::Fill);
        b.block(fill, &[first, bytes, byte]);
        fresh
    }

    /// The first of `count` element pairs of two runs whose bytes differ, as
    /// a block comparison of their bytes and that byte's element.
    fn difference(
        &self,
        b: &mut Builder,
        runs: [(BufferPosition, super::ListForm); 2],
        count: ValueId,
        shape: ShapeId,
    ) -> ValueId {
        let packed = self.shapes.packed(shape);
        let [left, right] = runs.map(|(BufferPosition { buffer, start }, form)| {
            form.read(b, buffer, packed, start, self.shapes.header.word_bits())
        });
        let size = b.constant(Class::Word, packed.size);
        let bytes = b.binary(Binary::Mul, count, size);
        let block = crate::ir::block::Block::new(crate::ir::block::BlockKind::Difference);
        let byte = b
            .block(block, &[left, right, bytes])
            .expect("a difference returns an index");
        match packed.size {
            0 => count,
            1 => byte,
            _ => b.binary(Binary::Div, byte, size),
        }
    }

    /// Read one leaf of element `start` of a buffer, holding a claim to it.
    fn buffer_field(
        &self,
        b: &mut Builder,
        old_result: ValueId,
        (BufferPosition { buffer, start }, source): (BufferPosition, ValueId),
        shape: ShapeId,
        index: u32,
    ) -> ValueId {
        let packed = self.shapes.packed(shape);
        let class = self.source.class(old_result);
        // A short list held in the element itself starts where that lies.
        if let Some(number) = self.agreed_fields[old_result.index()]
            && class.is_number()
            && class != Class::Natural
            && !packed.has_stored()
        {
            return b.constant(class, number);
        }
        let start = word(b, start);
        let form = self.list_form(source);
        // The length, address and scalar leaves can share the index
        // calculation. Fold the header into each leaf's displacement.
        let payload = if packed.has_stored() && packed.managed().next().is_none() {
            let stride = b.constant(Class::Word, form.step(packed));
            let skipped = b.binary(Binary::Mul, start, stride);
            let at = crate::ir::cell::byte_offset(b, buffer, skipped);
            Payload::new(at, form.header(packed).words() * self.word_bytes)
        } else {
            // Keep the text address separate where reads of the other leaves
            // can call the reference-count runtime before the text is read.
            let element = form.read(b, buffer, packed, start, self.shapes.header.word_bits());
            Payload::new(element, 0)
        };
        self.load_leaf(
            b,
            old_result,
            payload,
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
        let payload = if self.plan.nullable.cells.contains_key(&cell) {
            let fields = self.chunks.expect("region reader").payload_offset;
            Payload::new(self.value(cell), fields)
        } else {
            self.payload(b, cell)
        };
        self.load_leaf(
            b,
            old_result,
            payload,
            PackedField {
                layout: packed,
                index,
            },
        )
    }

    /// Walk one region, writing each instruction for the target, a claim
    /// taken or given up among them.
    pub(super) fn region(&self, b: &mut Builder, region: RegionId, params: &[ValueId]) {
        self.enter(b, region, params);
        let outer = b.writing();
        let ops: Vec<_> = self.source.walk(region).collect();
        let mut ahead = Ahead::default();
        for (at, &(op, results)) in ops.iter().enumerate() {
            b.resume(self.source.written_at(*op, results));
            self.write(b, region, &ops, at, &mut ahead);
        }
        if let Some(terminator) = self.source.region(region).terminator {
            b.resume(terminator.at.0);
            self.exit(b, region, terminator);
        }
        b.resume(outer);
    }

    /// Write the instruction `at` of `ops`, and any that go with it.
    fn write(
        &self,
        b: &mut Builder,
        region: RegionId,
        ops: &[(&Op, &[ValueId])],
        at: usize,
        Ahead { deferred, fused }: &mut Ahead,
    ) {
        let (op, results) = ops[at];
        self.tags.borrow_mut().note(*op, results);
        if deferred.remove(&at) || self.claim_uncounted((region, at), *op) {
            return;
        }
        if let Some(count) = self.write_run(b, region, ops, at) {
            deferred.extend(at + 1..=at + count);
            return;
        }
        if let Some(taken) = self.find_destructure(ops, at) {
            deferred.extend(taken.claims.iter().skip(1).map(|&(place, _)| place));
            let claimed: Vec<_> = taken.claims.iter().map(|&(_, value)| value).collect();
            fused.insert(taken.release, claimed);
            return;
        }
        if let Op::Release { value } = *op {
            if let Some(claimed) = fused.remove(&at) {
                self.release_destructured_cell(b, (region, at), value, &claimed);
                return;
            }
            if let Some(&shape) = self.reuse.kept.get(&(region, at)) {
                self.keep_block(b, (region, at), value, shape, &[]);
                return;
            }
        }
        let fresh = self.op(b, *op, results);
        for (&old, new) in results.iter().zip(fresh) {
            self.mapped(old, new);
        }
    }

    fn enter(&self, b: &mut Builder, region: RegionId, params: &[ValueId]) {
        let old = self.source.region(region);
        b.ends(old.termination);
        for (&old, &new) in self.source.values(old.params).iter().zip(params) {
            self.mapped(old, new);
        }
        self.free_unused(b, region);
    }

    fn write_run(
        &self,
        b: &mut Builder,
        region: RegionId,
        ops: &[(&Op, &[ValueId])],
        at: usize,
    ) -> Option<usize> {
        if self.write_digits(b, &ops[at..]) {
            return Some(1);
        }
        self.write_pieces(b, &ops[at..])
            .or_else(|| self.write_sum(b, &self.source.ops(region)[at..], ops[at].1))
    }

    /// Appends one after another need only one capacity check. A slice
    /// claimed solely to give it to a join can be borrowed through the copy,
    /// since no other operation intervenes.
    fn write_pieces(&self, b: &mut Builder, ops: &[(&Op, &[ValueId])]) -> Option<usize> {
        // Sums of slice lengths fit in one word on 64-bit targets.
        if self.source.word().bits() != 64
            || !matches!(ops[0].0, Op::Claim { .. } | Op::BufferExtend { .. })
        {
            return None;
        }
        let run = self.pieces(ops)?;
        // A claim that comes first has no place of its own.
        let place = ops[..run.ops]
            .iter()
            .find_map(|(op, results)| self.source.written_at(**op, results));
        b.in_place_of(place, |b| {
            for &at in &run.known {
                let (op, results) = ops[at];
                let fresh = self.op(b, *op, results);
                for (&old, new) in results.iter().zip(fresh) {
                    self.mapped(old, new);
                }
            }
            self.record_change(b, Storage::Join, run.pieces[0].values[0]);
            self.emit_pieces(b, &run);
        });
        Some(run.ops - 1)
    }

    /// The appends `ops` starts with, each to what the one before made.
    fn pieces<'a>(&'a self, ops: &[(&Op, &'a [ValueId])]) -> Option<PieceRun<'a>> {
        let mut at = 0;
        let first = self.piece(ops, &mut at)?;
        let list = first.values[0];
        if !self.can_extend(&first) || !self.can_place(list, &first) {
            return None;
        }
        let mut run = PieceRun {
            pieces: vec![first],
            sums: Vec::new(),
            known: Vec::new(),
            ops: at,
        };
        while let Some((piece, sum, known)) = self.next_piece(ops, &mut at, run.pieces.last()?)
            && piece.values[3] != list
            && self.can_place(list, &piece)
        {
            run.pieces.push(piece);
            run.sums.push(sum);
            run.known.extend(known);
            run.ops = at;
        }
        // Two slices alone are joined by the routine, which is less code.
        let is_short = |piece: &Piece| self.is_short_piece(piece);
        (run.pieces.len() > 1 && run.pieces.iter().take(2).any(is_short)).then_some(run)
    }

    /// The append to what `last` made that `ops` has next, the sum that is
    /// the length it appends at, and where the literals between are.
    fn next_piece<'a>(
        &'a self,
        ops: &[(&Op, &'a [ValueId])],
        at: &mut usize,
        last: &Piece,
    ) -> Option<(Piece<'a>, ValueId, Vec<usize>)> {
        let mut known = Vec::new();
        let mut skip = |at: &mut usize| {
            while let Some((Op::Known(_) | Op::Constant { .. }, _)) = ops.get(*at) {
                known.push(*at);
                *at += 1;
            }
        };
        skip(at);
        let &(
            &Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            &[sum],
        ) = ops.get(*at)?
        else {
            return None;
        };
        *at += 1;
        skip(at);
        let piece = self.piece(ops, at)?;
        let lengths = [last.values[2], last.values[5]];
        let uses = self.uses.get_or_init(|| self.source.use_counts());
        let follows = self.source.are_same(lengths, [left, right])
            && self.source.class(sum) == Class::Word
            && piece.values[2] == sum
            && piece.values[..2] == *last.results
            && piece.shape == last.shape
            && last.results.iter().all(|v| uses[v.index()] == 1);
        follows.then_some((piece, sum, known))
    }

    fn piece<'a>(&'a self, ops: &[(&Op, &'a [ValueId])], at: &mut usize) -> Option<Piece<'a>> {
        let claim = if let (Op::Claim { value }, _) = ops.get(*at)? {
            *at += 1;
            Some(*value)
        } else {
            None
        };
        let (Op::BufferExtend { operands, shape }, results) = ops.get(*at)? else {
            return None;
        };
        *at += 1;
        let values = self.source.values(*operands);
        if claim.is_some_and(|v| v != values[3]) {
            return None;
        }
        Some(Piece {
            values,
            results,
            shape: *shape,
            borrowed: claim.is_some(),
        })
    }

    /// Whether the list `first` appends to can be made its own once, for a
    /// run of bytes.
    fn can_extend(&self, first: &Piece) -> bool {
        let list = first.values[0];
        !self.byte_borrows.contains(list)
            && list != first.values[3]
            && self.shapes.plain(first.shape)
            && self.shapes.packed(first.shape).size == 1
            && self.list_form(list) == super::ListForm::Slice
    }

    fn is_short_piece(&self, piece: &Piece) -> bool {
        self.source
            .constant_value(piece.values[5])
            .is_some_and(|n| n != 0 && crate::ir::block::is_short(n, self.source.word().bits()))
    }

    /// Whether `piece` is best written after what `list` starts. The join
    /// may instead write the list before a longer slice it is given, so text
    /// built outwards is not copied at every step.
    fn can_place(&self, list: ValueId, piece: &Piece) -> bool {
        // A loop that adds to its own list copies that only as it grows.
        let is_accumulator = || {
            self.accumulators
                .get_or_init(|| crate::ir::accumulators::accumulators(self.source))
                .contains(&list)
        };
        piece.borrowed
            || self.byte_borrows.contains(piece.values[3])
            || self.is_short_piece(piece)
            || is_accumulator()
    }

    fn emit_pieces(&self, b: &mut Builder, run: &PieceRun) {
        let s = self.sequences.as_ref().expect("sequence helpers");
        let slice = |b: &mut Builder, v: &[ValueId]| {
            BufferSlice::new(
                self.value(v[0]),
                word(b, self.value(v[1])),
                word(b, self.value(v[2])),
            )
        };
        let first = &run.pieces[0];
        let base = slice(b, first.values);
        let parts: Vec<_> = run
            .pieces
            .iter()
            .map(|piece| slice(b, &piece.values[3..]))
            .collect();
        let mut length = base.len;
        for (part, &sum) in parts.iter().zip(&run.sums) {
            length = b.binary(Binary::Add, length, part.len);
            self.mapped(sum, length);
        }
        let element = self.element(first.values[0], first.shape);
        let out = s.place(b, element, base, &parts, End::Back);
        let last = &run.pieces[run.pieces.len() - 1];
        for (&old, new) in last.results.iter().zip(out) {
            self.mapped(old, new);
        }
        for piece in &run.pieces {
            let value = piece.values[3];
            if !piece.borrowed
                && !self.immortal.get_or_init(|| super::immortal(self.source))[value.index()]
            {
                self.release_value(b, value);
            }
        }
    }

    fn write_digits(&self, b: &mut Builder, ops: &[(&Op, &[ValueId])]) -> bool {
        let Some(plan) = &self.digits else {
            return false;
        };
        let [
            (_, [buffer, _, len]),
            (Op::BufferExtend { operands, shape }, [out, start]),
            ..,
        ] = ops
        else {
            return false;
        };
        let Some(&magnitude) = plan.magnitudes.get(buffer) else {
            return false;
        };
        let values = self.source.values(*operands);
        let element = self.element(values[0], *shape);
        if element.form != super::ListForm::Slice || element.packed.size != 1 {
            return false;
        }
        let number = word(b, self.value(magnitude));
        let digits = b.call_one(plan.length, &[number]);
        let first = BufferSlice::new(
            self.value(values[0]),
            word(b, self.value(values[1])),
            word(b, self.value(values[2])),
        );
        let sequences = self
            .sequences
            .as_ref()
            .expect("a byte join needs sequence helpers");
        self.record_change(b, Storage::Join, values[0]);
        let [fresh, at] = sequences.append_digits(b, element, first, number, digits);
        self.mapped(*len, digits);
        self.mapped(*out, fresh);
        self.mapped(*start, at);
        true
    }

    fn write_sum(&self, b: &mut Builder, ops: &[Op], results: &[ValueId]) -> Option<usize> {
        let helper = self.take_sum?;
        let sum = self.sum_inputs(ops)?;
        let value = self
            .library
            .take_sum(b, helper, self.value(sum.left), self.value(sum.right));
        self.mapped(results[0], value);
        Some(sum.releases)
    }

    // On x86-64 the routine can cost more than three sites save.
    fn share_sums(&self) -> bool {
        self.library.get(Helper::Add).is_some()
            && self
                .source
                .regions
                .ids()
                .flat_map(|r| {
                    let ops = self.source.ops(r);
                    (0..ops.len()).filter_map(move |i| self.sum_inputs(&ops[i..]))
                })
                .nth(3)
                .is_some()
    }

    // Consume only releases placed by the claims pass. An immediate
    // needs no release even when another use keeps it alive.
    fn sum_inputs(&self, ops: &[Op]) -> Option<Sum> {
        let [
            Op::Binary {
                op: Binary::Add,
                left,
                right,
            },
            Op::Release { value },
            rest @ ..,
        ] = ops
        else {
            return None;
        };
        if self.source.class(*left) != Class::Natural || left == right {
            return None;
        }
        let other = if value == left {
            right
        } else if value == right {
            left
        } else {
            return None;
        };
        let releases = if matches!(rest.first(), Some(Op::Release { value }) if value == other) {
            2
        } else if self.is_immediate(*other) {
            1
        } else {
            return None;
        };
        Some(Sum {
            left: *left,
            right: *right,
            releases,
        })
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
                    let plain = self.can_take_apart(value);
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

    fn can_take_apart(&self, value: ValueId) -> bool {
        !self.plan.nullable.cells.contains_key(&value)
            && !self.root_heads.borrow().contains_key(&value)
            && !self.cell_form.get().is_regional()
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
        let object = self.block_of(b, cell);
        let unique = Self::held_once(b, object);
        b.if_(
            unique,
            &[],
            |b| {
                self.empty_destructured_cell(b, cell, shape, claimed);
                self.free_block(b, object, cell);
                b.yield_(&[]);
            },
            |b| {
                self.share_destructured_cell(b, object, claimed);
                b.yield_(&[]);
            },
        );
    }

    /// The address of the block of `cell`.
    fn block_of(&self, b: &mut Builder, cell: ValueId) -> ValueId {
        let header = self.shapes.header;
        let value = self.value(cell);
        let code = self.code_of(cell);
        header.counted(b, value, code, true).passed
    }

    /// The tag of `cell`, read as `result`.
    fn cell_tag(&self, b: &mut Builder, cell: ValueId, result: ValueId) -> ValueId {
        let value = self.value(cell);
        if let Some(tags) = self.plan.nullable.cells.get(&cell) {
            return tags.read(b, value);
        }
        let Some(read) = self.shapes.header.code_tag(b, value) else {
            return self.shapes.header.tag(b, value);
        };
        self.tags.borrow_mut().codes.insert(result, read);
        read.tag(b)
    }

    /// A comparison of two machine values: of a cell's code, where it
    /// compares the tag its address holds with a constant.
    fn compare(
        &self,
        b: &mut Builder,
        relation: Relation,
        left: ValueId,
        right: ValueId,
    ) -> ValueId {
        if relation == Relation::Equal
            && let Some((code, tag)) = self.code_compared(left, right)
        {
            return code.equals(b, tag);
        }
        b.compare(relation, self.value(left), self.value(right))
    }

    /// Write `region`, knowing the tag of a cell where `known` says.
    fn region_knowing(&self, b: &mut Builder, region: RegionId, known: Option<(ValueId, u32)>) {
        let Some((cell, tag)) = known else {
            return self.region(b, region, &[]);
        };
        let before = self.tags.borrow_mut().of_cell.insert(cell, tag);
        self.region(b, region, &[]);
        let mut tags = self.tags.borrow_mut();
        match before {
            Some(tag) => tags.of_cell.insert(cell, tag),
            None => tags.of_cell.remove(&cell),
        };
    }

    /// A tag read as its address holds it, and the tag it is compared
    /// with, where `left` is one and `right` a constant.
    fn code_compared(&self, left: ValueId, right: ValueId) -> Option<(CodeTag, u64)> {
        let tags = self.tags.borrow();
        Some((*tags.codes.get(&left)?, *tags.constants.get(&right)?))
    }

    /// The code the address of `cell` holds, where it is known here: as
    /// what built it or a branch tested says, or as its family's do.
    fn code_of(&self, cell: ValueId) -> Option<u64> {
        if !self.shapes.codes.is_by_tag() {
            return None;
        }
        if let Some(&tag) = self.tags.borrow().of_cell.get(&cell) {
            return self.shapes.header.code(tag, 0);
        }
        self.family_code(self.families.find(cell))
    }

    /// The code every cell of `family` that is read or counted holds,
    /// where that is known: zero where its cells lie at their addresses.
    fn family_code(&self, family: Option<Family>) -> Option<u64> {
        let plain = family.is_some_and(|family| self.shapes.codes.is_plain(family));
        (plain && self.shapes.codes.is_by_tag()).then_some(0)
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
        let object = self.block_of(b, cell);
        if let Some(&copy) = self.copies.get(&site) {
            let at = Self::own_block(b, object, copy);
            self.empty_destructured_cell(b, cell, shape, claimed);
            let block = Block {
                cell,
                at,
                is_copied: true,
            };
            self.blocks.borrow_mut().insert(site, block);
            return;
        }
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
                self.share_destructured_cell(b, object, claimed);
                let none = b.constant(Class::Word, 0);
                b.yield_(&[none]);
            },
        )[0];
        let block = Block {
            cell,
            at,
            is_copied: false,
        };
        self.blocks.borrow_mut().insert(site, block);
    }

    /// The block at `object`, as a word, or where something else holds it
    /// too, the one `copy` makes of it.
    fn own_block(b: &mut Builder, object: ValueId, copy: FunctionId) -> ValueId {
        let unique = Self::held_once(b, object);
        let own = b.if_(
            unique,
            &[Class::Address],
            |b| b.yield_(&[object]),
            |b| {
                let copied = b.call_one(copy, &[object]);
                b.yield_(&[copied]);
            },
        )[0];
        b.convert(Class::Word, own)
    }

    /// Free the blocks kept for a cell this region turned out not to build.
    fn free_unused(&self, b: &mut Builder, region: RegionId) {
        for site in self.reuse.unused.get(&region).into_iter().flatten() {
            let Block { cell, at, .. } = self.blocks.borrow()[site];
            b.when(at, |b| {
                let object = b.convert(Class::Address, at);
                self.free_block(b, object, cell);
            });
        }
    }

    /// Free the block at `object` of `cell`, held once, whose fields'
    /// claims are gone. Kept in runs, it goes back to its size's: the size
    /// of the shapes its family builds it as, with its tag where that is
    /// known, and otherwise as its tag says.
    fn free_block(&self, b: &mut Builder, object: ValueId, cell: ValueId) {
        let Some(runs) = &self.shapes.runs else {
            b.call(self.library.release, &[object]);
            return;
        };
        let Some(family) = self.families.find(cell) else {
            return;
        };
        let known = self.tags.borrow().of_cell.get(&cell).copied();
        let mut sizes: BTreeMap<u64, Vec<u64>> = BTreeMap::new();
        for built in self.families.built(family) {
            if known.is_some_and(|tag| tag != built.tag) {
                continue;
            }
            let size = runs.size_of(self.shapes.packed(built.shape));
            let variant = self.families.variant(family, built);
            let code = self.shapes.header.code(built.tag, variant);
            sizes
                .entry(size)
                .or_default()
                .push(code.expect("cells in runs hold their tags in their addresses"));
        }
        let value = self.value(cell);
        let sizes: Vec<(u64, Vec<u64>)> = sizes.into_iter().collect();
        Self::free_by_code(b, runs, (object, value), &sizes, self.shapes.header);
    }

    /// Free the block at `object` of the cell `value` to the first size
    /// of `sizes` whose codes hold the cell's; the last is not tested.
    fn free_by_code(
        b: &mut Builder,
        runs: &crate::ir::cell::Runs,
        (object, value): (ValueId, ValueId),
        sizes: &[(u64, Vec<u64>)],
        header: crate::ir::cell::Header,
    ) {
        let Some(((size, codes), rest)) = sizes.split_first() else {
            return;
        };
        if rest.is_empty() {
            return runs.free(b, object, *size);
        }
        let code = header.code_of_value(b, value);
        let mut each = codes.iter().map(|&expected| {
            let expected = b.constant(Class::Word, expected);
            b.compare(Relation::Equal, code, expected)
        });
        let first = each.next().expect("a size has a shape");
        let rest_tests: Vec<ValueId> = each.collect();
        let is = rest_tests
            .into_iter()
            .fold(first, |either, is| b.binary(Binary::Or, either, is));
        b.if_(
            is,
            &[],
            |b| {
                runs.free(b, object, *size);
                b.yield_(&[]);
            },
            |b| {
                Self::free_by_code(b, runs, (object, value), rest, header);
                b.yield_(&[]);
            },
        );
    }

    fn held_once(b: &mut Builder, object: ValueId) -> ValueId {
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = b.constant(Class::Word, 1);
        b.compare(Relation::Equal, refs, one)
    }

    /// Claim the fields read out of a cell something else still holds, and
    /// give up one claim to it, which is never the last. Most cells taken
    /// apart are held once, so this favours size.
    fn share_destructured_cell(&self, b: &mut Builder, object: ValueId, claimed: &[ValueId]) {
        for &value in claimed {
            match self.source.class(value) {
                Class::Natural => {
                    self.library.retain_value(b, self.value(value));
                }
                Class::Cell(_) => {
                    let field = self.value(value);
                    let code = self.code_of(value);
                    let block = self.shapes.header.counted(b, field, code, true).passed;
                    b.call(self.library.retain, &[block]);
                }
                _ => {
                    b.call(self.library.retain, &[self.value(value)]);
                }
            }
        }
        b.call(self.library.release, &[object]);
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
        let payload = self.payload(b, cell);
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
                    self.retained(b, class, again);
                }
            } else {
                let value = Self::load_leaf_as(
                    b,
                    class,
                    payload,
                    PackedField {
                        layout: packed,
                        index,
                    },
                );
                let family = self.families.of_value(cell);
                let child = self.families.child(family, shape, index);
                self.release(b, class, value, (child, self.family_code(child)));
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
        b.leave_as(terminator, &outgoing);
    }

    /// A call of `function`, which builds or reads the tree of any root
    /// among `olds`. A constructor adds to the root's chunks, and its
    /// result takes them all. A reader owning the root is its last use.
    fn call(
        &self,
        b: &mut Builder,
        function: FunctionId,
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
        let tested = self.tags.borrow().tests.get(&condition).copied();
        let otherwise = tested.and_then(|(cell, tag)| {
            let family = self.families.find(cell)?;
            Some((cell, self.shapes.codes.other(family, tag)?))
        });
        let mut fresh = b.if_(
            self.value(condition),
            &classes,
            |b| self.region_knowing(b, arms[0], tested),
            |b| self.region_knowing(b, arms[1], otherwise),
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

    /// What converting `value` to the class of `result` legalizes to.
    fn converted(&self, b: &mut Builder, value: ValueId, result: ValueId) -> ValueId {
        let class = self.source.class(result);
        if let Some(&Known::Object(data)) = self.constants.get(&result) {
            return Library::constant_handle(b, data);
        }
        match (self.source.class(value), class) {
            // A natural proven to fit is an immediate: its number,
            // without asking whether it is an object.
            (Class::Natural, _)
                if self.source.fitted.contains(&result)
                    && always_small(class, self.word_bits()) =>
            {
                let number = natural::unwrapped(b, self.value(value));
                b.fit_word(class, number)
            }
            _ if self.source.fitted.contains(&result) => b.fit_word(class, self.value(value)),
            (Class::Natural, Class::Natural) | (Class::Cell(_), Class::Cell(_)) => {
                self.value(value)
            }
            // A number narrower than half a word is an immediate.
            (from, Class::Natural) if always_small(from, self.word_bits()) => {
                let number = word(b, self.value(value));
                Library::small_word(b, number)
            }
            (_, Class::Natural) => {
                let number = word(b, self.value(value));
                let from = self.library.require(Helper::FromWord);
                self.library.promoted(b, from, number)
            }
            (Class::Natural, _) => {
                let helper = self.library.require(Helper::ToWord);
                let word = self.library.narrowed(b, helper, self.value(value));
                if class == Class::Word {
                    word
                } else {
                    b.convert(class, word)
                }
            }
            _ => b.convert(class, self.value(value)),
        }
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
            Op::Frame { bytes, align } => {
                self.record(b, Storage::Frame);
                b.frame(bytes, align)
            }
            Op::Select {
                condition,
                then,
                otherwise,
            } => b.select_at(
                representation(self.source.class(results[0])),
                v(condition),
                v(then),
                v(otherwise),
            ),
            Op::Cell { tag, fields, shape }
                if let Some(site) = self.reuse.built.get(&results[0]) =>
            {
                self.record(b, Storage::ReuseCell);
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
            Op::CellTag { cell } => self.cell_tag(b, cell, results[0]),
            Op::CellField { cell, index, shape } => {
                self.fields
                    .borrow_mut()
                    .insert(results[0], Field { cell, shape, index });
                self.cell_field(b, results[0], cell, shape, index)
            }
            Op::BufferEmpty { shape } => self.shapes.empty(b, shape),
            Op::Known(id) => self.shapes.statics.address(b, id),
            Op::BufferRepeat { operands, shape } => {
                self.record(b, Storage::Repeat);
                let operands = self.source.values(operands);
                let count = word(b, v(operands[0]));
                let fields: Vec<_> = operands[1..].iter().map(|&field| v(field)).collect();
                let zero = operands[1..]
                    .iter()
                    .all(|&field| self.source.constant_value(field) == Some(0));
                self.repeat(b, results[0], count, &fields, zero, shape)
            }
            Op::BufferRoom { count, shape } => self.empty_buffer(b, results[0], count, shape),
            Op::BufferAt {
                buffer,
                start,
                shape,
            } => {
                let start = word(b, v(start));
                self.list_form(buffer).read(
                    b,
                    v(buffer),
                    self.shapes.packed(shape),
                    start,
                    self.shapes.header.word_bits(),
                )
            }
            Op::BufferDifference { operands, shape } => {
                let o: Vec<_> = self
                    .source
                    .values(operands)
                    .iter()
                    .map(|&old| v(old))
                    .collect();
                let runs = [0, 3].map(|at| BufferPosition::new(o[at], word(b, o[at + 1])));
                let typed = self.source.values(operands);
                let runs = [
                    (runs[0], self.list_form(typed[0])),
                    (runs[1], self.list_form(typed[3])),
                ];
                let [left, right] = [o[2], o[5]].map(|len| word(b, len));
                let shorter = b.compare(Relation::Less, left, right);
                let shorter = b.convert(Class::fixed(1), shorter);
                let count = b.select(shorter, left, right);
                self.difference(b, runs, count, shape)
            }
            // What it holds is released after it, as after any last use.
            Op::Keep { .. } => return Vec::new(),
            Op::Claim { value } => {
                self.retained(b, self.source.class(value), value);
                return Vec::new();
            }
            Op::Release { value } => {
                if self.reserved.transferred.take() != Some(value) {
                    self.release_value(b, value);
                }
                return Vec::new();
            }
            Op::BufferPush { operands, shape } => {
                let operands = self.source.values(operands);
                let old = BufferSlice::read(operands);
                let buffer = v(old.buffer);
                let (start, len) = (word(b, v(old.start)), word(b, v(old.len)));
                let claimed: Vec<_> = operands[old.operands().len()..]
                    .iter()
                    .map(|&old| v(old))
                    .collect();
                if self.reserved.written.contains(&results[0]) || self.reserved.front(results[0]) {
                    let sequence = BufferSlice::new(buffer, start, len);
                    return self.write_reserved(
                        b,
                        sequence,
                        End::Front,
                        (shape, self.list_form(operands[0])),
                        &claimed,
                    );
                }
                let element = self.element(operands[0], shape);
                let batch = self.reserved.batches.get(&results[0]);
                if batch.is_some() || self.starts_empty(b, operands[0], len) {
                    let sequence = BufferSlice::new(buffer, start, len);
                    let count = u64::from(batch.copied().unwrap_or(1));
                    let count = b.constant(Class::Word, count);
                    self.record_change(b, Storage::Reserve, operands[0]);
                    let [room, front] =
                        self.reserve(b, operands[0], element, sequence, count, End::Front);
                    return self.write_reserved(
                        b,
                        BufferSlice::new(room, front, len),
                        End::Front,
                        (shape, self.list_form(operands[0])),
                        &claimed,
                    );
                }
                let ownership = self.grown(b, results[0], operands[0]);
                let sequence = BufferSlice::new(buffer, start, len);
                return self
                    .push(b, sequence, ownership, element, &claimed)
                    .to_vec();
            }
            Op::BufferAppend { operands, shape } => {
                let operands = self.source.values(operands);
                let old = BufferSlice::read(operands);
                let buffer = v(old.buffer);
                let (start, len) = (word(b, v(old.start)), word(b, v(old.len)));
                let claimed: Vec<_> = operands[old.operands().len()..]
                    .iter()
                    .map(|&old| v(old))
                    .collect();
                if let Some(&count) = self.reserved.batches.get(&results[0]) {
                    let sequence = BufferSlice::new(buffer, start, len);
                    let element = self.element(old.buffer, shape);
                    let count = b.constant(Class::Word, u64::from(count));
                    self.record_change(b, Storage::Reserve, operands[0]);
                    let [room, front] =
                        self.reserve(b, operands[0], element, sequence, count, End::Back);
                    return self.write_reserved(
                        b,
                        BufferSlice::new(room, front, len),
                        End::Back,
                        (shape, self.list_form(old.buffer)),
                        &claimed,
                    );
                }
                if self.reserved.written.contains(&results[0]) {
                    let sequence = BufferSlice::new(buffer, start, len);
                    return self.write_reserved(
                        b,
                        sequence,
                        End::Back,
                        (shape, self.list_form(operands[0])),
                        &claimed,
                    );
                }
                let ownership = self.grown(b, results[0], operands[0]);
                let sequence = BufferSlice::new(buffer, start, len);
                let element = self.element(operands[0], shape);
                return self
                    .append(b, sequence, ownership, element, &claimed)
                    .to_vec();
            }
            Op::BufferReplace { operands, shape } => {
                return self.replace(b, operands, shape, results[0]).to_vec();
            }
            Op::BufferMove { operands, shape } => {
                let operands = self.source.values(operands);
                self.record_change(b, Storage::Move, operands[0]);
                let buffer = v(operands[0]);
                let [start, len, from, count, to] =
                    [1, 2, 3, 4, 5].map(|at| word(b, v(operands[at])));
                return self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .move_within(
                        b,
                        self.element(operands[0], shape),
                        BufferSlice::new(buffer, start, len),
                        BufferMove::new(from, count, to),
                    )
                    .to_vec();
            }
            Op::BufferReserve { operands, shape } => {
                let operands = self.source.values(operands);
                self.record_change(b, Storage::Reserve, operands[0]);
                let buffer = v(operands[0]);
                let [start, len, count] = [1, 2, 3].map(|at| word(b, v(operands[at])));
                let element = self.element(operands[0], shape);
                let sequence = BufferSlice::new(buffer, start, len);
                return self
                    .reserve(b, operands[0], element, sequence, count, End::Back)
                    .to_vec();
            }
            Op::BufferPrepend { operands, shape } => {
                let operands = self.source.values(operands);
                self.record_change(b, Storage::Join, operands[0]);
                let [buffer, from] = [v(operands[0]), v(operands[3])];
                let [start, len, from_start, count] =
                    [1, 2, 4, 5].map(|at| word(b, v(operands[at])));
                let onto = BufferSlice::new(buffer, start, len);
                let reversed = BufferSlice::new(from, from_start, count);
                if operands[0] == operands[3] {
                    let element = self.element(operands[0], shape);
                    return self.prepend_own(b, element, onto, reversed).to_vec();
                }
                return self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .prepend(b, self.element(operands[0], shape), onto, reversed)
                    .to_vec();
            }
            Op::BufferConcat {
                operands,
                shape,
                format,
                ..
            } => {
                self.record(b, Storage::Concat);
                return vec![self.concat(b, operands, shape, format.dynamic(), results[0])];
            }
            Op::BufferExtend { operands, shape } => {
                let operands = self.source.values(operands);
                self.record_change(b, Storage::Join, operands[0]);
                let [first, then] = [v(operands[0]), v(operands[3])];
                let [first_start, first_len, then_start, then_len] =
                    [1, 2, 4, 5].map(|at| word(b, v(operands[at])));
                return self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .extend(
                        b,
                        self.element(operands[0], shape),
                        BufferSlice::new(first, first_start, first_len),
                        BufferSlice::new(then, then_start, then_len),
                        self.join_buffer(operands, shape),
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
                (BufferPosition::new(v(buffer), v(start)), buffer),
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
                Binary::Mul => self.library.product(b, v(left), v(right)),
                Binary::ShiftUp | Binary::ShiftDown => {
                    let function = self.library.require(Helper::arithmetic(op));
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
                    let shifts = self.library.divides_by_shifting();
                    let helper = helper_for(op, right, &self.divisors, shifts);
                    let function = self.library.require(helper);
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
                        let long = match places(self.divisors.get(&right)) {
                            Some(by) if helper == Helper::ShiftDown => {
                                let by = b.constant(Class::Word, u64::from(by));
                                Library::small_word(b, by)
                            }
                            _ => divisor,
                        };
                        let called = natural::CalledDivision {
                            helper: function,
                            by: long,
                        };
                        self.library.by_word(b, op, called, v(left), divisor, small)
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
            Op::Truncate { format, value } => b.truncate_at(classes()[0], format, v(value)),
            Op::Block { block, operands } => {
                let operands: Vec<_> = self
                    .source
                    .values(operands)
                    .iter()
                    .map(|&old| v(old))
                    .collect();
                match b.block(block, &operands) {
                    Some(index) => index,
                    None => return Vec::new(),
                }
            }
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
            ),
            Op::Compare {
                relation,
                left,
                right,
            } => self.compare(b, relation, left, right),
            Op::Convert { value } => self.converted(b, value, results[0]),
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
                ..
            } => {
                if let [result] = results
                    && self.byte_borrows.contains(*result)
                {
                    let data = v(self.source.values(operands)[0]);
                    return vec![super::super::data_layout::ByteView::slice_base(b, data)];
                }
                return self.call(b, function, self.source.values(operands), results);
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                return self.branch(b, condition, [then_region, else_region], results);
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
                let roots = self.source.values(initial_roots);
                let initial = self.owned_on_entry(roots, b, body, initial);
                let initial = self.reserved_on_entry(roots, b, body, initial);
                return b.loop_(&initial, &classes(), |b, params| {
                    self.region(b, body, params);
                });
            }
        };
        vec![one]
    }
}
