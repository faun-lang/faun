//! Target-sized representation and reference counts for managed values.
//!
//! Where each claim is taken and given up is decided first, by
//! [`super::claims`], which writes every one into the program as an
//! instruction; here each [`Op::Claim`] and [`Op::Release`] becomes the
//! count it asks for, and nothing decides a claim of its own.
//!
//! A replacement asks whether anything else holds its buffer, unless
//! [`super::uniqueness`] knows nothing does: then it writes where the
//! element lies. A loop rewriting a buffer every time round makes the one it
//! is passed nothing else's once, on entry, so that each replacement in it
//! is one of those.

mod rewrite;
use rewrite::Pass;

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
};

use num_bigint::BigUint;

use super::cell::{self, Library as CellLibrary};
use super::natural::{self, Config, Helper, Inline, Library, Needs};
use super::ownership::{self, managed};
use super::packing::{Packed, Unit};
use super::region::{self, Chunks, Plan};
use super::reuse::Reuse;
use super::sequence::{self, Growth, Library as SequenceLibrary};
use super::word_comparisons::{Word, word_values};
use super::{
    Binary, Builder, Class, DataId, Exit, Offset, Op, Origin, Program, RegionId, ShapeId,
    Terminator, ValueId, Width, validate_between_passes,
};

/// Rebuild a validated program with naturals represented by immutable objects.
///
/// Existing data, globals, names and function IDs are preserved, including
/// external declarations.
/// Runtime helpers are appended and are not passed through ownership placement.
/// Programs needing no representation change take an unchanged clone fast path.
///
/// Serialized headers bind the output to a little-endian layout at
/// `config.word_bits`. Re-legalization, target acceptance and interpretation
/// check this obligation. Relative size checks do not prove complete target
/// image/pool/frame placement.
///
/// # Errors
/// Rejects invalid IR, unsupported host/address conversions, fixed widths
/// wider than the word, invalid runtime configuration, and constants
/// exceeding the layout. A fixed width wider than the word is held as words,
/// which [`crate::ir::split`] makes it before this runs.
pub fn legalize(source: &Program, config: Config) -> Result<Program, String> {
    validate_between_passes(source)?;
    let placed = super::claims::elide(
        &super::claims::place(source, config.word_bits, config.heap),
        config.word_bits,
    );
    validate_between_passes(&placed).map_err(|error| format!("after placing claims: {error}"))?;
    let source = &placed;
    if !matches!(config.word_bits, 16 | 32 | 64) {
        return Err("natural representation needs a 16, 32, or 64 bit word".into());
    }
    source.check_layout(config.layout())?;
    let divisors = word_values(source, config.word_bits);
    let needs = inspect(source, config, &divisors)?;
    let has_naturals = has_class(source, Class::Natural);
    let has_cells = has_class(source, Class::Cell) || has_class(source, Class::Buffer);
    if !has_naturals && !has_cells {
        return Ok(source.clone());
    }

    let mut output = skeleton(source);
    output.runtime_cells |= has_cells;
    output.runtime_naturals |= has_naturals;
    let cells = CellPlan::of(source, config);
    let library = natural::append(&mut output, config, needs, cells.size_word())?;
    let planned = cells.lay_out(source, &mut output, config.word_bits)?;
    let pass = prepare_pass(source, &mut output, config, library, divisors, planned)?;
    pass.define_bodies(&mut output);
    validate_between_passes(&output)
        .map_err(|error| format!("after natural legalization: {error}"))?;
    Ok(output)
}

/// Lay out the managed shapes and build the ownership and region plans
/// before rewriting any function bodies.
fn prepare_pass<'a>(
    source: &'a Program,
    output: &mut Program,
    config: Config,
    library: Library,
    divisors: BTreeMap<ValueId, Word>,
    Planned {
        shapes,
        plan,
        owned,
    }: Planned,
) -> Result<Pass<'a>, String> {
    let remaining = plan.remaining_claims(source, &shapes.packed);
    let ManagedRuntime { cells, sequences } = managed_runtime(
        output,
        source,
        &library,
        config,
        &shapes,
        remaining.as_deref(),
    );
    let constants = constants(source, output, config)?;
    let chunks = (!plan.constructors.is_empty())
        .then(|| Chunks::append(output, &library, &plan, config.word_bits));
    let reserved = super::reserved::reserved(source, &|shape| shapes.plain(shape));
    Ok(Pass {
        unique: super::uniqueness::unique(source, &owned, &|shape| shapes.plain(shape)),
        reuse: reuse(source, &library, &shapes, &plan),
        blocks: RefCell::default(),
        read_room: input_storage(source, output, config, &shapes),
        fixed_claims: remaining.is_some(),
        checked_words: super::bounds::CheckedWords::of(source, config.word_bits),
        plan,
        chunks,
        constructing: Cell::new(false),
        nullable_builder: Cell::new(false),
        root_heads: RefCell::default(),
        merging: RefCell::default(),
        owned,
        fields: RefCell::default(),
        source,
        library,
        cells,
        shapes,
        word_bytes: u64::from(config.word_bits / 8),
        sequences,
        constants,
        divisors,
        values: vec![Cell::new(None); source.values_count()],
        reserved,
    })
}

/// Which cells are built in the blocks of ones given up. A target counting
/// claims by calls is short of room for code, and to free a block and ask
/// for another is two calls.
fn reuse(source: &Program, library: &Library, shapes: &Shapes, plan: &Plan) -> Reuse {
    if library.counting.is_none() {
        return Reuse::default();
    }
    let reuse = Reuse::of(
        source,
        &|given, built| shapes.words(given) == shapes.words(built),
        &|function| plan.constructors.contains(&function),
    );
    for &(region, at) in reuse.kept.keys() {
        let released = source.walk(region).nth(at).map(|(op, _)| *op);
        assert!(
            !matches!(released, Some(Op::Release { value }) if plan.roots.contains(&value)),
            "a region root's block is its chunk's, but a cell is built in it"
        );
    }
    reuse
}

/// Which values are buffers laid out before the program runs: immortal, so a
/// claim to one counts nothing, and a use taking one need neither retain nor
/// later release it. A table read in a loop is not counted every time round.
pub(super) fn immortal(source: &Program) -> Vec<bool> {
    let mut immortal = vec![false; source.values_count()];
    for body in source.functions().iter().filter_map(super::Function::body) {
        for (op, results) in source.walk_within(body) {
            if matches!(op, Op::BufferEmpty { .. } | Op::Known(_)) {
                immortal[results[0].index()] = true;
            }
        }
    }
    immortal
}

/// Counts whose reservations fit the shared buffer. Keep the data last so
/// its unused payload is supplied by the loader.
struct InputStorage {
    capacity: u64,
    data: DataId,
    bounds: BTreeMap<ValueId, u64>,
}

fn input_storage(
    source: &Program,
    output: &mut Program,
    config: Config,
    shapes: &Shapes,
) -> Option<InputStorage> {
    if !config.heap.is_requested() || config.word_bits != 64 {
        return None;
    }
    let mut bounds = BTreeMap::new();
    for op in &source.ops {
        if let Op::BufferRoom { count, shape } = *op
            && shapes.packed(shape).size == 1
        {
            // Machine IR can pass values between classes of the same width.
            // Reserve for that entire width unless the producer is a literal.
            let bits = source.class(count).width().unwrap_or(64);
            bounds.insert(
                count,
                u64::MAX.checked_shr(u32::from(64 - bits)).unwrap_or(0),
            );
        }
    }
    if bounds.is_empty() {
        return None;
    }
    for body in source.functions().iter().filter_map(super::Function::body) {
        for (op, results) in source.walk_within(body) {
            if let Op::Constant { value } = *op
                && let Some(bound) = bounds.get_mut(&results[0])
            {
                *bound = value;
            }
        }
    }
    bounds.retain(|_, size| (1..=65536).contains(size));
    let capacity = *bounds.values().max()?;
    Some(InputStorage {
        capacity,
        data: sequence::input_storage(output, capacity),
        bounds,
    })
}

struct ManagedRuntime {
    cells: Option<CellLibrary>,
    sequences: Option<SequenceLibrary>,
}

/// The cell and sequence routines a program needs, beside its naturals'.
/// A program holding buffers has cells' too, since a buffer may hold one.
fn managed_runtime(
    output: &mut Program,
    source: &Program,
    library: &Library,
    config: Config,
    shapes: &Shapes,
    remaining: Option<&[(u64, u64)]>,
) -> ManagedRuntime {
    let has_buffers = has_class(source, Class::Buffer);
    let has_cells = has_class(source, Class::Cell) || has_buffers;
    let buffers = has_buffers.then(|| sequence::declare(output));
    let held = super::packing::HeldKinds::of(&shapes.packed);
    let held = if has_buffers {
        held
    } else {
        held.without_buffers()
    };
    let release = shapes.cell_release(remaining);
    let cells =
        has_cells.then(|| cell::append(output, library, buffers, config.word_bits, held, release));
    let sequences = buffers.zip(cells).map(|(release, cells)| {
        sequence::append(
            output,
            release,
            library,
            cells,
            held,
            growths(
                source,
                if config.join_routines {
                    JoinRoutines::Include
                } else {
                    JoinRoutines::Omit
                },
            )
            .into_iter()
            .map(|(growth, shape)| {
                (
                    growth,
                    shapes.packed[shape.index()].clone(),
                    shapes.descriptors[shape.index()],
                )
            })
            .collect(),
            config,
        )
    });
    ManagedRuntime { cells, sequences }
}

/// Whether any value or signature in `source` is held at `class`.
fn has_class(source: &Program, class: Class) -> bool {
    source.classes.as_slice().contains(&class) || source.signature.contains(&class)
}

fn skeleton(source: &Program) -> Program {
    let mut declared = super::rewrite::Declarations::of(source);
    for class in &mut declared.signature {
        *class = representation(*class);
    }
    super::rewrite::skeleton(source, declared)
}

/// An empty buffer of elements of `packed`, as the data holds it.
fn empty(packed: &Packed, word_bits: u16) -> Vec<u8> {
    let word = usize::from(word_bits / 8);
    sequence::Header::of(packed)
        .known(0, word_bits)
        .iter()
        .flat_map(|value: &u64| value.to_le_bytes()[..word].to_vec())
        .collect()
}

/// A count as a word, however narrow it was held.
fn word(b: &mut Builder, value: ValueId) -> ValueId {
    if b.class(value) == Class::Word {
        value
    } else {
        b.convert(Class::Word, value)
    }
}

#[derive(Clone, Copy)]
enum JoinRoutines {
    Include,
    Omit,
}

/// Each way a program grows a sequence, and the shape of its elements, each
/// once. A join can be emitted as its own routine.
fn growths(source: &Program, joins: JoinRoutines) -> BTreeSet<(Growth, ShapeId)> {
    shapes_of(source, |op| match op {
        Op::BufferPush { shape, .. } => Some((Growth::Push, shape)),
        Op::BufferPrepend { shape, .. } => Some((Growth::Prepend, shape)),
        Op::BufferExtend { shape, .. } if matches!(joins, JoinRoutines::Include) => {
            Some((Growth::Join, shape))
        }
        Op::BufferAppend { shape, .. } | Op::BufferExtend { shape, .. } => {
            Some((Growth::Extend, shape))
        }
        Op::BufferReplace { shape, .. } | Op::BufferMove { shape, .. } => {
            Some((Growth::Replace, shape))
        }
        _ => None,
    })
}

/// What `select` says of each instruction a program holds, each once.
fn shapes_of<T: Ord>(source: &Program, select: impl Fn(Op) -> Option<T>) -> BTreeSet<T> {
    source
        .functions()
        .iter()
        .filter_map(super::Function::body)
        .flat_map(|body| source.walk_within(body))
        .filter_map(|(op, _)| select(*op))
        .collect()
}

/// An empty buffer of each shape a program makes one of, in the output's
/// data.
fn empties(
    source: &Program,
    output: &mut Program,
    packed: &[Packed],
    word_bits: u16,
) -> Vec<Option<DataId>> {
    let empty_shapes = shapes_of(source, |op| match op {
        Op::BufferEmpty { shape } => Some(shape),
        _ => None,
    });
    (0..packed.len())
        .map(|at| {
            empty_shapes
                .contains(&ShapeId::at(at))
                .then(|| output.intern(&empty(&packed[at], word_bits)))
        })
        .collect()
}

/// Every shape a program holds laid out.
pub(super) fn packed(source: &Program, word_bits: u16) -> Vec<Packed> {
    // Small numbers are packed by their bits only in the elements of a
    // sequence the program builds as it runs, where room is what every
    // copy moves; a cell, or a table laid out in the image, keeps each
    // in bytes of its own, read with nothing to undo.
    let built = shapes_of(source, |op| match op {
        Op::BufferPush { shape, .. }
        | Op::BufferAppend { shape, .. }
        | Op::BufferPrepend { shape, .. }
        | Op::BufferExtend { shape, .. }
        | Op::BufferReplace { shape, .. }
        | Op::BufferMove { shape, .. }
        | Op::BufferRoom { shape, .. } => Some(shape),
        _ => None,
    });
    source
        .shape_ids()
        .map(|shape| {
            let classes = source.shaped(shape);
            if built.contains(&shape) {
                Packed::of(classes, word_bits)
            } else {
                Packed::plain(classes, word_bits)
            }
        })
        .collect()
}

/// The descriptors of the shapes cells are built of, for a cell to name
/// its own by how far in it lies.
struct CellDescriptors {
    bytes: Vec<u8>,
    distances: Vec<u64>,
}

impl CellDescriptors {
    /// `built` is the shapes of the cells a release can free.
    fn of(built: BTreeSet<ShapeId>, packed: &[Packed], word_bits: u16) -> Self {
        let mut bytes = vec![0; usize::from(word_bits / 8)];
        let mut distances = vec![0; packed.len()];
        for shape in built {
            if let Some(descriptor) = packed[shape.index()].descriptor(word_bits) {
                distances[shape.index()] = size64(bytes.len());
                bytes.extend(descriptor);
            }
        }
        Self { bytes, distances }
    }
}

/// What is decided of a program's cells before any routine is written,
/// since the allocator's depend on the header.
struct CellPlan {
    packed: Vec<Packed>,
    owned: Vec<Vec<bool>>,
    plan: Plan,
    described: CellDescriptors,
    header: cell::Header,
    /// Whether any cell is built with a count, in a block of the heap.
    counted: bool,
}

impl CellPlan {
    fn of(source: &Program, config: Config) -> Self {
        let packed = packed(source, config.word_bits);
        let owned = ownership::owned_parameters(source);
        let candidates = region::Candidates {
            packed: &packed,
            owned: &owned,
            allowed: None,
        };
        let plan = Plan::for_heap(source, candidates, config.word_bits, config.heap);
        let counted: BTreeSet<ShapeId> = plan.counted_shapes(source).collect();
        let fields = counted.iter().map(|shape| packed[shape.index()].size).max();
        let described = CellDescriptors::of(counted.clone(), &packed, config.word_bits);
        let greatest_tag = shapes_of(source, |op| match op {
            Op::Cell { tag, .. } => Some(tag),
            _ => None,
        })
        .into_iter()
        .chain(source.known.pool.iter().filter_map(|known| known.tag))
        .max();
        let needs = cell::Needs {
            fields: fields.unwrap_or(0),
            greatest_tag: u64::from(greatest_tag.unwrap_or(0)),
            greatest_distance: described.distances.iter().copied().max().unwrap_or(0),
            nested: counted
                .iter()
                .any(|&shape| source.shaped(shape).contains(&Class::Cell)),
            region_nodes: plan.has_headed_nodes(),
        };
        Self {
            packed,
            owned,
            plan,
            header: cell::Header::of(config.word_bits, needs),
            described,
            counted: fields.is_some(),
        }
    }

    /// The shapes laid out in `output`, with the plan they follow.
    fn lay_out(
        self,
        source: &Program,
        output: &mut Program,
        word_bits: u16,
    ) -> Result<Planned, String> {
        let Self {
            packed,
            plan,
            owned,
            described,
            header,
            ..
        } = self;
        plan.assert_uncounted(source);
        let cells = Cells { described, header };
        Ok(Planned {
            shapes: Shapes::of(source, output, word_bits, packed, cells)?,
            plan,
            owned,
        })
    }

    /// How the allocator reads word 0 of a block in use: as a size alone
    /// where no block is a cell's.
    const fn size_word(&self) -> natural::SizeWord {
        if self.counted {
            self.header.size_word()
        } else {
            natural::SizeWord::Whole
        }
    }
}

struct Planned {
    shapes: Shapes,
    plan: Plan,
    owned: Vec<Vec<bool>>,
}

struct Cells {
    described: CellDescriptors,
    header: cell::Header,
}

/// Every shape a program holds laid out, and the descriptor of each whose
/// leaves hold a claim, in the data.
struct Shapes {
    word_bytes: u64,
    packed: Vec<Packed>,
    descriptors: Vec<Option<DataId>>,
    header: cell::Header,
    /// The descriptor of every shape a cell is built of, end to end, after
    /// a word no cell's distance names: none where no cell built holds a
    /// claim.
    cell_descriptors: Option<DataId>,
    /// How far into them each shape's lies, or zero.
    descriptor_distances: Vec<u64>,
    /// An empty buffer of each shape a program makes one of, in the data:
    /// immortal, so nothing ever writes it or frees it, and whatever is
    /// first put in it makes a buffer of its own.
    empties: Vec<Option<DataId>>,
    /// The one cell of each constructor the program makes with no fields,
    /// by its tag, laid out.
    bare: BTreeMap<u32, DataId>,
    /// Every object known whole before the program runs, laid out.
    statics: super::statics::Statics,
}

impl Shapes {
    /// How the generic release finds the claims a cell holds, where every
    /// cell the program allocates holds `remaining` or each its own.
    const fn cell_release<'a>(&self, remaining: Option<&'a [(u64, u64)]>) -> cell::Release<'a> {
        let header = self.header;
        match (remaining, self.cell_descriptors) {
            (Some(fields), _) => cell::Release::Fixed(cell::Fixed { header, fields }),
            (None, Some(data)) => cell::Release::Described(cell::Descriptors { header, data }),
            (None, None) => cell::Release::Fixed(cell::Fixed {
                header,
                fields: &[],
            }),
        }
    }

    fn of(
        source: &Program,
        output: &mut Program,
        word_bits: u16,
        packed: Vec<Packed>,
        Cells { described, header }: Cells,
    ) -> Result<Self, String> {
        // What any object holds lies past a header of six words at most,
        // and what a target reaches from an address is an `i32` away.
        let most_header = 6 * u64::from(word_bits / 8);
        if packed
            .iter()
            .any(|packed| i32::try_from(packed.size + most_header).is_err())
        {
            return Err("an object's fields do not fit the target".into());
        }
        let descriptors = packed
            .iter()
            .map(|packed| {
                packed
                    .buffer_descriptor(word_bits)
                    .map(|bytes: Vec<u8>| output.intern(&bytes))
            })
            .collect();
        let empties = empties(source, output, &packed, word_bits);
        let CellDescriptors { bytes, distances } = described;
        let cell_descriptors = distances
            .iter()
            .any(|&distance| distance != 0)
            .then(|| output.intern(&bytes));
        let bare = bare(source, output, header);
        let statics = super::statics::Statics::lay_out(source, output, &packed, header)?;
        Ok(Self {
            word_bytes: u64::from(word_bits / 8),
            packed,
            descriptors,
            header,
            cell_descriptors,
            descriptor_distances: distances,
            empties,
            bare,
            statics,
        })
    }

    /// Where the empty buffer of `shape` lies.
    fn empty(&self, b: &mut Builder, shape: ShapeId) -> ValueId {
        let data = self.empties[shape.index()]
            .expect("the program must have an empty buffer for this shape");
        b.address_of(data)
    }

    fn plain(&self, shape: ShapeId) -> bool {
        self.packed(shape).managed().next().is_none()
    }

    fn packed(&self, shape: ShapeId) -> &Packed {
        &self.packed[shape.index()]
    }

    /// How many words the fields of a cell of `shape` take.
    fn words(&self, shape: ShapeId) -> u64 {
        self.packed(shape).size.div_ceil(self.word_bytes)
    }
}

/// The one cell of each constructor the program makes with no fields,
/// laid out in the data, by its tag.
fn bare(source: &Program, output: &mut Program, header: cell::Header) -> BTreeMap<u32, DataId> {
    shapes_of(source, |op| match op {
        Op::Cell { tag, fields, .. } if fields.is_empty() => Some(tag),
        _ => None,
    })
    .into_iter()
    .map(|tag| (tag, output.intern(&header.known(tag))))
    .collect()
}

fn size64(bytes: usize) -> u64 {
    u64::try_from(bytes).expect("a size fits 64 bits")
}

const fn representation(class: Class) -> Class {
    if matches!(class, Class::Cell | Class::Buffer | Class::Natural) {
        Class::Address
    } else {
        class
    }
}

fn check_classes(source: &Program) -> Result<(), String> {
    for class in source.classes.iter().chain(&source.signature) {
        if let Some(bits) = class.width()
            && bits > 64
        {
            return Err(format!("a {bits}-bit number has no machine representation"));
        }
    }
    for function in source.functions().iter().filter(|f| f.external().is_some()) {
        for &class in source
            .signature(function.params)
            .iter()
            .chain(source.signature(function.returns.classes()))
        {
            match class {
                Class::Cell | Class::Buffer => {
                    return Err("host signatures containing cells have no aggregate ABI".into());
                }
                Class::Natural => {
                    return Err("host signatures containing naturals have no bigint ABI".into());
                }
                _ => {}
            }
        }
    }
    Ok(())
}

struct ConstantFactor {
    other: ValueId,
    factor: u64,
}

/// The helper a natural operation calls: one dividing by a word where the
/// divisor is known to be one.
/// The factor of a product known before the program runs, and the other,
/// where one of the two is a word-sized constant.
fn constant_factor(
    divisors: &BTreeMap<ValueId, Word>,
    left: ValueId,
    right: ValueId,
) -> Option<ConstantFactor> {
    match (divisors.get(&left), divisors.get(&right)) {
        (_, Some(&Word::Constant(factor))) => Some(ConstantFactor {
            other: left,
            factor,
        }),
        (Some(&Word::Constant(factor)), _) => Some(ConstantFactor {
            other: right,
            factor,
        }),
        _ => None,
    }
}

fn helper_for(op: Binary, right: ValueId, divisors: &BTreeMap<ValueId, Word>) -> Helper {
    match op {
        Binary::Div if divisors.contains_key(&right) => Helper::DivWord,
        Binary::Mod if divisors.contains_key(&right) => Helper::ModWord,
        _ => Helper::arithmetic(op),
    }
}

fn inspect(
    source: &Program,
    config: Config,
    divisors: &BTreeMap<ValueId, Word>,
) -> Result<Needs, String> {
    check_classes(source)?;
    let mut needs = Needs::default();
    if [Class::Cell, Class::Buffer]
        .iter()
        .any(|class| source.classes.as_slice().contains(class) || source.signature.contains(class))
    {
        needs.insert(Helper::Allocate);
    }
    for body in source.functions().iter().filter_map(super::Function::body) {
        for (op, results) in source.walk_within(body) {
            match *op {
                Op::Binary { op, left, right } if source.class(left) == Class::Natural => {
                    needs.insert(helper_for(op, right, divisors));
                    // A shift's distance may be a machine value, read as a
                    // natural to be passed in.
                    if matches!(op, Binary::ShiftUp | Binary::ShiftDown)
                        && source.class(right) != Class::Natural
                        && !always_small(source.class(right), config.word_bits)
                    {
                        needs.insert(Helper::FromWord);
                    }
                }
                Op::Compare { left, .. } if source.class(left) == Class::Natural => {
                    needs.insert(Helper::Compare);
                }
                Op::Convert { value } => {
                    let from = source.class(value);
                    let to = source.class(results[0]);
                    if let Some(helper) = conversion(from, to, config.word_bits)? {
                        needs.insert(helper);
                    }
                }
                Op::Store { value, .. } if managed(source.class(value)) => {
                    return Err(
                        "storing a managed value has no scalar memory representation".into(),
                    );
                }
                _ => {}
            }
        }
    }
    Ok(needs)
}

/// The helper converting a value of one class to another asks for, if any.
fn conversion(from: Class, to: Class, word_bits: u16) -> Result<Option<Helper>, String> {
    Ok(match (from, to) {
        (Class::Address, Class::Natural) | (Class::Natural, Class::Address) => {
            return Err("addresses cannot be reinterpreted as naturals or vice versa".into());
        }
        (Class::Natural, Class::Natural) => None,
        (Class::Natural, wide) | (wide, Class::Natural)
            if wide.width().is_some_and(|bits| bits > word_bits) =>
        {
            return Err(
                "a number wider than a word is converted to or from a natural by splitting".into(),
            );
        }
        (from, Class::Natural) if !always_small(from, word_bits) => Some(Helper::FromWord),
        (Class::Natural, _) => Some(Helper::ToWord),
        _ => None,
    })
}

/// Whether every number of `class` is below half a word, and so is held as
/// a natural without asking whether it is an object.
fn always_small(class: Class, word_bits: u16) -> bool {
    matches!(class, Class::Bounded(_)) && class.width().is_some_and(|bits| bits < word_bits)
}

/// How a natural constant is held: as an immediate where it is small, and
/// otherwise as an immortal object in the data.
#[derive(Clone, Copy)]
enum Known {
    Small(u64),
    Object(DataId),
}

#[expect(
    clippy::too_many_lines,
    reason = "the walk, the small numbers and the interned objects stay together"
)]
fn constants(
    source: &Program,
    output: &mut Program,
    config: Config,
) -> Result<BTreeMap<ValueId, Known>, String> {
    let mut interned = BTreeMap::new();
    let mut constants = BTreeMap::new();
    let mut pending: Vec<_> = source
        .functions()
        .iter()
        .filter_map(super::Function::body)
        .collect();
    while let Some(region) = pending.pop() {
        for (op, results) in source.walk(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                pending.extend([then_region, else_region]);
                continue;
            }
            if let Op::Loop { body, .. } = *op {
                pending.push(body);
                continue;
            }
            // Only what writes a value can be a number worth placing.
            let Some(magnitude) = results
                .first()
                .and_then(|&lowered| magnitude(source, *op, source.class(lowered)))
            else {
                continue;
            };
            let small = u64::try_from(&magnitude)
                .ok()
                .filter(|&n| n < natural::half(config.word_bits));
            let known = if let Some(n) = small {
                Known::Small(n)
            } else if let Some(&data) = interned.get(&magnitude) {
                Known::Object(data)
            } else {
                let data = natural::constant(output, config, &magnitude)?;
                interned.insert(magnitude, data);
                Known::Object(data)
            };
            constants.insert(results[0], known);
        }
    }
    Ok(constants)
}

fn magnitude(source: &Program, op: Op, class: Class) -> Option<BigUint> {
    match op {
        Op::Constant { value } if class == Class::Natural => Some(BigUint::from(value)),
        Op::NaturalConstant(data) => {
            let span = source.datum(data);
            let bytes = match span.origin {
                Origin::Data => source.data(),
                Origin::Globals => source.globals(),
            };
            let start = usize::try_from(span.start).expect("validated datum offset");
            let len = usize::try_from(span.len).expect("validated datum length");
            Some(BigUint::from_bytes_le(&bytes[start..start + len]))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source() -> Program {
        let (mut p, main) = Program::new("main");
        p.intern(b"unaligned data");
        p.global(&[1, 2, 3]);
        crate::programs::declare_write(&mut p);
        p.symbol("unused name");
        let identity = p.declare("identity", &[Class::Natural], &[Class::Natural]);
        p.define(identity, |b, args| b.ret(&[args[0]]));
        p.define(main, |b, _| {
            let value = b.constant(Class::Natural, 7);
            let value = b.call_one(identity, &[value]);
            let value = b.convert(Class::Word, value);
            b.ret(&[value]);
        });
        p.bind_layout(
            Config {
                word_bits: 64,
                heap: natural::Heap::Globals { bytes: 256 },
                inline_small: true,
                reference_counts: natural::ReferenceCounts::Calls,
                join_routines: false,
                digit_runs: false,
                size_classes: false,
                word_access: natural::WordAccess::Anywhere,
            }
            .layout(),
        )
        .unwrap();
        super::super::validate(&p).unwrap();
        p
    }

    #[test]
    fn copies_metadata_without_instruction_storage() {
        let p = source();
        let out = skeleton(&p);
        assert_eq!(out.layout, p.layout);
        assert_eq!(out.names, p.names);
        assert_eq!(out.symbols, p.symbols);
        assert_eq!(out.data, p.data);
        assert_eq!(out.globals, p.globals);
        assert_eq!(out.spans, p.spans);
        assert_eq!(
            out.functions
                .iter()
                .filter_map(super::super::Function::external)
                .collect::<Vec<_>>(),
            p.functions
                .iter()
                .filter_map(super::super::Function::external)
                .collect::<Vec<_>>()
        );
        assert_eq!(
            out.signature[..p.signature.len()],
            p.signature
                .iter()
                .copied()
                .map(representation)
                .collect::<Vec<_>>()
        );
        assert!(!p.ops.is_empty());
        assert!(!p.results.is_empty());
        assert_eq!(out.ops.capacity(), 0);
        assert_eq!(out.results.capacity(), 0);
        assert!(out.regions.iter().all(|r| r.ops.is_empty()));
    }

    #[test]
    fn rebuilds_signatures_without_renumbering_functions() {
        let p = source();
        let out = skeleton(&p);
        assert_eq!(out.functions.len(), p.functions.len());
        for (before, after) in p.functions.iter().zip(&out.functions) {
            assert_eq!(before.name, after.name);
            assert_eq!(
                p.signature(before.params)
                    .iter()
                    .copied()
                    .map(representation)
                    .collect::<Vec<_>>(),
                out.signature(after.params)
            );
            assert_eq!(
                p.signature(before.returns.classes())
                    .iter()
                    .copied()
                    .map(representation)
                    .collect::<Vec<_>>(),
                out.signature(after.returns.classes())
            );
        }
    }
}
