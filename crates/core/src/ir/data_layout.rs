//! Layout choices at source demand and after target fitting.
//! Physical layouts use the surviving instructions, including statics.

mod families;
mod list;
mod report;

pub use list::ListForm;
pub(super) use list::{CAPACITY, Header, element_at, stored_buffer_capacity};
mod switches;

pub use report::Report;
pub(super) use report::describe_values;
pub(super) use switches::PACKED_HEAP_GROUPS;
pub(super) use switches::TAG_IN_ADDRESS;

use std::collections::{BTreeMap, BTreeSet};

use super::cell;
use super::natural::{self, Config, Heap};
use super::packing::Packed;
use super::region::{self, Plan};
use super::{Class, FunctionId, Op, Program, ShapeId, TypeId};

/// The most leaves a product holds flat. Wider products remain cells to
/// bound copying and register pressure; targets with smaller calling
/// conventions pack the leaves at their boundaries.
///
/// A step of a machine emulator returning its state, its ports and what
/// happened is some twenty leaves: held flat, rather than as a cell made and
/// freed every step, it runs two and a half times as fast, and no benchmark
/// of `just bench` changes by an instruction or a byte.
pub(super) const FLAT_LEAVES: usize = 32;

/// The most leaves a sum holds by value, its tag among them. Every
/// constructor fills every slot, so a wide sum built on many paths costs
/// more code than its cell: from 18 leaves perft, gzip and png grow up to 1%
/// and run no faster. Below 12 a scanner's state of ten numbers is a cell
/// made every step, and runs up to twice as long. Leaves are the measure
/// on every target: counted in bytes or in the words a call carries, the
/// same sweep admitted the wide sums and scored worse.
pub(super) const TAGGED_LEAVES: usize = 12;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Storage {
    Undemanded,
    Erased,
    Scalar,
    Cell(TypeId),
    /// A product held as its leaves: a run in the leaf pool, never empty.
    Flat(barb::Range),
    /// A sequence: a buffer, where in it the sequence starts, and a length,
    /// as the list form says: a run in the leaf pool.
    Seq(barb::Range),
    /// A sum held as its tag and its slots: a run in the leaf pool, the tag
    /// first, then machine numbers, then each kind of managed leaf in turn.
    Tagged(barb::Range),
}

pub(super) const fn grouped_buffers(config: Config) -> bool {
    !switches::PACKED_HEAP_BUFFERS && switches::GROUPED_BUFFERS && compact_buffers(config)
}

const fn compact_buffers(config: Config) -> bool {
    if switches::PACKED_HEAP_BUFFERS {
        return packed_heap_buffers(config);
    }
    switches::COMPACT_BUFFERS
        && config.word_bits >= 32
        && config.heap.is_requested()
        && config.size_classes
        && matches!(config.word_access, natural::WordAccess::Anywhere)
}

pub(super) const fn packed_heap_buffers(config: Config) -> bool {
    switches::PACKED_HEAP_BUFFERS
        && config.word_bits == 64
        && matches!(config.heap, Heap::Mapped { .. })
        && config.size_classes
}

/// The requests that can reach the buffer allocator in this program.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum BufferRequests {
    None,
    OneSize(u64),
    Variable,
}

impl BufferRequests {
    fn of(source: &Program, packed: &[Packed], config: Config) -> Self {
        if !compact_buffers(config) {
            return Self::None;
        }
        let constants: BTreeMap<_, _> = source
            .functions()
            .iter()
            .filter_map(super::Function::body)
            .flat_map(|body| source.walk_within(body))
            .filter_map(|(op, results)| {
                let Op::Constant { value } = *op else {
                    return None;
                };
                Some((results[0], value))
            })
            .collect();
        let mut sizes = Self::sizes(source, packed, &constants, config);
        if let Some(first) = sizes.next() {
            if let Some(bytes) = first
                && sizes.all(|size| size == first)
            {
                return Self::OneSize(bytes);
            }
            return Self::Variable;
        }
        Self::None
    }

    fn sizes<'a>(
        source: &'a Program,
        packed: &'a [Packed],
        constants: &'a BTreeMap<super::ValueId, u64>,
        config: Config,
    ) -> impl Iterator<Item = Option<u64>> + 'a {
        let word = u64::from(config.word_bits / 8);
        let max = u64::MAX >> (64 - config.word_bits);
        source
            .functions()
            .iter()
            .filter_map(super::Function::body)
            .flat_map(|body| source.walk_within(body))
            .filter_map(move |(op, _)| {
                let (count, shape) = match *op {
                    Op::BufferRoom { count, shape } => (count, shape),
                    Op::BufferRepeat { operands, shape } => (source.values(operands)[0], shape),
                    Op::BufferMove { .. }
                    | Op::BufferReplace { .. }
                    | Op::BufferReserve { .. }
                    | Op::BufferPush { .. }
                    | Op::BufferAppend { .. }
                    | Op::BufferExtend { .. }
                    | Op::BufferPrepend { .. } => return Some(None),
                    _ => return None,
                };
                let bytes = constants.get(&count).and_then(|&count| {
                    let element = &packed[shape.index()];
                    let header = ListForm::Slice.header(element, true).bytes(word);
                    element.size.max(1).checked_mul(count)?.checked_add(header)
                });
                Some(bytes.filter(|&bytes| bytes <= max))
            })
    }

    pub(super) const fn compact(self) -> bool {
        !matches!(self, Self::None)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum CellForm {
    Counted,
    Static,
    Region,
    NullableRegion,
}

impl CellForm {
    pub(super) fn in_function(plan: &Plan, function: FunctionId) -> Self {
        if plan.nullable.builders.contains(&function) {
            Self::NullableRegion
        } else if plan.constructors.contains(&function) {
            Self::Region
        } else {
            Self::Counted
        }
    }

    pub(super) const fn constructor(self, fields: bool) -> Self {
        if !fields && !matches!(self, Self::NullableRegion) {
            Self::Static
        } else {
            self
        }
    }

    pub(super) const fn is_regional(self) -> bool {
        matches!(self, Self::Region | Self::NullableRegion)
    }
}

/// The plan for a heap that can grow, and an empty one for others. On
/// the 6502 a chunk would be a sixteenth of the machine.
pub(super) fn regions(
    program: &Program,
    candidates: region::Candidates<'_>,
    word_bits: u16,
    heap: Heap,
) -> Plan {
    if regions_unavailable(word_bits, heap).is_some() {
        Plan::default()
    } else {
        Plan::of(program, candidates)
    }
}

const fn regions_unavailable(word_bits: u16, heap: Heap) -> Option<Cause> {
    if !switches::REGIONS {
        Some(Cause::Disabled("REGIONS"))
    } else if !heap.is_requested() {
        Some(Cause::FixedHeap)
    } else if word_bits < 32 {
        Some(Cause::NarrowWord)
    } else {
        None
    }
}

/// Every shape a program holds laid out.
pub(super) fn packed(source: &Program, word_bits: u16) -> Vec<Packed> {
    pack_shapes(source, word_bits, None)
}

fn pack_shapes(
    source: &Program,
    word_bits: u16,
    mut choices: Option<&mut Vec<Packing>>,
) -> Vec<Packed> {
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
        | Op::BufferReserve { shape, .. }
        | Op::BufferRoom { shape, .. }
        | Op::BufferRepeat { shape, .. } => Some(shape),
        _ => None,
    });
    source
        .shape_ids()
        .map(|shape| {
            let classes = source.shaped(shape);
            let (packed, choice) = pack_shape(classes, word_bits, built.contains(&shape));
            if let Some(choices) = &mut choices {
                choices.push(choice);
            }
            packed
        })
        .collect()
}

fn pack_shape(classes: &[Class], word_bits: u16, written: bool) -> (Packed, Packing) {
    let eligible = if !switches::PACK_ELEMENTS {
        Err(Cause::Disabled("PACK_ELEMENTS"))
    } else if !written {
        Err(Cause::NoRuntimeWrites)
    } else {
        Ok(())
    };
    match eligible {
        Ok(()) => {
            let (packed, shrunk) = Packed::choose(classes, word_bits);
            let choice = if shrunk {
                Packing::Bits
            } else {
                Packing::Bytes(Cause::NoSavings)
            };
            (packed, choice)
        }
        Err(cause) => (Packed::plain(classes, word_bits), Packing::Bytes(cause)),
    }
}

/// The greatest tag of any cell a program builds or lays out.
fn greatest_tag(source: &Program) -> u64 {
    let built = shapes_of(source, |op| match op {
        Op::Cell { tag, .. } => Some(tag),
        _ => None,
    });
    let known = source.known.pool.iter().filter_map(|known| known.tag);
    u64::from(built.into_iter().chain(known).max().unwrap_or(0))
}

/// The bytes of each size of counted cell, where they are kept in runs:
/// where a cell's address holds its tag, so its header is its count alone,
/// and claims are counted in place.
fn run_sizes(
    header: cell::Header,
    config: Config,
    counted: &BTreeSet<ShapeId>,
    packed: &[Packed],
) -> Result<Vec<u64>, Cause> {
    if !switches::CELL_RUNS {
        return Err(Cause::Disabled("CELL_RUNS"));
    }
    if !header.is_in_address() {
        return Err(Cause::TagHasHeader);
    }
    if config.word_bits < 32 {
        return Err(Cause::NarrowWord);
    }
    if config.reference_counts != natural::ReferenceCounts::Inline {
        return Err(Cause::CountsByCall);
    }
    if counted.is_empty() {
        return Err(Cause::NoCountedCells);
    }
    let word = u64::from(config.word_bits / 8);
    let sizes: BTreeSet<u64> = counted
        .iter()
        .map(|shape| cell::Runs::cell_bytes(packed[shape.index()].size, word))
        .collect();
    Ok(sizes.into_iter().collect())
}

/// What is decided of a program's cells before any routine is written,
/// since the allocator's depend on the header.
pub(super) struct CellPlan {
    pub(super) buffers: BufferRequests,
    pub(super) packed: Vec<Packed>,
    pub(super) packing: Vec<Packing>,
    pub(super) owned: Vec<Vec<bool>>,
    pub(super) plan: Plan,
    pub(super) families: cell::Families,
    pub(super) tags: cell::HeaderChoice,
    pub(super) rejected_regions: Option<Cause>,
    /// Whether any cell is built with a count, in a block of the heap.
    pub(super) counted: bool,
    pub(super) codes: cell::Codes,
    /// The bytes of each size of counted cell, where the program keeps
    /// them in runs: where a cell's address holds its tag, so its header
    /// is its count alone, and claims are counted in place.
    pub(super) run_sizes: Result<Vec<u64>, Cause>,
}

impl CellPlan {
    pub(super) fn of(source: &Program, config: Config, reporting: bool) -> Self {
        let mut packing = Vec::new();
        let packed = pack_shapes(source, config.word_bits, reporting.then_some(&mut packing));
        let owned = super::contract::owned_parameters(source);
        let candidates = region::Candidates {
            packed: &packed,
            owned: &owned,
            allowed: None,
        };
        let plan = regions(source, candidates, config.word_bits, config.heap);
        let counted: BTreeSet<ShapeId> = plan.counted_shapes(source).collect();
        let fields = counted.iter().map(|shape| packed[shape.index()].size).max();
        let families = cell::Families::of(source, &|id| plan.constructors.contains(&id));
        let codes = cell::Codes::of(source, &families);
        let needs = cell_needs(
            source,
            &counted,
            &families,
            CellFields {
                bytes: fields.unwrap_or(0),
                headed_nodes: plan.has_headed_nodes(),
                flip: codes.flip,
            },
        );
        let tags = cell::Header::choose(config.word_bits, needs);
        let run_sizes = run_sizes(tags.header, config, &counted, &packed);
        Self {
            buffers: BufferRequests::of(source, &packed, config),
            packed,
            packing,
            owned,
            plan,
            tags,
            rejected_regions: regions_unavailable(config.word_bits, config.heap),
            codes,
            families,
            counted: fields.is_some(),
            run_sizes,
        }
    }
}

#[derive(Clone, Copy)]
struct CellFields {
    bytes: u64,
    headed_nodes: bool,
    flip: u32,
}

fn cell_needs(
    source: &Program,
    counted: &BTreeSet<ShapeId>,
    families: &cell::Families,
    fields: CellFields,
) -> cell::Needs {
    cell::Needs {
        fields: fields.bytes,
        greatest_tag: greatest_tag(source),
        greatest_variant: families.greatest_variant(),
        nested: counted
            .iter()
            .any(|&shape| source.shaped(shape).iter().any(|class| class.is_cell())),
        region_nodes: fields.headed_nodes,
        flip: fields.flip,
    }
}

/// What `select` says of each instruction a program holds, each once.
pub(super) fn shapes_of<T: Ord>(source: &Program, select: impl Fn(Op) -> Option<T>) -> BTreeSet<T> {
    source
        .functions()
        .iter()
        .filter_map(super::Function::body)
        .flat_map(|body| source.walk_within(body))
        .filter_map(|(op, _)| select(*op))
        .collect()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Cause {
    Disabled(&'static str),
    TooManyLeaves { found: usize, limit: usize },
    Recursive,
    AddressBits { needed: u16, available: u16 },
    NoNestedCells,
    HeadedRegion,
    SharedWordBits,
    TagHasHeader,
    NarrowWord,
    CountsByCall,
    NoCountedCells,
    FixedHeap,
    NoRuntimeWrites,
    NoSavings,
    InactiveAddress,
    WrappedCell,
}

#[derive(Clone, Copy)]
pub(super) enum Packing {
    Bytes(Cause),
    Bits,
}

pub(super) const fn flat_product(leaves: usize) -> Result<(), Cause> {
    leaf_limit(leaves, FLAT_LEAVES)
}

pub(super) const fn by_value_sum(leaves: usize) -> Result<(), Cause> {
    leaf_limit(leaves, TAGGED_LEAVES)
}

const fn leaf_limit(found: usize, limit: usize) -> Result<(), Cause> {
    if found > limit {
        Err(Cause::TooManyLeaves { found, limit })
    } else {
        Ok(())
    }
}

pub(super) fn aggregate(program: &barb::Program, ty: barb::TypeId) -> Option<Aggregate> {
    let inner = peeled(program, ty)?;
    match barb::type_shape(program, inner) {
        barb::TypeShape::Product { .. } => Some(Aggregate::Product(inner)),
        barb::TypeShape::Sum => Some(Aggregate::Sum(inner)),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub(super) enum Aggregate {
    Product(barb::TypeId),
    Sum(barb::TypeId),
}

impl Aggregate {
    pub(super) fn candidate(self, program: &barb::Program) -> Result<barb::TypeId, Cause> {
        match self {
            Self::Product(_) if !switches::FLAT_PRODUCTS => Err(Cause::Disabled("FLAT_PRODUCTS")),
            Self::Sum(_) if !switches::BY_VALUE_SUMS => Err(Cause::Disabled("BY_VALUE_SUMS")),
            Self::Product(ty) => flattened(program, ty).ok_or(Cause::Recursive),
            Self::Sum(ty) => summed(program, ty).ok_or(Cause::Recursive),
        }
    }
}

pub(super) fn represent(program: &barb::Program, id: barb::TypeId) -> Result<Storage, String> {
    let name = program.name(program.type_(id).name);
    let mut represented = id;
    for _ in 0..program.types().len() {
        match barb::type_shape(program, represented) {
            barb::TypeShape::Uninhabited | barb::TypeShape::Unit { .. } => {
                return Ok(Storage::Erased);
            }
            barb::TypeShape::Enumeration => return Ok(Storage::Scalar),
            barb::TypeShape::Wrapper { field, .. } => represented = field,
            barb::TypeShape::Natural { .. } => {
                // The value's bounds, not just its type, determine its width.
                return Ok(Storage::Scalar);
            }
            barb::TypeShape::Sequence { .. } => return Ok(Storage::Seq(barb::Range::EMPTY)),
            barb::TypeShape::Spine { .. }
            | barb::TypeShape::Product { .. }
            | barb::TypeShape::Sum => {
                return Ok(Storage::Cell(TypeId::ERASED));
            }
        }
    }
    Err(format!("`{name}` has a cyclic transparent representation"))
}

/// Wrappers may carry a flat product without using extra slots.
fn flattened(program: &barb::Program, id: barb::TypeId) -> Option<barb::TypeId> {
    let product = id;
    let barb::TypeShape::Product { constructor } = barb::type_shape(program, product) else {
        return None;
    };
    let mut seen = vec![false; program.types().len()];
    let mut waiting = program.fields(constructor).to_vec();
    while let Some(field) = waiting.pop() {
        let field = peeled(program, field)?;
        if field == product {
            return None;
        }
        if std::mem::replace(&mut seen[field.index()], true) {
            continue;
        }
        if let barb::TypeShape::Product { constructor } = barb::type_shape(program, field) {
            waiting.extend_from_slice(program.fields(constructor));
        }
    }
    Some(product)
}

/// Wrappers may carry a tagged union without using extra slots.
fn summed(program: &barb::Program, id: barb::TypeId) -> Option<barb::TypeId> {
    let sum = id;
    if barb::type_shape(program, sum) != barb::TypeShape::Sum {
        return None;
    }
    let mut seen = vec![false; program.types().len()];
    let mut waiting: Vec<_> = program
        .ctors(sum)
        .iter()
        .flat_map(|ctor| program.types_of(ctor.fields))
        .copied()
        .collect();
    while let Some(field) = waiting.pop() {
        if field == sum {
            return None;
        }
        if std::mem::replace(&mut seen[field.index()], true) {
            continue;
        }
        waiting.extend(
            program
                .ctors(field)
                .iter()
                .flat_map(|ctor| program.types_of(ctor.fields))
                .copied(),
        );
    }
    Some(sum)
}

pub(super) fn peeled(program: &barb::Program, mut id: barb::TypeId) -> Option<barb::TypeId> {
    for _ in 0..=program.types().len() {
        match barb::type_shape(program, id) {
            barb::TypeShape::Wrapper { field, .. } => id = field,
            _ => return Some(id),
        }
    }
    None
}
