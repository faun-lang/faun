//! Chooses how values are laid out in memory.
//!
//! Lowering chooses the form of each type that the program uses. Later, when
//! the target is known, the bytes of each cell and list element are laid out.
//! That step looks only at the instructions that are left and at the constants
//! in the image.

mod borrows;
mod list;
mod report;
mod stored;

pub(super) use borrows::ByteBorrows;
pub use list::ListForm;
pub(super) use list::{ByteView, StoredList};
pub(super) use list::{CAPACITY, Header, element_at};
pub(super) use stored::StoredLists;
mod switches;
mod whole;

pub use report::{
    Action, ActionKind, FunctionReport, Held, Kept, MemoryEffect, Passed, Report, StorageSite,
    TypeLayout,
};
pub(super) use report::{Chosen, describe_values};
pub(super) use switches::TAG_IN_ADDRESS;

use barb::peeled;
use std::collections::{BTreeMap, BTreeSet};

use super::cell;
use super::natural::{self, Config, Heap};
use super::ownership::OwnedParameters;
use super::packing::Packed;
use super::region::{self, Plan};
use super::{Class, FunctionId, Op, Program, ShapeId, TypeId};

/// The most fields for which a value of a type with one constructor is held as
/// separate fields.
///
/// A wider value is a cell, which bounds the copying and the number of
/// registers it needs. A target with a smaller calling convention packs the
/// fields into words at its calls.
///
/// One case that needs a high limit is a machine emulator whose step returns
/// its state, its ports and an event, about twenty fields. It runs 2.5 times as
/// fast with separate fields as with a cell allocated in every step.
pub(super) const FLAT_LEAVES: usize = 32;

/// The most fields, counting the tag, for which a value of a type with several
/// constructors is held as separate fields.
///
/// Every constructor fills every field, so a wide type that is built on many
/// paths takes more code than a cell would. With a limit of 18, some programs
/// grew by up to 1% and ran no faster. With a limit below 12, a scanner whose
/// state is ten numbers allocated a cell in every step and took up to twice as
/// long.
///
/// The limit counts fields on every target. Limits in bytes, or in the words
/// passed to a call, let wide types through and gave worse results.
pub(super) const TAGGED_LEAVES: usize = 12;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Storage {
    Undemanded,
    Erased,
    Scalar,
    /// A number that a routine reads from a list's buffer at the full width of
    /// its type. In the buffer it keeps that width even if its bounds are
    /// smaller. Anywhere else it is a scalar.
    Exact,
    Cell(TypeId),
    /// A type with one constructor, held as its fields. The range is in the
    /// leaf pool and never empty.
    Flat(barb::Range),
    /// A list, held as its buffer, start and length in the way that its
    /// [`ListForm`] says. The range is in the leaf pool.
    Seq(barb::Range),
    /// A type with several constructors, held as separate fields. The range in
    /// the leaf pool has the tag first, then the numbers, and then each kind of
    /// counted field in turn.
    Tagged(barb::Range),
    /// A type with two constructors of one number each, held as one word.
    ///
    /// Both numbers must leave the word's top bit clear. The first constructor
    /// is stored as its number, and the second as the complement of its number.
    /// `Pos(n) | NegSucc(n)` is then the integer in two's complement.
    Signed(barb::Range),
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

/// Plans which cells to allocate in regions. The plan is empty if the heap
/// can't grow or the word is narrow. On the 6502, for example, one chunk would
/// take a sixteenth of the memory.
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

pub(super) fn packed(source: &Program, word_bits: u16, maps: &super::reuse::Maps) -> Vec<Packed> {
    pack_shapes(source, word_bits, maps, &[], None)
}

// Returns the fields to store for each element shape whose reads all name a
// single field. An unread bounded number takes no space, nor does a word whose
// reads all give zero, such as the start of a row built by appending.
// A cell, a constant or an operation on a whole slice needs the full shape.
fn projected_shapes(
    source: &Program,
    built: &BTreeSet<ShapeId>,
    agreed_fields: &[Option<u64>],
) -> BTreeMap<ShapeId, Vec<Class>> {
    let mut projected = BTreeMap::new();
    let mut zero_words = BTreeMap::new();
    let mut whole: BTreeSet<_> = source.known.pool.iter().map(|k| k.shape).collect();
    for (&op, &results) in source.ops.iter().zip(&source.results) {
        match op {
            Op::BufferField { shape, index, .. } => {
                let classes = source.shaped(shape);
                if classes.len() < 2 || !built.contains(&shape) {
                    continue;
                }
                let packed = projected
                    .entry(shape)
                    .or_insert_with(|| kept_without_reads(classes));
                let at = usize::try_from(index).expect("checked leaf index");
                // One unknown read keeps the word for every type sharing this shape.
                if classes[at] == Class::Word && !agreed_fields.is_empty() {
                    let result = source.values(results)[0];
                    let zero = zero_words.entry((shape, at)).or_insert(true);
                    *zero &= agreed_fields[result.index()] == Some(0);
                    if *zero {
                        packed[at] = Class::ZERO;
                        continue;
                    }
                }
                packed[at] = classes[at];
            }
            Op::Cell { shape, .. }
            | Op::CellField { shape, .. }
            | Op::BufferAt { shape, .. }
            | Op::BufferDifference { shape, .. }
            | Op::BufferConcat { shape, .. } => {
                whole.insert(shape);
            }
            _ => {}
        }
    }
    projected.retain(|shape, fields| {
        !whole.contains(shape) && fields.iter().any(|c| c.width() != Some(0))
    });
    projected
}

// Bounded numbers take space only once a read needs them. All claims
// must survive, even when the only use of a field is to release it.
fn kept_without_reads(classes: &[Class]) -> Vec<Class> {
    classes
        .iter()
        .map(|&class| match class {
            Class::Bounded(_) => Class::ZERO,
            other => other,
        })
        .collect()
}

const fn written_shape(op: Op) -> Option<ShapeId> {
    match op {
        Op::BufferPush { shape, .. }
        | Op::BufferAppend { shape, .. }
        | Op::BufferPrepend { shape, .. }
        | Op::BufferExtend { shape, .. }
        | Op::BufferConcat { shape, .. }
        | Op::BufferReplace { shape, .. }
        | Op::BufferMove { shape, .. }
        | Op::BufferReserve { shape, .. }
        | Op::BufferRoom { shape, .. }
        | Op::BufferRepeat { shape, .. } => Some(shape),
        _ => None,
    }
}

fn pack_shapes(
    source: &Program,
    word_bits: u16,
    maps: &super::reuse::Maps,
    agreed_fields: &[Option<u64>],
    mut choices: Option<&mut Vec<Packing>>,
) -> Vec<Packed> {
    // Numbers are packed by their bits only in the elements of lists that the
    // program builds as it runs, where a smaller element makes every copy
    // cheaper. In a cell or in a constant table, each number has bytes of its
    // own and can be read without unpacking.
    let built = shapes_of(source, written_shape);
    let mut projected = projected_shapes(source, &built, agreed_fields);
    let whole = whole::shapes(source, maps);
    for (&shape, classes) in &mut projected {
        if whole.contains(&shape) {
            classes[1..3].fill(Class::fixed(0));
        }
    }
    source
        .shape_ids()
        .map(|shape| {
            let classes = source.shaped(shape);
            let (mut packed, choice) = source.stored_lists.get(&shape).map_or_else(
                || {
                    pack_shape(
                        projected.get(&shape).map_or(classes, Vec::as_slice),
                        word_bits,
                        built.contains(&shape),
                    )
                },
                |stored| {
                    (
                        Packed::storing(classes, word_bits, stored),
                        Packing::Bytes(Cause::NoSavings),
                    )
                },
            );
            packed.whole_child = whole.contains(&shape)
                && projected.contains_key(&shape)
                && !source.stored_lists.contains_key(&shape);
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

fn greatest_tag(source: &Program) -> u64 {
    let built = shapes_of(source, |op| match op {
        Op::Cell { tag, .. } => Some(tag),
        _ => None,
    });
    let known = source.known.pool.iter().filter_map(|known| known.tag);
    u64::from(built.into_iter().chain(known).max().unwrap_or(0))
}

/// Returns the size in bytes of each kind of counted cell, if cells are kept in
/// runs.
///
/// That requires cells whose tags are in their addresses, so that the header is
/// only a count, and a target that counts claims in place.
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

/// The decisions about a program's cells. They are made before any routine is
/// written, because the allocator's routines depend on the cells' header.
pub(super) struct CellPlan {
    pub(super) packed: Vec<Packed>,
    pub(super) packing: Vec<Packing>,
    pub(super) owned: OwnedParameters,
    pub(super) plan: Plan,
    pub(super) families: cell::Families,
    pub(super) tags: cell::HeaderChoice,
    pub(super) rejected_regions: Option<Cause>,
    /// Whether the program allocates any cell on the heap with a count.
    pub(super) counted: bool,
    pub(super) codes: cell::Codes,
    pub(super) run_sizes: Result<Vec<u64>, Cause>,
}

impl CellPlan {
    pub(super) fn of(
        source: &Program,
        config: Config,
        reporting: bool,
        maps: &super::reuse::Maps,
        agreed_fields: &[Option<u64>],
    ) -> Self {
        let mut packing = Vec::new();
        let choices = reporting.then_some(&mut packing);
        let packed = pack_shapes(source, config.word_bits, maps, agreed_fields, choices);
        let owned = OwnedParameters::stored(source, config.reference_counts);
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

/// Returns the distinct results of `select` over the program's instructions.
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
                // The width comes from the bounds of each value and not from
                // its type.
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

/// Returns `id` if it has one constructor and doesn't contain itself, either
/// directly or through other types with one constructor.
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

/// Returns `id` if it has several constructors and doesn't contain itself
/// through any type.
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
