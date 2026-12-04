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
//! is handed nothing else's once, on entry, so that each replacement in it
//! is one of those.

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
};

use num_bigint::BigUint;

use super::cell::{self, Library as CellLibrary};
use super::natural::{self, Config, Helper, Inline, Library, Needs};
use super::ownership::{self, managed};
use super::packing::Packed;
use super::region::{self, Chunks, Plan};
use super::sequence::{self, Growth, Library as SequenceLibrary};
use super::word_comparisons::{Word, word_values};
use super::{
    Binary, Builder, Class, DataId, Exit, Offset, Op, Origin, Program, RegionId, ShapeId,
    Terminator, ValueId, Width, validate,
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
    validate(source)?;
    let placed = super::claims::elide(
        &super::claims::place(source, config.word_bits, config.grows),
        config.word_bits,
    );
    validate(&placed).map_err(|error| format!("after placing claims: {error}"))?;
    let source = &placed;
    if !matches!(config.word_bits, 16 | 32 | 64) {
        return Err("natural representation needs a 16, 32, or 64 bit word".into());
    }
    source.check_layout(config.layout())?;
    let divisors = word_values(source, config.word_bits);
    let needs = inspect(source, config, &divisors)?;
    let has_naturals = holds(source, Class::Natural);
    let has_cells = holds(source, Class::Cell) || holds(source, Class::Buffer);
    if !has_naturals && !has_cells {
        return Ok(source.clone());
    }

    let mut output = skeleton(source);
    output.runtime_cells |= has_cells;
    output.runtime_naturals |= has_naturals;
    let library = natural::append(&mut output, config, needs)?;
    let pass = prepare_pass(source, &mut output, config, library, divisors)?;
    pass.define_bodies(&mut output);
    validate(&output).map_err(|error| format!("after natural legalization: {error}"))?;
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
) -> Result<Pass<'a>, String> {
    let shapes = Shapes::of(source, output, config.word_bits)?;
    let plan = if config.grows && config.word_bits == 64 {
        Plan::of(source, &shapes.packed)
    } else {
        Plan::default()
    };
    let remaining = plan.remaining_claims(source, &shapes.packed);
    let (cells, sequences) = managed_runtime(
        output,
        source,
        &library,
        (config, &shapes),
        remaining.as_deref(),
    );
    let constants = constants(source, output, config)?;
    let owned = ownership::owned_parameters(source);
    let chunks = (!plan.constructors.is_empty()).then(|| Chunks::append(output, &library, &plan));
    let unique = super::uniqueness::unique(source, &owned, &|shape| shapes.plain(shape));
    Ok(Pass {
        read_room: input_storage(source, output, config, &shapes),
        fixed_claims: remaining.is_some(),
        checked_words: super::bounds::CheckedWords::of(source, config.word_bits),
        plan,
        chunks,
        constructing: Cell::new(false),
        nullable_builder: Cell::new(false),
        root_heads: RefCell::default(),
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
        unique,
    })
}

/// Which values are buffers laid out before the program runs: immortal, so a
/// claim to one counts nothing, and a use taking one need neither retain nor
/// later release it. A table read in a loop is not counted every time round.
pub(super) fn immortal(source: &Program) -> Vec<bool> {
    let mut immortal = vec![false; source.values_count()];
    for body in source.functions().iter().filter_map(super::Function::body) {
        for (op, results) in source.walk_within(body) {
            if matches!(
                op,
                Op::BufferKnown { .. } | Op::BufferEmpty { .. } | Op::Known(_)
            ) {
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
    if !config.grows || config.word_bits != 64 {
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

/// The cell and sequence routines a program needs, beside its naturals'.
/// A program holding buffers has cells' too, since a buffer may hold one.
fn managed_runtime(
    output: &mut Program,
    source: &Program,
    library: &Library,
    (config, shapes): (Config, &Shapes),
    remaining: Option<&[(u64, u64)]>,
) -> (Option<CellLibrary>, Option<SequenceLibrary>) {
    let has_buffers = holds(source, Class::Buffer);
    let has_cells = holds(source, Class::Cell) || has_buffers;
    let buffers = has_buffers.then(|| sequence::declare(output));
    let cells =
        has_cells.then(|| cell::append(output, library, buffers, config.word_bits, remaining));
    let sequences = buffers.zip(cells).map(|(release, cells)| {
        sequence::append(
            output,
            release,
            library,
            cells,
            growths(source, config.join_routines)
                .into_iter()
                .map(|(growth, shape)| {
                    (
                        growth,
                        shapes.packed[shape.index()].clone(),
                        shapes.descriptors[shape.index()],
                    )
                }),
            config,
        )
    });
    (cells, sequences)
}

/// Whether any value or signature in `source` is held at `class`.
fn holds(source: &Program, class: Class) -> bool {
    source.classes.as_slice().contains(&class) || source.signature.contains(&class)
}

fn skeleton(source: &Program) -> Program {
    let mut declared = super::rewrite::Declarations::of(source);
    for class in &mut declared.signature {
        *class = representation(*class);
    }
    super::rewrite::skeleton(source, declared)
}

/// An empty buffer of elements of `packed`, as the data holds it: an
/// immortal count, room for nothing, claims for nothing, and its stride. It
/// names no descriptor, since it holds nothing a descriptor would describe.
fn empty(packed: &Packed, word_bits: u16) -> Vec<u8> {
    known(packed, (&[], 1), word_bits)
}

/// A cell with no fields laid out before the program runs: immortal, so
/// nothing frees it or counts claims to it, and one stands for every value
/// made with its constructor. Its descriptor is nought, as it holds nothing.
fn bare(tag: u32, word_bits: u16) -> Vec<u8> {
    let word = usize::from(word_bits / 8);
    let immortal = u64::MAX >> (64 - word_bits);
    [0, immortal, u64::from(tag), 0]
        .iter()
        .flat_map(|value: &u64| value.to_le_bytes()[..word].to_vec())
        .collect()
}

/// A buffer laid out before the program runs, holding one element per byte
/// of `elements`, each that value in the element's one leaf: immortal, so
/// nothing writes it or frees it, as [`sequence`] lays out any buffer.
fn known(packed: &Packed, (elements, leaf_bytes): (&[u8], u8), word_bits: u16) -> Vec<u8> {
    let word = usize::from(word_bits / 8);
    let immortal = u64::MAX >> (64 - word_bits);
    let leaves: Vec<_> = super::model::known_leaves(elements, leaf_bytes).collect();
    // Only an empty buffer's element may carry nothing.
    let per = packed.leaves.len().max(1);
    let count = u64::try_from(leaves.len() / per).expect("a count fits 64 bits");
    let mut bytes: Vec<u8> = [0, immortal, count, 0, count, packed.size, 0]
        .iter()
        .flat_map(|value: &u64| value.to_le_bytes()[..word].to_vec())
        .collect();
    for element in leaves.chunks(per) {
        // A natural small enough to be held in place is twice itself.
        let values: Vec<u64> = packed
            .leaves
            .iter()
            .zip(element)
            .map(|(leaf, &value)| {
                if leaf.kind == super::packing::NATURAL {
                    value * 2
                } else {
                    value
                }
            })
            .collect();
        bytes.extend_from_slice(&packed.lay(&values, word_bits));
    }
    bytes
}

/// A count as a word, however narrow it was held.
fn word(b: &mut Builder, value: ValueId) -> ValueId {
    if b.class(value) == Class::Word {
        value
    } else {
        b.convert(Class::Word, value)
    }
}

/// Each way a program grows a sequence, and the shape of its elements, each
/// once. With `joins`, a join of two sequences is made a routine of its own.
fn growths(source: &Program, joins: bool) -> BTreeSet<(Growth, ShapeId)> {
    shapes_of(source, |op| match op {
        Op::BufferPush { shape, .. } => Some((Growth::Push, shape)),
        Op::BufferPrepend { shape, .. } => Some((Growth::Prepend, shape)),
        Op::BufferExtend { shape, .. } if joins => Some((Growth::Join, shape)),
        Op::BufferAppend { shape, .. } | Op::BufferExtend { shape, .. } => {
            Some((Growth::Extend, shape))
        }
        Op::BufferReplace { shape, .. } | Op::BufferMove { shape, .. } => {
            Some((Growth::Replace, shape))
        }
        _ => None,
    })
}

/// What `wanted` says of each instruction a program holds, each once.
fn shapes_of<T: Ord>(source: &Program, wanted: impl Fn(Op) -> Option<T>) -> BTreeSet<T> {
    source
        .functions()
        .iter()
        .filter_map(super::Function::body)
        .flat_map(|body| source.walk_within(body))
        .filter_map(|(op, _)| wanted(*op))
        .collect()
}

/// Each known buffer a program makes, by its elements and shape, and where
/// it lies laid out.
type Knowns = BTreeMap<(DataId, ShapeId), DataId>;

/// The buffers a program knows before it runs, in the output's data: an
/// empty one of each shape it makes one of, and each known one it makes.
fn laid_out(
    source: &Program,
    output: &mut Program,
    packed: &[Packed],
    word_bits: u16,
) -> (Vec<Option<DataId>>, Knowns) {
    let made = shapes_of(source, |op| match op {
        Op::BufferEmpty { shape } => Some(shape),
        _ => None,
    });
    let empties = (0..packed.len())
        .map(|at| {
            made.contains(&ShapeId::at(at))
                .then(|| output.intern(&empty(&packed[at], word_bits)))
        })
        .collect();
    let knowns = shapes_of(source, |op| match op {
        Op::BufferKnown {
            elements,
            shape,
            bytes,
        } => Some((elements, shape, bytes)),
        _ => None,
    })
    .into_iter()
    .map(|(elements, shape, bytes)| {
        let laid = known(
            &packed[shape.index()],
            (source.datum_bytes(elements), bytes),
            word_bits,
        );
        ((elements, shape), output.intern(&laid))
    })
    .collect();
    (empties, knowns)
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

/// Every shape a program holds laid out, and the descriptor of each whose
/// leaves hold a claim, in the data.
struct Shapes {
    packed: Vec<Packed>,
    descriptors: Vec<Option<DataId>>,
    /// An empty buffer of each shape a program makes one of, in the data:
    /// immortal, so nothing ever writes it or frees it, and whatever is
    /// first put in it makes a buffer of its own.
    empties: Vec<Option<DataId>>,
    /// Each known buffer the program makes, of each shape, laid out.
    knowns: Knowns,
    /// The one cell of each constructor the program makes with no fields,
    /// by its tag, laid out.
    bare: BTreeMap<u32, DataId>,
    /// Every object known whole before the program runs, laid out.
    statics: super::statics::Statics,
}

impl Shapes {
    fn of(source: &Program, output: &mut Program, word_bits: u16) -> Result<Self, String> {
        let packed = packed(source, word_bits);
        // What any object holds lies past a header of six words at most,
        // and what a target reaches from an address is an `i32` away.
        let header = 6 * u64::from(word_bits / 8);
        if packed
            .iter()
            .any(|packed| i32::try_from(packed.size + header).is_err())
        {
            return Err("an object's fields do not fit the target".into());
        }
        let descriptors = packed
            .iter()
            .map(|packed| {
                packed
                    .descriptor(word_bits)
                    .map(|bytes: Vec<u8>| output.intern(&bytes))
            })
            .collect();
        let (empties, knowns) = laid_out(source, output, &packed, word_bits);
        let bare = shapes_of(source, |op| match op {
            Op::Cell { tag, fields, .. } if fields.is_empty() => Some(tag),
            _ => None,
        })
        .into_iter()
        .map(|tag| (tag, output.intern(&bare(tag, word_bits))))
        .collect();
        let statics = super::statics::Statics::lay_out(source, output, &packed, word_bits)?;
        Ok(Self {
            packed,
            descriptors,
            empties,
            knowns,
            bare,
            statics,
        })
    }

    /// Where the known buffer of `elements`, each of `shape`, lies.
    fn known(&self, b: &mut Builder, elements: DataId, shape: ShapeId) -> ValueId {
        b.address_of(self.knowns[&(elements, shape)])
    }

    /// Where the empty buffer of `shape` lies.
    fn empty(&self, b: &mut Builder, shape: ShapeId) -> ValueId {
        let data = self.empties[shape.index()].expect("the program makes an empty buffer");
        b.address_of(data)
    }

    fn plain(&self, shape: ShapeId) -> bool {
        self.packed(shape).managed().next().is_none()
    }

    fn packed(&self, shape: ShapeId) -> &Packed {
        &self.packed[shape.index()]
    }

    /// Where `shape`'s descriptor lies, as a word, or nought where it has
    /// none.
    fn descriptor(&self, b: &mut Builder, shape: ShapeId) -> ValueId {
        match self.descriptors[shape.index()] {
            Some(data) => {
                let at = b.address_of(data);
                b.convert(Class::Word, at)
            }
            None => b.constant(Class::Word, 0),
        }
    }
}

const fn representation(class: Class) -> Class {
    if matches!(class, Class::Cell | Class::Buffer | Class::Natural) {
        Class::Address
    } else {
        class
    }
}

fn check_classes(source: &Program, config: Config) -> Result<(), String> {
    for class in source.classes.iter().chain(&source.signature) {
        if let Some(bits) = class.width()
            && bits > config.word_bits
        {
            return Err(format!(
                "a {bits}-bit number is held as words on a {}-bit target, which splitting does first",
                config.word_bits
            ));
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

/// The helper a natural operation calls: one dividing by a word where the
/// divisor is known to be one.
/// The factor of a product known before the program runs, and the other,
/// where one of the two is a word-sized constant.
fn constant_factor(
    divisors: &BTreeMap<ValueId, Word>,
    left: ValueId,
    right: ValueId,
) -> Option<(ValueId, u64)> {
    match (divisors.get(&left), divisors.get(&right)) {
        (_, Some(&Word::Constant(factor))) => Some((left, factor)),
        (Some(&Word::Constant(factor)), _) => Some((right, factor)),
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
    check_classes(source, config)?;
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
                    // natural to be handed in.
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
                    let classes = (source.class(value), source.class(results[0]));
                    if let Some(helper) = conversion(classes, config.word_bits)? {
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
fn conversion(classes: (Class, Class), word_bits: u16) -> Result<Option<Helper>, String> {
    Ok(match classes {
        (Class::Address, Class::Natural) | (Class::Natural, Class::Address) => {
            return Err("addresses cannot be reinterpreted as naturals or vice versa".into());
        }
        (Class::Natural, Class::Natural) => None,
        (from, Class::Natural) if !always_small(from, word_bits) => Some(Helper::FromWord),
        (Class::Natural, _) => Some(Helper::ToWord),
        _ => None,
    })
}

/// Whether every number of `class` is below half a word, and so is held as
/// a natural without asking whether it is an object.
fn always_small(class: Class, word_bits: u16) -> bool {
    matches!(class, Class::Held(_)) && class.width().is_some_and(|bits| bits < word_bits)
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
                .and_then(|&held| magnitude(source, *op, source.class(held)))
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

/// Where a value was read from: a cell, the shape it was read as, and the
/// leaf.
#[derive(Clone, Copy)]
struct Field {
    cell: ValueId,
    shape: ShapeId,
    index: u32,
}

/// The claims a run of instructions takes on fields of one cell before
/// giving the cell up: their places in the region, the values claimed, and
/// the place of the release.
struct TakenApart {
    claims: Vec<(usize, ValueId)>,
    release: usize,
}

struct Pass<'a> {
    checked_words: super::bounds::CheckedWords,
    read_room: Option<InputStorage>,
    fixed_claims: bool,
    plan: Plan,
    chunks: Option<Chunks>,
    constructing: Cell<bool>,
    nullable_builder: Cell<bool>,
    root_heads: RefCell<BTreeMap<ValueId, ValueId>>,
    /// Each value read out of a cell's field so far: the cell, its shape
    /// and the leaf, for a release that takes a cell apart.
    fields: RefCell<BTreeMap<ValueId, Field>>,
    source: &'a Program,
    library: Library,
    cells: Option<CellLibrary>,
    shapes: Shapes,
    sequences: Option<SequenceLibrary>,
    word_bytes: u64,
    constants: BTreeMap<ValueId, Known>,
    divisors: BTreeMap<ValueId, Word>,
    // Validation establishes globally unique SSA definitions and lexical use.
    // Mapping is monotonic across functions and sibling regions, not path-local.
    // Cells let the builder's two sequential branch callbacks share this table
    // without cloning it or borrowing a whole Pass mutably.
    values: Vec<Cell<Option<ValueId>>>,
    /// Which replacements write a buffer nothing else holds, and which
    /// loops make theirs one on entry.
    unique: super::uniqueness::Unique,
}

impl Pass<'_> {
    fn word_bits(&self) -> u16 {
        u16::try_from(self.word_bytes * 8).expect("a word's bits fit u16")
    }

    /// Rebuild every function body into `output`.
    fn define_bodies(&self, output: &mut Program) {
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

    fn value(&self, old: ValueId) -> ValueId {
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

    fn release_held(&self, b: &mut Builder, old: ValueId) {
        if let Some(&head) = self.root_heads.borrow().get(&old) {
            b.call(self.chunks.expect("region root").release, &[head]);
        } else {
            self.release(b, self.source.class(old), self.value(old));
        }
    }

    fn retained(&self, b: &mut Builder, class: Class, value: ValueId) -> ValueId {
        match class {
            Class::Natural => self.library.retain_value(b, value),
            Class::Cell | Class::Buffer => self.library.retain_object(b, value),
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
        (onto, from): ((ValueId, ValueId, ValueId), (ValueId, ValueId, ValueId)),
    ) -> [ValueId; 2] {
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let element = self.shapes.packed(shape);
        let own = sequence::Library::own_front(b, (onto.0, onto.1), (from.1, from.2));
        let joined = b.if_(
            own,
            &[Class::Address, Class::Word],
            |b| {
                sequences.turn(b, element, from);
                b.yield_(&[from.0, from.1]);
            },
            |b| {
                if sequences.copied_width(element).is_some() {
                    let joined = sequences.prepend_fresh(b, element, onto, (from.1, from.2));
                    b.yield_(&joined);
                    return;
                }
                // Held twice now, the front is not turned where it lies.
                self.retained(b, Class::Buffer, onto.0);
                let joined = sequences.prepend_copied(b, element, onto, from);
                b.yield_(&joined);
            },
        );
        [joined[0], joined[1]]
    }

    fn release(&self, b: &mut Builder, class: Class, value: ValueId) {
        let last = match class {
            Class::Natural => return self.library.release_value(b, value),
            Class::Cell => self.cells.expect("cell helpers were requested").release,
            Class::Buffer => {
                self.sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .release
            }
            _ => return,
        };
        self.library.release_object(b, value, last);
    }

    /// Build one object from fields whose claims it takes.
    fn construct_cell(
        &self,
        b: &mut Builder,
        tag: u32,
        shape: ShapeId,
        claimed: &[ValueId],
    ) -> ValueId {
        if self.nullable_builder.get() {
            return self.nullable_cell(b, shape, claimed);
        }
        // Without fields every one is the same, and none is allocated.
        if claimed.is_empty() {
            return b.address_of(self.shapes.bare[&tag]);
        }
        let packed = self.shapes.packed(shape);
        let object = if self.constructing.get() {
            let bytes = b.constant(Class::Word, region::node_bytes(packed));
            b.call_one(self.chunks.expect("region constructor").allocate, &[bytes])
        } else {
            let bytes = b.constant(Class::Word, self.word_bytes + packed.size);
            let library = self.cells.expect("cell helpers were requested");
            b.call_one(library.allocate, &[bytes])
        };
        let tag = b.constant(Class::Word, u64::from(tag));
        b.store(Width::Word, object, Offset::Words(cell::TAG), tag);
        if !self.constructing.get() && !self.fixed_claims {
            let descriptor = self.shapes.descriptor(b, shape);
            b.store(
                Width::Word,
                object,
                Offset::Words(cell::DESCRIPTOR),
                descriptor,
            );
        }
        let fields = self.fields_at();
        Self::store_leaves(b, (object, fields), packed, claimed);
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
        Self::store_leaves(b, (object, chunks.payload_offset), packed, fields);
        object
    }

    /// Where an object's fields begin, in bytes from its start.
    fn fields_at(&self) -> u64 {
        self.word_bytes * u64::from(cell::FIELDS.unsigned_abs())
    }

    /// Store each leaf of `packed` from `values`, the first `at` bytes past
    /// `object`.
    fn store_leaves(
        b: &mut Builder,
        (object, at): (ValueId, u64),
        packed: &Packed,
        values: &[ValueId],
    ) {
        for unit in &packed.units {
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
        (object, at): (ValueId, u64),
        (packed, index): (&Packed, u32),
    ) -> ValueId {
        Self::load_leaf_as(
            b,
            self.source.class(old_result),
            (object, at),
            (packed, index),
        )
    }

    /// The leaf `index` of `packed`, `at` bytes past `object`, read as
    /// `class`.
    fn load_leaf_as(
        b: &mut Builder,
        class: Class,
        (object, at): (ValueId, u64),
        (packed, index): (&Packed, u32),
    ) -> ValueId {
        let leaf = packed.leaves[usize::try_from(index).expect("checked leaf index")];
        let represented = representation(class);
        let Some(width) = leaf.width else {
            // What takes no room can only be nought.
            return b.constant(represented, 0);
        };
        let offset = i32::try_from(at + leaf.offset).expect("checked object layout");
        // A leaf a load reads whole holds what was written there, which was
        // of its class: read as that, nothing is taken off it.
        if leaf.shift == 0 && leaf.mask.is_none() && matches!(represented, Class::Held(_)) {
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
        sequence: (ValueId, ValueId, ValueId),
        shape: ShapeId,
        claimed: &[ValueId],
    ) -> [ValueId; 2] {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let [room, front] = sequences.room(b, packed, sequence);
        let element = sequences.element(b, room, packed.size, front);
        Self::store_leaves(b, (element, 0), packed, claimed);
        [room, front]
    }

    /// The sequence followed by the element whose leaves are `claimed`:
    /// written after it in a buffer nothing else holds with room.
    fn append(
        &self,
        b: &mut Builder,
        sequence: (ValueId, ValueId, ValueId),
        shape: ShapeId,
        claimed: &[ValueId],
    ) -> [ValueId; 2] {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let [room, start, element] = sequences.after(b, packed, sequence);
        Self::store_leaves(b, (element, 0), packed, claimed);
        [room, start]
    }

    /// The sequence with element `index` replaced by the one whose leaves
    /// are `claimed`: written where it lies in a buffer nothing else holds.
    /// Replace element `index` of a sequence, where `unique` says nothing
    /// else holds its buffer, so nothing need ask.
    fn replace(
        &self,
        b: &mut Builder,
        sequence: (ValueId, ValueId, ValueId),
        (index, unique): (ValueId, bool),
        shape: ShapeId,
        claimed: &[ValueId],
    ) -> [ValueId; 2] {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let [owned, front, element] = if unique {
            sequences.replace_unique(b, packed, sequence, index)
        } else {
            sequences.replace(b, packed, sequence, index)
        };
        Self::store_leaves(b, (element, 0), packed, claimed);
        [owned, front]
    }

    /// A loop's initial state, with each buffer it rewrites every time round
    /// made one nothing else holds, where it may not be: its start beside
    /// it moves with it where it is copied.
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
        for &(at, shape) in owning {
            let packed = self.shapes.packed(shape);
            let (start, len) = (word(b, initial[at + 1]), word(b, initial[at + 2]));
            let [owned, front] = sequences.own(b, packed, (initial[at], start, len));
            initial[at] = owned;
            initial[at + 1] = if b.class(initial[at + 1]) == Class::Word {
                front
            } else {
                b.convert(b.class(initial[at + 1]), front)
            };
        }
        initial
    }

    /// Read one leaf of element `start` of a buffer, holding a claim to it.
    fn buffer_field(
        &self,
        b: &mut Builder,
        old_result: ValueId,
        (buffer, start): (ValueId, ValueId),
        (shape, index): (ShapeId, u32),
    ) -> ValueId {
        let packed = self.shapes.packed(shape);
        let sequences = self
            .sequences
            .as_ref()
            .expect("buffer helpers were requested");
        let start = word(b, start);
        let element = sequences.element(b, buffer, packed.size, start);
        self.load_leaf(b, old_result, (element, 0), (packed, index))
    }

    fn cell_field(
        &self,
        b: &mut Builder,
        old_result: ValueId,
        cell: ValueId,
        (shape, index): (ShapeId, u32),
    ) -> ValueId {
        let packed = self.shapes.packed(shape);
        let fields = if self.plan.nullable.cells.contains_key(&cell) {
            self.chunks.expect("region reader").payload_offset
        } else {
            self.fields_at()
        };
        self.load_leaf(b, old_result, (self.value(cell), fields), (packed, index))
    }

    /// Walk one region, writing each instruction for the target, a claim
    /// taken or given up among them.
    fn region(&self, b: &mut Builder, region: RegionId, params: &[ValueId]) {
        let old = self.source.region(region);
        for (&old, &new) in self.source.values(old.params).iter().zip(params) {
            self.mapped(old, new);
        }
        let ops: Vec<_> = self.source.walk(region).collect();
        let mut deferred = BTreeSet::new();
        let mut fused = BTreeMap::new();
        for (at, &(op, results)) in ops.iter().enumerate() {
            if deferred.remove(&at) {
                continue;
            }
            if let Some(taken) = self.taken_apart(&ops, at) {
                deferred.extend(taken.claims.iter().skip(1).map(|&(place, _)| place));
                let claimed: Vec<_> = taken.claims.iter().map(|&(_, value)| value).collect();
                fused.insert(taken.release, claimed);
                continue;
            }
            if let (Some(claimed), Op::Release { value }) = (fused.remove(&at), *op) {
                self.release_taken_apart(b, value, &claimed);
                continue;
            }
            let fresh = self.op(b, *op, results);
            for (&old, new) in results.iter().zip(fresh) {
                self.mapped(old, new);
            }
        }
        if let Some(terminator) = old.terminator {
            self.exit(b, terminator);
        }
    }

    /// Whether the claim at `at` begins a run taking a cell apart: claims
    /// of fields read out of one cell, among reads of its fields and tag
    /// and constants, then the cell given up. Only such reads lie between,
    /// so nothing in the run sees a count the claims would change.
    fn taken_apart(&self, ops: &[(&Op, &[ValueId])], at: usize) -> Option<TakenApart> {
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
                    return plain.then_some(TakenApart {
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
    fn release_taken_apart(&self, b: &mut Builder, cell: ValueId, claimed: &[ValueId]) {
        let fields = self.fields.borrow();
        let shape = fields[&claimed[0]].shape;
        let object = self.value(cell);
        let refs = b.load(Width::Word, object, Offset::Words(1));
        let one = b.constant(Class::Word, 1);
        let unique = b.compare(super::Relation::Equal, refs, one);
        b.if_(
            unique,
            &[],
            |b| {
                self.free_taken_apart(b, (object, shape), claimed, &fields);
                b.yield_(&[]);
            },
            |b| {
                for &value in claimed {
                    self.retained(b, self.source.class(value), self.value(value));
                }
                self.release_held(b, cell);
                b.yield_(&[]);
            },
        );
    }

    /// Free a cell of `shape` nothing else holds, whose claims to the
    /// fields `claimed` pass to them, giving up the other fields it holds.
    fn free_taken_apart(
        &self,
        b: &mut Builder,
        (object, shape): (ValueId, ShapeId),
        claimed: &[ValueId],
        fields: &BTreeMap<ValueId, Field>,
    ) {
        let packed = self.shapes.packed(shape);
        for (index, &class) in self.source.shaped(shape).iter().enumerate() {
            if !managed(class) {
                continue;
            }
            let index = u32::try_from(index).expect("checked leaf index");
            let mut held = claimed
                .iter()
                .filter(|&&value| fields[&value].index == index);
            if held.next().is_some() {
                // The cell's claim is the first's; any more are claims of
                // their own.
                for &again in held {
                    self.retained(b, class, self.value(again));
                }
            } else {
                let at = self.fields_at();
                let value = Self::load_leaf_as(b, class, (object, at), (packed, index));
                self.release(b, class, value);
            }
        }
        b.call(self.library.release, &[object]);
    }

    fn exit(&self, b: &mut Builder, terminator: Terminator) {
        let outgoing: Vec<_> = self
            .source
            .values(terminator.values)
            .iter()
            .map(|&old| self.value(old))
            .collect();
        match terminator.exit {
            Exit::Yield => b.yield_(&outgoing),
            Exit::Return => b.ret(&outgoing),
            Exit::Continue => b.continue_(&outgoing),
            Exit::Break => b.break_(&outgoing),
        }
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive operation dispatch keeps scalar cloning beside each representation rewrite"
    )]
    fn op(&self, b: &mut Builder, op: Op, results: &[ValueId]) -> Vec<ValueId> {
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
            Op::NaturalConstant(data) => b.kept_natural(data),
            Op::AddressOf(data) => b.address_of(data),
            Op::Cell { tag, fields, shape } => {
                let claimed: Vec<_> = self
                    .source
                    .values(fields)
                    .iter()
                    .map(|&old| v(old))
                    .collect();
                self.construct_cell(b, tag, shape, &claimed)
            }
            Op::CellTag { cell } => match self.plan.nullable.cells.get(&cell) {
                Some(tags) => tags.read(b, v(cell)),
                None => b.load(Width::Word, v(cell), Offset::Words(cell::TAG)),
            },
            Op::CellField { cell, index, shape } => {
                self.fields
                    .borrow_mut()
                    .insert(results[0], Field { cell, shape, index });
                self.cell_field(b, results[0], cell, (shape, index))
            }
            Op::BufferEmpty { shape } => self.shapes.empty(b, shape),
            Op::Known(id) => self.shapes.statics.address(b, id),
            Op::BufferKnown {
                elements, shape, ..
            } => self.shapes.known(b, elements, shape),
            Op::BufferRoom { count, shape } => {
                let allocate = self.cells.expect("cell helpers were requested").allocate;
                let size = self.shapes.packed(shape).size;
                let storage = self
                    .read_room
                    .as_ref()
                    .filter(|room| size == 1 && room.bounds.contains_key(&count));
                let count = word(b, v(count));
                let stride = b.constant(Class::Word, size);
                let none = b.constant(Class::Word, 0);
                let fresh = |b: &mut Builder| {
                    sequence::allocate(b, allocate, (stride, none), count, self.word_bytes)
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
                    .element(b, v(buffer), self.shapes.packed(shape).size, start)
            }
            // What it holds is released after it, as after any last use.
            Op::Keep { .. } => return Vec::new(),
            Op::Claim { value } => {
                self.retained(b, self.source.class(value), v(value));
                return Vec::new();
            }
            Op::Release { value } => {
                self.release_held(b, value);
                return Vec::new();
            }
            Op::BufferPush { operands, shape } => {
                let operands = self.source.values(operands);
                let buffer = v(operands[0]);
                let (start, len) = (word(b, v(operands[1])), word(b, v(operands[2])));
                let claimed: Vec<_> = operands[3..].iter().map(|&old| v(old)).collect();
                return self.push(b, (buffer, start, len), shape, &claimed).to_vec();
            }
            Op::BufferAppend { operands, shape } => {
                let operands = self.source.values(operands);
                let buffer = v(operands[0]);
                let (start, len) = (word(b, v(operands[1])), word(b, v(operands[2])));
                let claimed: Vec<_> = operands[3..].iter().map(|&old| v(old)).collect();
                return self
                    .append(b, (buffer, start, len), shape, &claimed)
                    .to_vec();
            }
            Op::BufferReplace { operands, shape } => {
                let operands = self.source.values(operands);
                let buffer = v(operands[0]);
                let [start, len, index] = [1, 2, 3].map(|at| word(b, v(operands[at])));
                let claimed: Vec<_> = operands[4..].iter().map(|&old| v(old)).collect();
                let unique = self.unique.replaced.contains(&results[0]);
                return self
                    .replace(b, (buffer, start, len), (index, unique), shape, &claimed)
                    .to_vec();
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
                        (buffer, start, len),
                        (from, count, to),
                    )
                    .to_vec();
            }
            Op::BufferPrepend { operands, shape } => {
                let operands = self.source.values(operands);
                let [buffer, from] = [v(operands[0]), v(operands[3])];
                let [start, len, from_start, count] =
                    [1, 2, 4, 5].map(|at| word(b, v(operands[at])));
                let joined = ((buffer, start, len), (from, from_start, count));
                if operands[0] == operands[3] {
                    return self.prepend_own(b, shape, joined).to_vec();
                }
                return self
                    .sequences
                    .as_ref()
                    .expect("buffer helpers were requested")
                    .prepend(b, self.shapes.packed(shape), joined.0, joined.1)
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
                        (
                            (first, first_start, first_len),
                            (then, then_start, then_len),
                        ),
                        operands[0] == operands[3],
                    )
                    .to_vec();
            }
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            } => self.buffer_field(b, results[0], (v(buffer), v(start)), (shape, index)),
            Op::Binary { op, left, right } if self.source.class(left) == Class::Natural => match op
            {
                Binary::Add => self.library.inline(b, Inline::Add, v(left), v(right)),
                Binary::Sub | Binary::Monus => {
                    self.library.inline(b, Inline::Monus, v(left), v(right))
                }
                Binary::Mul if let Some(scaled) = constant_factor(&self.divisors, left, right) => {
                    self.library
                        .scaled(b, (v(left), v(right)), (v(scaled.0), scaled.1))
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
                        // nought: where every divisor is no more than half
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
                                Class::Held(barb::Bounds {
                                    low: 0,
                                    high: Some(most),
                                })
                            });
                        self.library
                            .by_word(b, (op, function), (v(left), divisor), small)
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
            } if self.source.class(left) == Class::Natural => {
                if let Some(&limit) = self.checked_words.limits.get(&results[0]) {
                    natural::below_power_of_two(b, v(left), limit, self.word_bits())
                } else {
                    self.library.compare(b, relation, v(left), v(right))
                }
            }
            Op::Compare {
                relation,
                left,
                right,
            } => b.compare(relation, v(left), v(right)),
            Op::Convert { value } => {
                let class = self.source.class(results[0]);
                match (self.source.class(value), class) {
                    (Class::Natural, Class::Natural) | (Class::Cell, Class::Cell) => v(value),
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
                args: held,
            } => {
                let args: Vec<_> = self.source.values(held).iter().map(|&old| v(old)).collect();
                let fresh = b.call(function, &args);
                if let [root] = results
                    && self.plan.roots.contains(root)
                {
                    let chunks = self.chunks.expect("region root").detach(b);
                    self.root_heads.borrow_mut().insert(*root, chunks);
                }
                return fresh;
            }
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                return b.if_(
                    v(condition),
                    &classes(),
                    |b| self.region(b, then_region, &[]),
                    |b| self.region(b, else_region, &[]),
                );
            }
            Op::Loop { initial, body } => {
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
                let initial = self.owned_on_entry(b, body, initial);
                return b.loop_(&initial, &classes(), |b, params| {
                    self.region(b, body, params);
                });
            }
        };
        vec![one]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn source() -> Program {
        let (mut p, main) = Program::new("main");
        p.intern(b"unaligned data");
        p.global(&[1, 2, 3]);
        crate::platform::Routines::builtin().declare(&mut p, "write!");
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
                heap_bytes: 256,
                grows: false,
                inline_small: true,
                inline_counts: false,
                join_routines: false,
                digit_runs: false,
                size_classes: false,
            }
            .layout(),
        )
        .unwrap();
        validate(&p).unwrap();
        p
    }

    #[test]
    fn skeleton_keeps_metadata_but_does_not_clone_discarded_instruction_storage() {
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
    fn skeleton_preserves_function_ids_and_rebuilds_parameter_and_result_classes() {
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
