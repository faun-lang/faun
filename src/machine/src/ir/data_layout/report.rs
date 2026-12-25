//! Records layout choices and function contracts as the pipeline makes them.

use std::collections::{BTreeMap, BTreeSet};
mod accesses;
mod actions;
mod begun;
mod effects;
mod memory;
pub use actions::{Action, ActionKind, Held, Passed};
pub use effects::Effect as MemoryEffect;
pub(in crate::ir) use memory::Chosen;
pub use memory::StorageSite;
mod print;
mod reads;

use super::{Aggregate, Cause, CellForm, CellPlan, ListForm, Packing, Storage};
use crate::ir::cell::Layout;
use crate::ir::lower::Demand;
use crate::ir::natural::Config;
use crate::ir::packing::{BUFFER, CELL, NATURAL, Packed, bytes_of};
use crate::ir::{Class, Holds, Op, Passing, Program, Returns, ShapeId, TypeId, ValueId};
use crate::targets::CallAbi;

/// Value layouts, physical storage and call contracts gathered by the compiler.
#[derive(Debug, Default)]
pub struct Report {
    abi: CallAbi,
    places: barb::places::Places,
    source_functions: BTreeMap<String, ResultStorage>,
    host_reads: Vec<reads::Read>,
    pub(in crate::ir) stored_lists: Vec<String>,
    stored_accesses: Vec<(String, String)>,
    values: Vec<ValueLayout>,
    objects: Vec<ObjectLayout>,
    functions: Vec<FunctionReport>,
    variants: Vec<Variant>,
}

#[derive(Debug)]
struct ValueLayout {
    kept: Kept,
    bounds: Vec<String>,
    object: Option<TypeId>,
    name: String,
    form: &'static str,
    bytes: Option<u64>,
    leaves: Vec<String>,
    tag: &'static str,
    reason: &'static str,
    rejected: Option<Rejection>,
}

#[derive(Debug)]
struct ObjectLayout {
    id: TypeId,
    name: String,
    form: &'static str,
    bytes: u64,
    members: Vec<String>,
    shapes: Vec<ObjectShape>,
}

#[derive(Debug)]
struct ObjectShape {
    label: String,
    size: u64,
    header: u64,
    header_fields: &'static str,
    tag: String,
    fields: Vec<String>,
    reason: &'static str,
    rejected: Vec<Rejection>,
}

#[derive(Debug)]
struct Rejection {
    form: &'static str,
    cause: Cause,
}

#[derive(Debug)]
pub struct FunctionReport {
    doing: actions::Doing,
    summary: effects::Summary,
    sites: BTreeMap<StorageSite, usize>,
    runtime: bool,
    name: String,
    params: Vec<Parameter>,
    results: Option<Vec<Transfer>>,
    storage: ResultStorage,
}

#[derive(Clone, Debug, Default)]
struct ResultStorage {
    facts: Vec<String>,
    pieces: Vec<Piece>,
}

#[derive(Clone, Debug)]
struct Piece {
    fields: Vec<String>,
    parameter: usize,
    /// The source parameter it came from, if there is one.
    written: Option<usize>,
}

#[derive(Debug)]
struct Parameter {
    name: String,
    transfer: Transfer,
}

#[derive(Debug)]
struct Transfer {
    class: String,
    passing: Option<Passing>,
    location: Location,
    representation: &'static str,
}

#[derive(Debug)]
struct Variant {
    name: String,
    original: String,
    reason: String,
    signature: Vec<String>,
}

#[derive(Clone, Copy, Debug)]
enum Location {
    Direct,
    Register,
    Stack,
    ZeroPage,
    WasmValue,
    Entry,
    Provider,
}

impl From<CallAbi> for CallPlaces {
    fn from(abi: CallAbi) -> Self {
        match abi {
            CallAbi::Direct => Self::Fixed(Location::Direct),
            CallAbi::Registers { arguments, results } => Self::Registers { arguments, results },
            CallAbi::Wasm => Self::Fixed(Location::WasmValue),
            CallAbi::ZeroPage => Self::Fixed(Location::ZeroPage),
        }
    }
}

#[derive(Clone, Copy)]
enum CallPlaces {
    Fixed(Location),
    Registers { arguments: usize, results: usize },
}

impl CallPlaces {
    const fn parameter(self, at: usize) -> Location {
        match self {
            Self::Fixed(where_) => where_,
            Self::Registers { arguments, .. } => register_or_stack(at, arguments),
        }
    }

    const fn result(self, at: usize) -> Location {
        match self {
            Self::Fixed(where_) => where_,
            Self::Registers { results, .. } => register_or_stack(at, results),
        }
    }
}

const fn register_or_stack(at: usize, registers: usize) -> Location {
    if at < registers {
        Location::Register
    } else {
        Location::Stack
    }
}

/// Where a type's values are kept.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kept {
    /// Directly, with no storage of their own.
    Value,
    /// In a cell for each value, held by reference.
    Cell,
    /// In a buffer that lists can share, held by reference.
    Buffer,
}

/// How a type is laid out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypeLayout {
    pub kept: Kept,
    /// The size of one value, if the type determines it. For a cell, this is
    /// its largest size, including the header.
    pub bytes: Option<u64>,
}

impl FunctionReport {
    /// Returns whether the function has an effect, itself or through its calls.
    #[must_use]
    pub fn has_effect(&self, effect: MemoryEffect) -> bool {
        self.summary.contains(effect)
    }

    /// Returns the number of direct sites chosen during legalization, before
    /// helpers are expanded.
    #[must_use]
    pub fn site_count(&self, site: StorageSite) -> usize {
        self.sites.get(&site).copied().unwrap_or_default()
    }

    /// Returns whether the function borrows a machine parameter. These are
    /// numbered from zero, after values are split and unused ones removed.
    #[must_use]
    pub fn borrows_parameter(&self, index: usize) -> bool {
        self.params
            .get(index)
            .is_some_and(|param| param.transfer.passing == Some(Passing::Borrowed))
    }
}

impl Report {
    /// Returns the layout of the type called `name`. Returns `None` if the type
    /// has no values or several types have that name.
    #[must_use]
    pub fn layout(&self, name: &str) -> Option<TypeLayout> {
        let mut named = self.values.iter().filter(|value| value.name == name);
        let (value, None) = (named.next()?, named.next()) else {
            return None;
        };
        let cells = self.objects.iter();
        let mut cells = cells.filter(|object| Some(object.id) == value.object);
        let bytes = match value.kept {
            Kept::Cell => cells.next().and_then(|object| {
                let sizes = object.shapes.iter().map(|shape| shape.header + shape.size);
                sizes.max()
            }),
            Kept::Value | Kept::Buffer => value.bytes,
        };
        Some(TypeLayout {
            kept: value.kept,
            bytes,
        })
    }

    /// Finds a machine function by its name in the report, if it still exists.
    #[must_use]
    pub fn function(&self, name: &str) -> Option<&FunctionReport> {
        let name = name.strip_prefix("start ").unwrap_or(name);
        self.functions.iter().find(|function| function.name == name)
    }

    /// Reduces the report to the layout or function called `name`, which may
    /// also be a host routine or a compiler helper. Returns `None` if there is
    /// none.
    #[must_use]
    pub fn only(mut self, name: &str) -> Option<Self> {
        let name = name.strip_prefix("start ").unwrap_or(name);
        self.values.retain(|value| value.name == name);
        self.objects.retain(|object| {
            object.name == name
                || self
                    .values
                    .iter()
                    .any(|value| value.object == Some(object.id))
        });
        self.functions.retain(|function| function.name == name);
        for function in &mut self.functions {
            function.runtime = false;
        }
        self.source_functions
            .retain(|key, storage| key == name && !storage.pieces.is_empty());
        self.variants
            .retain(|variant| variant.name == name || variant.original == name);
        self.host_reads.retain(|read| read.involves(name));
        if self.values.is_empty()
            && self.objects.is_empty()
            && self.functions.is_empty()
            && self.source_functions.is_empty()
            && self.variants.is_empty()
            && self.host_reads.is_empty()
        {
            return None;
        }
        self.stored_lists.clear();
        self.stored_accesses
            .retain(|(function, _)| function == name);
        Some(self)
    }

    pub(in crate::ir) fn note_function(
        &mut self,
        optimized: &barb::Optimized,
        id: barb::FnId,
        name: &str,
    ) {
        let source = optimized.program();
        let pieces = optimized
            .returned_pieces(id)
            .iter()
            .map(|piece| describe_piece(source, id, piece))
            .collect();
        self.source_functions.insert(
            name.to_owned(),
            ResultStorage {
                facts: optimized.function_summary(id),
                pieces,
            },
        );
    }

    pub(crate) const fn call_abi(&mut self, abi: CallAbi) {
        self.abi = abi;
    }

    pub(in crate::ir) fn contracts(&mut self, program: &Program) {
        self.functions = program
            .functions
            .iter_enumerated()
            .map(|(id, function)| {
                let places = if id == program.entry() {
                    CallPlaces::Fixed(Location::Entry)
                } else if function.external().is_some() {
                    CallPlaces::Fixed(Location::Provider)
                } else {
                    CallPlaces::from(self.abi)
                };
                let name = program.name(function.name);
                let mut contract = describe_contract(program, function, places);
                if let Some(storage) = self.source_functions.get(name) {
                    contract.storage.clone_from(storage);
                    let whole = storage
                        .pieces
                        .iter()
                        .filter(|piece| piece.fields.is_empty());
                    contract.doing.pieces = whole.filter_map(|piece| piece.written).collect();
                } else {
                    contract.runtime = id != program.entry();
                }
                if id == program.entry() {
                    name.strip_prefix("start ")
                        .unwrap_or(name)
                        .clone_into(&mut contract.name);
                }
                contract
            })
            .collect();
        self.describe_passing(program);
    }

    pub(in crate::ir) fn objects(&mut self, program: &Program, plan: &CellPlan, config: Config) {
        let shapes = observed_shapes(program, plan);
        self.objects = program
            .type_ids()
            .filter_map(|ty| {
                let object = program.type_(ty);
                if object.members.is_empty() && !shapes.contains_key(&ty) {
                    return None;
                }
                let form = match object.holds {
                    Holds::Cells if object.members.is_empty() => "cell",
                    Holds::Elements(form) if object.members.is_empty() => list_name(form),
                    _ => "slot",
                };
                Some(ObjectLayout {
                    id: ty,
                    name: object.name.to_string(),
                    form,
                    bytes: match object.holds {
                        Holds::Elements(form) if object.members.is_empty() => {
                            list_bytes(form, config.word_bits)
                        }
                        _ => u64::from(config.word_bits / 8),
                    },
                    members: object
                        .members
                        .iter()
                        .map(|&ty| program.type_(ty).name.to_string())
                        .collect(),
                    shapes: shapes
                        .get(&ty)
                        .into_iter()
                        .flatten()
                        .map(|&shape| describe_shape(plan, config, object.holds, shape))
                        .collect(),
                })
            })
            .collect();
        self.objects.sort_by(|a, b| a.name.cmp(&b.name));
    }

    /// Records the variants that are left after Barb's sweep.
    pub fn variants(&mut self, program: &barb::Program) {
        self.variants = program
            .function_ids()
            .filter_map(|id| {
                let function = program.function(id);
                let variant = function.variant.as_deref()?;
                let signature = program
                    .params(id)
                    .iter()
                    .copied()
                    .chain([function.result])
                    .map(|ty| source_name(program, ty).to_owned())
                    .collect();
                Some(Variant {
                    name: program.name(function.name).to_owned(),
                    original: program.name(variant.original).to_owned(),
                    reason: variant.reason.describe(program),
                    signature,
                })
            })
            .collect();
        self.variants
            .sort_by(|a, b| (&a.original, &a.name).cmp(&(&b.original, &b.name)));
    }
}

fn describe_piece(program: &barb::Program, id: barb::FnId, piece: &barb::ReturnedPiece) -> Piece {
    Piece {
        fields: describe_path(program, &piece.fields),
        parameter: piece.parameter,
        written: program.source_parameter(id, piece.parameter),
    }
}

fn describe_path(program: &barb::Program, fields: &[barb::ResultField]) -> Vec<String> {
    fields
        .iter()
        .map(|field| {
            let constructor = program.name(program.ctor(field.constructor).name);
            program
                .field_name(field.constructor, field.index)
                .map_or_else(
                    || format!("{constructor} field {}", field.index + 1),
                    |name| format!("{constructor}.{name}"),
                )
        })
        .collect()
}

fn describe_contract(
    program: &Program,
    function: &crate::ir::Function,
    places: CallPlaces,
) -> FunctionReport {
    let params = program
        .signature(function.params)
        .iter()
        .zip(&program.parameters[function.parameters.range()])
        .enumerate()
        .map(|(at, (&class, parameter))| Parameter {
            name: program.name(parameter.name).to_owned(),
            transfer: transfer(program, class, parameter.passing, places.parameter(at)),
        })
        .collect();
    let results = match function.returns {
        Returns::Never => None,
        Returns::Values(range) => Some(
            program
                .signature(range)
                .iter()
                .enumerate()
                .map(|(at, &class)| {
                    transfer(program, class, Some(Passing::Owned), places.result(at))
                })
                .collect(),
        ),
    };
    FunctionReport {
        doing: actions::Doing::default(),
        runtime: false,
        summary: effects::Summary::default(),
        sites: BTreeMap::new(),
        name: program.name(function.name).to_owned(),
        params,
        results,
        storage: ResultStorage::default(),
    }
}

pub(in crate::ir) fn describe_values(
    report: &mut Report,
    demand: &Demand<'_>,
    machine: &Program,
    word_bits: u16,
) {
    report.values = demand
        .carries
        .iter()
        .copied()
        .enumerate()
        .filter_map(|(at, form)| {
            let ty = <barb::TypeId as barb::index::Id>::at(at);
            describe_value(demand, machine, ty, form, word_bits)
        })
        .collect();
    report.values.sort_by(|a, b| a.name.cmp(&b.name));
}

fn describe_value(
    demand: &Demand<'_>,
    machine: &Program,
    ty: barb::TypeId,
    storage: Storage,
    word_bits: u16,
) -> Option<ValueLayout> {
    let (form, size, range, tag, reason) = value_details(storage, machine, demand, word_bits)?;
    let reason = if demand.program.type_(ty).is_chained() {
        "values are extended while still in use"
    } else {
        reason
    };
    let leaves = range.map_or(&[][..], |range| &demand.leaves[range.range()]);
    let bytes = size
        .or_else(|| range.map(|_| leaves.iter().map(|&class| bytes_of(class, word_bits)).sum()));
    Some(ValueLayout {
        kept: match storage {
            Storage::Cell(_) => Kept::Cell,
            Storage::Seq(_) => Kept::Buffer,
            _ => Kept::Value,
        },
        bounds: demand.facts.field_summary(demand.program, ty),
        object: object_type(storage, leaves),
        name: source_name(demand.program, ty).to_owned(),
        form,
        bytes,
        leaves: leaves
            .iter()
            .copied()
            .map(|class| source_leaf(machine, class))
            .collect(),
        tag,
        reason,
        rejected: value_rejection(demand, ty),
    })
}

fn object_type(storage: Storage, leaves: &[Class]) -> Option<TypeId> {
    match storage {
        Storage::Cell(ty) => Some(ty),
        Storage::Seq(_) => leaves.first()?.object_type(),
        _ => None,
    }
}

fn value_rejection(demand: &Demand<'_>, ty: barb::TypeId) -> Option<Rejection> {
    demand
        .rejected
        .as_ref()
        .and_then(|rejected| rejected[ty.index()])
        .map(|(form, cause)| Rejection {
            form: match form {
                Aggregate::Product(_) => "flat product",
                Aggregate::Sum(_) => "by-value sum",
            },
            cause,
        })
}

type ValueDetails = (
    &'static str,
    Option<u64>,
    Option<barb::Range>,
    &'static str,
    &'static str,
);

fn value_details(
    storage: Storage,
    machine: &Program,
    demand: &Demand<'_>,
    word_bits: u16,
) -> Option<ValueDetails> {
    let words = u64::from(word_bits / 8);
    let details = match storage {
        Storage::Undemanded | Storage::Erased => return None,
        Storage::Scalar | Storage::Exact => (
            "scalar",
            None,
            None,
            "see numeric class",
            if storage == Storage::Exact {
                "a routine reads lists of it at its type's width"
            } else {
                "scalar width follows the value's bounds"
            },
        ),
        Storage::Cell(_) => (
            "cell",
            Some(words),
            None,
            "see cell storage",
            "aggregate uses an indirect representation",
        ),
        Storage::Flat(run) => (
            "fields stored together",
            None,
            Some(run),
            "none",
            "acyclic product fits the leaf limit",
        ),
        Storage::Tagged(run) | Storage::Signed(run) => sum_details(storage, run),
        Storage::Seq(run) => sequence_details(machine, &demand.leaves, run, word_bits),
    };
    Some(details)
}

const fn sum_details(storage: Storage, run: barb::Range) -> ValueDetails {
    let (name, tag, why) = if let Storage::Signed(_) = storage {
        let why = "two constructors of a number each";
        ("one signed word", "top bit", why)
    } else {
        let why = "acyclic sum fits the slot limit";
        ("tag and shared fields", "first leaf", why)
    };
    (name, None, Some(run), tag, why)
}

fn sequence_details(
    machine: &Program,
    leaves: &[Class],
    run: barb::Range,
    word_bits: u16,
) -> ValueDetails {
    let Class::Buffer(ty) = leaves[run.range().start] else {
        unreachable!("a sequence declares its buffer");
    };
    let Holds::Elements(form) = machine.type_(ty).holds else {
        unreachable!("a buffer holds elements");
    };
    (
        form.description(),
        Some(list_bytes(form, word_bits)),
        Some(run),
        "none",
        "slices share a buffer",
    )
}

fn source_name(program: &barb::Program, ty: barb::TypeId) -> &str {
    program.name(program.type_(ty).name)
}

fn source_leaf(program: &Program, class: Class) -> String {
    if let Some(ty) = class.object_type() {
        return program.type_(ty).name.to_string();
    }
    scalar(class, program.word().bits())
}

fn transfer(
    program: &Program,
    class: Class,
    passing: Option<Passing>,
    location: Location,
) -> Transfer {
    let class_name = class.object_type().map_or_else(
        || scalar(class, program.word().bits()),
        |ty| program.type_(ty).name.to_string(),
    );
    Transfer {
        class: class_name,
        passing: if matches!(class, Class::Natural | Class::Cell(_) | Class::Buffer(_)) {
            passing
        } else {
            None
        },
        location,
        representation: match class {
            Class::Frame(_) => "by reference, points into the stack",
            Class::Cell(_) | Class::Buffer(_) => "by reference",
            Class::Natural => "small value or reference",
            Class::Address => "address",
            Class::Word | Class::Bounded(_) => "by value",
        },
    }
}

fn scalar(class: Class, word_bits: u16) -> String {
    match class {
        Class::Natural => "natural".to_owned(),
        Class::Word => "word".to_owned(),
        Class::Address => "address".to_owned(),
        Class::Frame(_) => "frame address".to_owned(),
        Class::Bounded(bounds)
            if bounds.low == 0 && bounds.high == Some(u64::MAX >> (64 - word_bits)) =>
        {
            "word".to_owned()
        }
        Class::Bounded(bounds) => bounds.high.map_or_else(
            || format!("{}..", bounds.low),
            |max| format!("{}..{max}", bounds.low),
        ),
        Class::Cell(_) => "cell reference".to_owned(),
        Class::Buffer(_) => "buffer reference".to_owned(),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct ObservedShape {
    tag: Option<u32>,
    shape: ShapeId,
    storage: CellForm,
}

fn observed_shapes(
    program: &Program,
    plan: &CellPlan,
) -> BTreeMap<TypeId, BTreeSet<ObservedShape>> {
    let mut observed: BTreeMap<TypeId, BTreeSet<_>> = BTreeMap::new();
    for (id, function) in program.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        let storage = CellForm::in_function(&plan.plan, id);
        for (op, results) in program.walk_within(body) {
            let Some((values, shape)) = objects_in(program, *op, results, storage) else {
                continue;
            };
            for value in values.into_iter().flatten() {
                if let Some(ty) = program.class(value).object_type() {
                    let members = &program.type_(ty).members;
                    let types = if members.is_empty() {
                        std::slice::from_ref(&ty)
                    } else {
                        members
                    };
                    for &ty in types {
                        observed.entry(ty).or_default().insert(shape);
                    }
                }
            }
        }
    }
    observed
}

fn objects_in(
    program: &Program,
    op: Op,
    results: &[ValueId],
    storage: CellForm,
) -> Option<([Option<ValueId>; 2], ObservedShape)> {
    let object = |value, tag, shape, storage| {
        Some((
            [Some(value), None],
            ObservedShape {
                tag,
                shape,
                storage,
            },
        ))
    };
    match op {
        Op::Known(known) => {
            let known = program.known(known);
            object(results[0], known.tag, known.shape, CellForm::Static)
        }
        Op::Cell { tag, shape, fields } => object(
            results[0],
            Some(tag),
            shape,
            storage.constructor(!fields.is_empty()),
        ),
        Op::BufferEmpty { shape } => object(results[0], None, shape, CellForm::Static),
        _ => observed_buffer(program, op, results),
    }
}

fn observed_buffer(
    program: &Program,
    op: Op,
    results: &[ValueId],
) -> Option<([Option<ValueId>; 2], ObservedShape)> {
    let (value, other, shape) = match op {
        Op::BufferRoom { shape, .. }
        | Op::BufferRepeat { shape, .. }
        | Op::BufferConcat { shape, .. } => (results[0], None, shape),
        Op::BufferPush { operands, shape }
        | Op::BufferAppend { operands, shape }
        | Op::BufferReplace { operands, shape }
        | Op::BufferMove { operands, shape }
        | Op::BufferReserve { operands, shape } => (program.values(operands)[0], None, shape),
        Op::BufferExtend { operands, shape } | Op::BufferPrepend { operands, shape } => {
            let operands = program.values(operands);
            (operands[0], Some(operands[3]), shape)
        }
        _ => return None,
    };
    Some((
        [Some(value), other],
        ObservedShape {
            tag: None,
            shape,
            storage: CellForm::Counted,
        },
    ))
}

fn describe_shape(
    plan: &CellPlan,
    config: Config,
    holds: Holds,
    shape: ObservedShape,
) -> ObjectShape {
    let packed = &plan.packed[shape.shape.index()];
    let word = u64::from(config.word_bits / 8);
    let mut rejected = Vec::new();
    let (header, tag, reason) = match holds {
        Holds::Elements(form) => {
            let reason = packing_reason(plan.packing[shape.shape.index()], &mut rejected);
            (
                form.header(packed).words() * word,
                "none".to_owned(),
                reason,
            )
        }
        Holds::Cells => cell_shape(plan, config, shape, &mut rejected),
    };
    let habitat = match shape.storage {
        CellForm::Static => "image",
        CellForm::Counted if holds == Holds::Cells && plan.run_sizes.is_ok() => "cell run",
        CellForm::Counted => "heap",
        CellForm::Region | CellForm::NullableRegion => "region",
    };
    let label = shape.tag.map_or_else(
        || format!("{habitat} element"),
        |tag| format!("{habitat} constructor {tag}"),
    );
    ObjectShape {
        label,
        size: packed.size,
        header,
        tag,
        header_fields: header_fields(plan, holds, shape, packed),
        fields: fields(packed, config.word_bits),
        reason,
        rejected,
    }
}

fn packing_reason(packing: Packing, rejected: &mut Vec<Rejection>) -> &'static str {
    match packing {
        Packing::Bits => "bit packing reduces element stride",
        Packing::Bytes(cause) => {
            rejected.push(Rejection {
                form: "bit packing",
                cause,
            });
            "fields have independent byte positions"
        }
    }
}

fn cell_shape(
    plan: &CellPlan,
    config: Config,
    shape: ObservedShape,
    rejected: &mut Vec<Rejection>,
) -> (u64, String, &'static str) {
    let word = u64::from(config.word_bits / 8);
    if shape.storage == CellForm::NullableRegion {
        return (
            0,
            "null or node".to_owned(),
            "empty case is null and the root owns the region",
        );
    }
    rejected.extend(cell_rejections(plan, shape.storage));
    let (tag, reason) = tag_location(plan.tags.header.layout(), config.word_bits);
    let header = match shape.storage {
        CellForm::Region => plan.tags.header.fields() - 2 * word,
        CellForm::Counted if plan.run_sizes.is_ok() => word,
        _ => plan.tags.header.fields(),
    };
    (header, tag, reason)
}

fn cell_rejections(plan: &CellPlan, storage: CellForm) -> impl Iterator<Item = Rejection> {
    let counted = storage == CellForm::Counted;
    [
        ("region", plan.rejected_regions.filter(|_| counted)),
        (
            "cell run",
            plan.run_sizes.as_ref().err().copied().filter(|_| counted),
        ),
        ("tag in address", plan.tags.rejected_address),
        ("tag in size word", plan.tags.rejected_shared),
    ]
    .into_iter()
    .filter_map(|(form, cause)| {
        Some(Rejection {
            form,
            cause: cause?,
        })
    })
}

fn tag_location(layout: Layout, word_bits: u16) -> (String, &'static str) {
    match layout {
        Layout::Address { tag_bits, .. } => (
            format!("in the address (low bits used: {tag_bits})"),
            "program tags and variants fit the aligned address",
        ),
        Layout::Shared {
            size_bits,
            tag_bits,
        } => (
            format!("in the block size word ({tag_bits} bits after {size_bits} size bits)"),
            "tags and variants fit beside the block size",
        ),
        Layout::Apart { part } => (
            format!("in a {}-byte header field", part.bytes(word_bits)),
            "separate header fields hold tags and variants",
        ),
    }
}

fn header_fields(
    plan: &CellPlan,
    holds: Holds,
    shape: ObservedShape,
    packed: &Packed,
) -> &'static str {
    match holds {
        Holds::Elements(form) => form.header(packed).fields(),
        Holds::Cells if shape.storage == CellForm::NullableRegion => "none",
        Holds::Cells if shape.storage == CellForm::Region => {
            if plan.tags.header.is_in_address() {
                "none"
            } else {
                "tag, variant"
            }
        }
        Holds::Cells if shape.storage == CellForm::Counted && plan.run_sizes.is_ok() => "count",
        Holds::Cells => match plan.tags.header.layout() {
            Layout::Address { .. } => "block size, count",
            Layout::Shared { .. } => "block size with tag and variant, count",
            Layout::Apart { .. } => "block size, count, tag, variant",
        },
    }
}

fn fields(packed: &Packed, word_bits: u16) -> Vec<String> {
    packed
        .leaves
        .iter()
        .enumerate()
        .filter_map(|(index, leaf)| {
            if packed.whole_child && index < 3 {
                return (index == 0).then(|| {
                    format!(
                        "whole child buffer at byte {} (start zero, length from header)",
                        leaf.offset
                    )
                });
            }
            for (at, offset, form) in packed.stored_slots() {
                if at == index {
                    return Some(format!(
                        "bounded text at byte {offset} ({} bytes)",
                        form.bytes()
                    ));
                }
                if at + 1 == index {
                    return None;
                }
            }
            Some(leaf_description(*leaf, word_bits))
        })
        .collect()
}

fn leaf_description(leaf: crate::ir::packing::Leaf, word_bits: u16) -> String {
    let Some(width) = leaf.width else {
        return "erased".to_owned();
    };
    let kind = match leaf.kind {
        BUFFER => "buffer",
        CELL => "cell",
        NATURAL => "natural",
        _ => "scalar",
    };
    let load = width.bytes(word_bits);
    let shift = leaf.shift;
    let mask = leaf
        .mask
        .map_or_else(String::new, |bits| format!(", {bits}-bit mask"));
    format!(
        "{kind} at byte {} (load {load} bytes, shift {shift}{mask})",
        leaf.offset
    )
}

const fn list_name(form: ListForm) -> &'static str {
    match form {
        ListForm::Slice => "slice",
    }
}

fn list_bytes(form: ListForm, word_bits: u16) -> u64 {
    form.words() * u64::from(word_bits / 8)
}
