//! Lowers Barb to machine IR, starting from [`lower`].
//!
//! A number gets a fixed width only if its bounds prove that every value fits.
//! A product with many fields is held in a cell, because sharing a cell is
//! cheaper than copying the fields. A slice of a sequence shares the buffer, so
//! dropping a prefix allocates nothing.
//!
//! The arguments of an external function follow the target routine's contract.
//! A byte string, for example, is passed as an address and a length.

mod bit_counts;
use bit_counts::{CountMethod, CountPlan, bits_counted};
mod demand;
pub(super) use demand::Demand;
use demand::field_carried;
mod loops;
use barb::flow::{calls_of, reachable, tail_calls, tails, unbounded_callers};
use loops::float_detected;
use loops::float_here;
use loops::is_intrinsic;
use loops::{written_beside, written_where_called};
mod externals;
use barb::peeled;
pub use externals::barb_target;
use externals::byte_element;
use externals::byte_shaped;
pub(super) use externals::byte_stored;
use externals::contract;
use externals::declared_bounds;
use externals::leaf_names;
use externals::number;
use externals::numbers_element;
use externals::pieces_shaped;
use externals::provided;
mod ascii;
mod byte_equality;
mod calls;
mod constants;
mod construct;
mod emptied;
mod flow;
mod fused;
mod host_calls;
mod matches;
mod ranges;
mod signed;
mod stored;
mod tagged_text;
mod typing;

#[cfg(test)]
use super::data_layout::FLAT_LEAVES;
use super::data_layout::Storage;
use super::{BufferPosition, BufferSlice};
use std::collections::BTreeMap;
use std::rc::Rc;

use barb::index::append_range;

use super::model::{Binary, Class, FunctionId, Relation, ShapeId, ValueId};
use super::program::Program;
use super::validate::validate_between_passes;
use crate::platform::{
    Parameter, Returns, Routine, Routines, WideFloat, describe_classes, describe_parameters,
};

#[path = "lower/alike.rs"]
mod alike;
#[path = "lower/constant_calls.rs"]
mod constant_calls;
#[path = "lower/modular_powers.rs"]
mod modular_powers;

#[cfg(test)]
#[path = "lower/tests.rs"]
mod tests;

/// Lowers an optimized Barb program to machine IR for the target that
/// `routines` describe.
///
/// # Errors
///
/// Returns an error if the program can't satisfy a routine's contract.
pub fn lower(optimized: &barb::Optimized, routines: &Routines) -> Result<Program, String> {
    lower_reporting(optimized, routines, None)
}

pub(crate) fn lower_reporting(
    optimized: &barb::Optimized,
    routines: &Routines,
    report: Option<&mut super::Report>,
) -> Result<Program, String> {
    let program = optimized.program();
    let facts = optimized.facts();
    let entry = program.entry();
    let demand = Demand::discover(program, facts, routines, entry, report.is_some())?;
    let stored = super::data_layout::StoredLists::choose(
        program,
        facts,
        &demand.carries,
        routines.word(),
        routines.length().high,
    );
    let demand = demand.with_bounded_fields(&stored)?;
    let (mut machine, main) = entry_program(program, &demand, routines)?;
    let declared = declare(&demand, &mut machine, main)?;
    annotate_functions(
        optimized,
        &demand,
        &declared.callees,
        &mut machine,
        stored.has_bounded(),
    );
    if let Some(report) = report {
        super::data_layout::describe_values(report, &demand, &machine, routines.word());
        describe_functions(optimized, &declared.callees, &machine, report);
        report.note_host_reads(program, &optimized.host_reads());
        report.stored_lists = stored.describe(program);
    }

    let unread = barb::FloatRanges::default();
    let splits = splits(optimized, &declared.callees).unwrap_or(&unread);
    let lowering = lowering(demand, splits, routines, declared, &mut machine, &stored);
    let mut batch = machine.batch();
    for ids in lowered_functions(program, &lowering.callees) {
        if let Some(body) = program.function(ids.source).body() {
            lowering.function(&mut batch, ids, body)?;
        }
    }
    validate_between_passes(&machine)?;
    Ok(constant_calls::replace_constant_calls(&machine))
}

fn annotate_functions(
    optimized: &barb::Optimized,
    demand: &Demand,
    callees: &[Callee],
    machine: &mut Program,
    bounded_text: bool,
) {
    let program = optimized.program();
    let facts = optimized.facts();
    for FunctionIds {
        source,
        machine: id,
    } in lowered_functions(program, callees)
    {
        let function = &mut machine.functions[id];
        function.tree_role = Some(facts.tree_role(source));
        function.contract.prepends_decimal = facts.prepends_decimal(program, source);
        // Only bounded text uses this fact, and finding it takes further
        // analysis. Other targets skip that work.
        function.contract.returns_piece =
            bounded_text && !optimized.returned_pieces(source).is_empty();
        if facts.pure(source) && matches!(function.returns, super::Returns::Values(_)) {
            function.contract.effects = if facts.returns(source) {
                super::Effects::Inert
            } else {
                super::Effects::MayHang
            };
        }
        if let Some(place) = program.written(source) {
            machine.note_written(id, place);
            let written = demand
                .parameters(source)
                .enumerate()
                .flat_map(|(index, layout)| {
                    std::iter::repeat_n(
                        program.source_parameter(source, index),
                        layout.map_or(0, |value| classes(&demand.leaves, &value).len()),
                    )
                });
            machine.note_parameters(id, written);
        }
    }
}

fn describe_functions(
    optimized: &barb::Optimized,
    callees: &[Callee],
    machine: &Program,
    report: &mut super::Report,
) {
    let program = optimized.program();
    for (id, callee) in program.function_ids().zip(callees) {
        let function = program.function(id);
        if function.body().is_none() {
            continue;
        }
        let name = match *callee {
            Callee::Function(machine_id)
            | Callee::Detected {
                fallback:
                    fused::Fallback {
                        body: machine_id, ..
                    },
                ..
            }
            | Callee::Truncation {
                fallback: machine_id,
                ..
            } => machine.name(machine.functions[machine_id].name),
            Callee::Inline { .. } if !optimized.returned_pieces(id).is_empty() => {
                program.name(function.name)
            }
            _ => continue,
        };
        report.note_function(optimized, id, name);
    }
}

/// Returns the ranges of the program's floats, if the error of a product may be
/// computed without a fused multiply-add. Nothing else reads them, and finding
/// them takes a walk of the program.
fn splits<'a>(optimized: &'a barb::Optimized, callees: &[Callee]) -> Option<&'a barb::FloatRanges> {
    callees
        .iter()
        .any(|callee| {
            matches!(callee, Callee::Detected { float, .. }
                if float.operation == barb::float::Operation::ProductError)
        })
        .then(|| optimized.float_ranges())
}

fn lowering<'a>(
    demand: Demand<'a>,
    splits: &'a barb::FloatRanges,
    routines: &Routines,
    Declared { callees, beside }: Declared,
    machine: &mut Program,
    stored: &'a super::data_layout::StoredLists,
) -> Lowering<'a> {
    let mut lowering = Lowering {
        floats: routines.floats(),
        wide_not_above: routines
            .wide_float(WideFloat::NotAbove)
            .filter(|_| demand.facts.compares_floats(barb::float::Format::Binary64))
            .map(|routine| declare_inert(routine, machine)),
        word_bytes: u64::from(routines.word() / 8),
        barb: demand.program,
        facts: demand.facts,
        splits,
        carries: demand.carries,
        leaves: demand.leaves,
        sequences: demand.sequences.into_values().collect(),
        takes: demand.takes,
        callees,
        byte_equalities: std::cell::RefCell::default(),
        byte_tables: std::cell::RefCell::default(),
        stored,
        dense_tags: demand.dense_tags,
        emptied: emptied::Emptied::default(),
        byte_owners: std::cell::RefCell::default(),
        byte_views: std::cell::RefCell::default(),
        error: std::cell::RefCell::default(),
        formed_calls: std::cell::RefCell::default(),
        looping: std::cell::RefCell::default(),
        round: std::cell::RefCell::default(),
        onward: std::cell::RefCell::default(),
        beside,
    };
    lowering.emptied = emptied::Emptied::of(&lowering);
    lowering
}

fn entry_program(
    program: &barb::Program,
    demand: &Demand,
    routines: &Routines,
) -> Result<(Program, FunctionId), String> {
    let entry = program.entry();
    let params = demand.named_params(entry);
    let borrowed = borrow_parameters(&params);
    let (mut machine, main) =
        Program::new_with_params(program.name(program.function(entry).name), &borrowed);
    machine.placed.places = program.places().clone();
    machine.bind_word(super::WordWidth::new(routines.word()))?;
    if routines.floats() {
        machine.compared_floats = routines.word();
    }
    for declared in &demand.types {
        match declared {
            typing::Declared::Built { name, holds } => machine.declare_type(name, *holds),
            typing::Declared::Slot { members } => machine.declare_slot(members),
        };
    }
    Ok((machine, main))
}

/// Declares a routine without side effects, so a call can be removed if its
/// result is unused.
fn declare_inert(routine: &Routine, machine: &mut Program) -> FunctionId {
    let id = routine.declare(machine);
    machine.mark_inert(id);
    id
}

/// Lowers a program without optimizing it, so a test can use a shape that
/// Barb's passes would rewrite.
#[cfg(test)]
pub(crate) fn lower_built(program: &barb::Program, routines: &Routines) -> Result<Program, String> {
    lower(&built(program, routines), routines)
}

#[cfg(test)]
pub(crate) fn built(program: &barb::Program, routines: &Routines) -> barb::Optimized {
    barb::test_support::unoptimized(program.clone(), &barb_target(program, routines))
}

#[derive(PartialEq, Eq)]
struct NamedParameter {
    name: String,
    class: Class,
}

#[derive(Clone, Copy)]
struct FunctionIds {
    source: barb::FnId,
    machine: FunctionId,
}

fn lowered_functions<'a>(
    program: &barb::Program,
    callees: &'a [Callee],
) -> impl Iterator<Item = FunctionIds> + 'a {
    program
        .function_ids()
        .zip(callees)
        .filter_map(|(source, callee)| {
            Some(FunctionIds {
                source,
                machine: callee.lowered_body()?,
            })
        })
}

fn borrow_parameters(params: &[NamedParameter]) -> Vec<(&str, Class)> {
    params
        .iter()
        .map(|param| (param.name.as_str(), param.class))
        .collect()
}

#[derive(Clone, Copy)]
struct Known {
    value: barb::ConstId,
    skip: Option<barb::Atom>,
}

/// A value known at compile time, which the image can store.
#[derive(Clone)]
enum Fact {
    Bytes(Known),
    Formed(Rc<Formed>),
    Ascii,
}

impl Fact {
    const fn bytes(&self) -> Option<Known> {
        match self {
            Self::Bytes(known) => Some(*known),
            Self::Formed(_) | Self::Ascii => None,
        }
    }
}

impl Callee {
    /// The machine function that holds the lowered body of a source function.
    const fn lowered_body(&self) -> Option<FunctionId> {
        match *self {
            Self::Function(id)
            | Self::Detected {
                fallback: fused::Fallback { body: id, .. },
                ..
            }
            | Self::Truncation { fallback: id, .. } => Some(id),
            _ => None,
        }
    }
}

enum Formed {
    Constant(barb::ConstId),
    Leaves(Rc<[super::KnownLeaf]>),
    Pushed {
        element: Vec<super::KnownLeaf>,
        rest: Rc<Self>,
        len: u64,
    },
}

/// A long list literal is a long chain of pushes. The drop that Rust generates
/// would use a stack frame for each element, so this one unlinks the chain in a
/// loop.
impl Drop for Formed {
    fn drop(&mut self) {
        let unlinked = || Rc::new(Self::Leaves(Rc::from([])));
        let Self::Pushed { rest, .. } = self else {
            return;
        };
        let mut rest = std::mem::replace(rest, unlinked());
        while let Some(mut formed) = Rc::into_inner(rest) {
            let Self::Pushed { rest: next, .. } = &mut formed else {
                return;
            };
            rest = std::mem::replace(next, unlinked());
        }
    }
}

/// How calls to a source function are lowered. There is one entry for each
/// source function, and an intrinsic needs no machine function.
#[derive(Clone)]
enum Callee {
    Unreachable,
    Instruction(barb::Operation),
    Float(barb::float::Float),
    /// The target's routine for an operation on floats that are wider than a
    /// word.
    WideFloat(FunctionId),
    /// A float operation that needs a fused multiply-add, on a target that
    /// lacks the instruction or has it only on some processors.
    Detected {
        float: barb::float::Float,
        fallback: fused::Fallback,
    },
    /// A definition recognized as a truncation. The target's instruction
    /// computes it if the integer part fits in a signed word. Otherwise
    /// `fallback`, the lowered definition, does.
    Truncation {
        format: barb::float::Format,
        fallback: FunctionId,
    },
    Rotation(barb::Rotation),
    Count(barb::BitCount, CountPlan),
    Tags(barb::TagConversion),
    Sequence(barb::SequenceOperation),
    Function(FunctionId),
    TooLong(FunctionId),
    NeverCalled(FunctionId),
    /// The conversion to a length, with the target's maximum and the function
    /// that exits when a length exceeds it.
    AsLength(Option<(u64, FunctionId)>),
    Inline {
        params: Vec<Class>,
        returns: Vec<Class>,
    },
    External {
        id: FunctionId,
        routine: Routine,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HostArgument {
    Value(Class),
    Bytes,
    Pieces,
}

/// How each function is called, and which is written beside it.
struct Declared {
    callees: Vec<Callee>,
    beside: Vec<Option<barb::FnId>>,
}

fn describe_host_arguments(arguments: &[HostArgument]) -> String {
    if arguments.is_empty() {
        return "nothing".to_owned();
    }
    arguments
        .iter()
        .map(|arguments| match arguments {
            HostArgument::Bytes => "a byte string".to_owned(),
            HostArgument::Pieces => "a list of byte strings".to_owned(),
            HostArgument::Value(class) => describe_classes(std::slice::from_ref(class)),
        })
        .collect::<Vec<_>>()
        .join(" and ")
}

#[expect(
    clippy::too_many_lines,
    reason = "one dispatch over demanded declarations and their contracts"
)]
fn declare(
    demand: &Demand<'_>,
    machine: &mut Program,
    main: FunctionId,
) -> Result<Declared, String> {
    let entry = demand.program.entry();
    let routines = demand.routines;
    let (program, facts) = (demand.program, demand.facts);
    let mut too_long = None;
    let mut never = None;
    let mut available = None;
    let mut written = written_where_called(demand, entry);
    let beside = written_beside(demand, entry, &written);
    for id in beside.iter().flatten() {
        written[id.index()] = true;
    }
    let declare_one = |id: barb::FnId| {
        if id == entry {
            return Ok(Callee::Function(main));
        }
        if !demand.reached[id.index()] {
            return Ok(Callee::Unreachable);
        }
        if let Some(operation) = facts.operation(id) {
            return Ok(Callee::Instruction(operation));
        }
        if let Some(rotation) = facts.rotation(id) {
            return Ok(Callee::Rotation(rotation));
        }
        if let Some(conversion) = facts.tag_conversion(id) {
            return Ok(Callee::Tags(conversion));
        }
        if let Some(float) = float_here(facts, routines, id) {
            let callee = routines
                .wide_float(WideFloat::Operation(float.operation))
                .filter(|_| float.format.bits() > routines.word())
                .map_or(Callee::Float(float), |routine| {
                    Callee::WideFloat(declare_inert(routine, machine))
                });
            return Ok(callee);
        }
        if let Some(count) = facts.bit_count(id) {
            let method = if routines.counts().has(count.count) {
                CountMethod::Native
            } else {
                CountMethod::Software
            };
            return Ok(Callee::Count(
                count,
                CountPlan {
                    word: routines.word(),
                    method,
                },
            ));
        }
        if let Some(operation) = facts.sequence_operation(id) {
            return Ok(Callee::Sequence(operation));
        }
        let function = program.function(id);
        let name = program.name(function.name);
        let returns = demand.results(id);
        if written[id.index()] {
            let mut params = Vec::new();
            for layout in demand.parameters(id).flatten() {
                params.extend_from_slice(classes(&demand.leaves, &layout));
            }
            return Ok(Callee::Inline { params, returns });
        }
        Ok(match function.definition {
            barb::Definition::Body(_) => {
                let named = demand.named_params(id);
                let named = borrow_parameters(&named);
                let lowered = if uninhabited(program, function.result) {
                    machine.declare_never_named(name, &named)
                } else {
                    machine.declare_named(name, &named, &returns)
                };
                if let Some(format) = facts
                    .truncation(id)
                    .filter(|format| routines.truncates() && format.bits() <= routines.word())
                {
                    return Ok(Callee::Truncation {
                        format,
                        fallback: lowered,
                    });
                }
                float_detected(facts, routines, id).map_or(Callee::Function(lowered), |float| {
                    let available =
                        (routines.fused() == crate::platform::Fused::Detected).then(|| {
                            *available.get_or_insert_with(|| {
                                let routine = routines
                                    .get(crate::platform::FMA_AVAILABLE)
                                    .expect("a target that detects fma asks for it");
                                declare_inert(routine, machine)
                            })
                        });
                    let wide = (float.format.bits() > routines.word()).then(|| {
                        let mut routine = |operation| {
                            let routine = routines
                                .wide_float(WideFloat::Operation(operation))
                                .expect("a target with wide floats has their routines");
                            declare_inert(routine, machine)
                        };
                        fused::WideRoutines {
                            add: routine(barb::float::Operation::Add),
                            sub: routine(barb::float::Operation::Sub),
                            mul: routine(barb::float::Operation::Mul),
                        }
                    });
                    Callee::Detected {
                        float,
                        fallback: fused::Fallback {
                            body: lowered,
                            available,
                            wide,
                        },
                    }
                })
            }
            barb::Definition::External { symbol, .. } => {
                if let Some(intrinsic) = program.intrinsic(id) {
                    let mut fail = || *too_long.get_or_insert_with(|| out_of_room(machine));
                    return Ok(match intrinsic {
                        barb::Intrinsic::TooLong => Callee::TooLong(fail()),
                        barb::Intrinsic::AsLength => {
                            Callee::AsLength(routines.length().high.map(|most| (most, fail())))
                        }
                    });
                }
                let outside = program.name(symbol);
                let required = contract(program, routines, id)?;
                // No reachable call gives bounds for this routine's parameters.
                if !facts.is_called(id) {
                    let fail = *never.get_or_insert_with(|| exit_with(machine, "never.called", 70));
                    return Ok(Callee::NeverCalled(fail));
                }
                let host_args = demand.host_arguments(id, &required)?;
                provided(&required, &host_args, &returns, machine.word()).map_err(|error| {
                    let culprits: Vec<_> = unbounded_callers(program, facts, id)
                        .into_iter()
                        .map(|caller| format!("`{}`", program.name(program.function(caller).name)))
                        .collect();
                    if culprits.is_empty() {
                        error
                    } else {
                        let verb = if culprits.len() == 1 {
                            "passes"
                        } else {
                            "pass"
                        };
                        format!(
                            "{error}\nnote: no bound was found for what {} {verb} it",
                            culprits.join(", ")
                        )
                    }
                })?;
                if required.can_return() == uninhabited(program, function.result) {
                    return Err(format!(
                        "`{outside}` disagrees with `{name}` about returning"
                    ));
                }
                let taken = demand.host_parameter_names(id);
                let borrowed: Vec<_> = taken.iter().map(String::as_str).collect();
                Callee::External {
                    id: required.declare_named(machine, &borrowed),
                    routine: required,
                }
            }
        })
    };
    let callees = program
        .function_ids()
        .map(declare_one)
        .collect::<Result<_, _>>()?;
    Ok(Declared { callees, beside })
}

/// Declares a function that exits with status 2, as an allocation that is too
/// large does.
pub(super) fn out_of_room(machine: &mut Program) -> FunctionId {
    exit_with(machine, "seq.too_long", 2)
}

fn exit_with(machine: &mut Program, name: &str, status: u64) -> FunctionId {
    let exit = machine.external("exit!", &[Class::Word], super::Returns::Never);
    let fail = machine.declare_never(name, &[]);
    machine.define(fail, |b, _| {
        let status = b.constant(Class::Word, status);
        b.call(exit, &[status]);
    });
    fail
}

/// The number of kinds of class that hold a claim: naturals, buffers and cells.
/// A sum held by value has its numbers first, and then its slots for these
/// kinds in that order.
const COUNTED: usize = 3;

/// The position of `class` among the kinds that [`COUNTED`] lists.
const fn counted(class: Class) -> Option<usize> {
    match class {
        Class::Natural => Some(0),
        Class::Buffer(_) => Some(1),
        Class::Cell(_) => Some(2),
        Class::Word | Class::Bounded(_) | Class::Address | Class::Frame(_) => None,
    }
}

/// Returns whether `index` is always in bounds, because its maximum is below
/// the minimum length.
fn below(b: &super::Builder, index: ValueId, len: ValueId) -> bool {
    let most = b.class(index).facts().and_then(|facts| facts.high);
    let least = b.class(len).facts().map(|facts| facts.low);
    matches!((most, least), (Some(most), Some(least)) if most < least)
}

/// Keep source positions even for erased and unused arguments. Intrinsics
/// need argument shapes, but may have no inferred parameter bounds.
fn parameter_layouts<'a>(
    program: &'a barb::Program,
    carries: &'a [Storage],
    takes: &'a [bool],
    id: barb::FnId,
    bounds: impl Iterator<Item = barb::Bounds> + 'a,
) -> impl Iterator<Item = Option<Carried>> + 'a {
    program
        .params(id)
        .iter()
        .zip(takes)
        .zip(bounds)
        .map(|((&ty, &used), bounds)| {
            if used {
                carries[ty.index()].representation(bounds)
            } else {
                None
            }
        })
}

impl Storage {
    fn carried(self) -> bool {
        self.representation(barb::Bounds::ANY).is_some()
    }

    fn representation(self, bounds: barb::Bounds) -> Option<Carried> {
        match self {
            Self::Scalar | Self::Exact => Some(Carried::One(width(bounds))),
            Self::Cell(ty) => Some(Carried::One(Class::Cell(ty))),
            Self::Flat(leaves)
            | Self::Tagged(leaves)
            | Self::Signed(leaves)
            | Self::Seq(leaves) => Some(Carried::Flat(leaves)),
            Self::Erased => None,
            Self::Undemanded => panic!("a lowered type must have been demanded"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Carried {
    One(Class),
    Flat(barb::Range),
}

fn classes<'a>(leaves: &'a [Class], carried: &'a Carried) -> &'a [Class] {
    match carried {
        Carried::One(class) => std::slice::from_ref(class),
        Carried::Flat(run) => &leaves[run.range()],
    }
}

#[derive(Clone, Debug)]
enum LoweredValue {
    One(ValueId),
    Flat {
        leaves: barb::Range,
        values: Rc<[ValueId]>,
    },
}

impl LoweredValue {
    fn from_slice(b: &super::Builder, leaves: barb::Range, slice: BufferSlice) -> Self {
        Self::list(leaves, b.list_form(slice.buffer), slice)
    }

    fn list(leaves: barb::Range, form: super::ListForm, slice: BufferSlice) -> Self {
        Self::Flat {
            leaves,
            values: form.pack(slice.buffer, slice.start, slice.len),
        }
    }

    fn of(carried: Carried, values: &[ValueId]) -> Self {
        match carried {
            Carried::One(_) => Self::One(values[0]),
            Carried::Flat(leaves) => Self::Flat {
                leaves,
                values: values.into(),
            },
        }
    }

    fn values(&self) -> &[ValueId] {
        match self {
            Self::One(value) => std::slice::from_ref(value),
            Self::Flat { values, .. } => values,
        }
    }

    fn one(&self) -> ValueId {
        match self {
            Self::One(value) => *value,
            Self::Flat { .. } => panic!("a scalar or a cell, not a flat product"),
        }
    }

    fn leaves(&self) -> barb::Range {
        match self {
            Self::Flat { leaves, .. } => *leaves,
            Self::One(_) => panic!("a product or a sequence, not one value"),
        }
    }

    fn carried(&self, b: &super::Builder) -> Carried {
        match self {
            Self::One(value) => Carried::One(b.class(*value)),
            Self::Flat { leaves, .. } => Carried::Flat(*leaves),
        }
    }
}

fn width(bounds: barb::Bounds) -> Class {
    // Keeping the full range lets later passes prove that a width change
    // preserves the value. Zero is still a scalar here. The target decides how
    // it is stored and passed.
    if bounds.width().is_some() {
        Class::Bounded(bounds)
    } else {
        Class::Natural
    }
}

/// The non-recursive field of a sequence's push constructor.
fn element_field(program: &barb::Program, id: barb::TypeId) -> Option<(barb::CtorId, usize)> {
    let barb::TypeShape::Sequence {
        push, recursive, ..
    } = barb::type_shape(program, id)
    else {
        return None;
    };
    Some((push, 1 - recursive))
}

fn uninhabited(program: &barb::Program, id: barb::TypeId) -> bool {
    barb::type_shape(program, id) == barb::TypeShape::Uninhabited
}

/// Returns whether no constructor of the type has fields, and there are at
/// least two, as in `Bool`.
///
/// A value of such a type is held as its tag, in one word. A type with a single
/// constructor and no fields is erased, because it has only one value.
fn tagged(program: &barb::Program, id: barb::TypeId) -> bool {
    barb::type_shape(program, id) == barb::TypeShape::Enumeration
}

/// Returns the known object `id` as `class`.
///
/// A cell without fields is written as an ordinary cell instead of a reference
/// to the image. A region can store such a cell as a null pointer, and it can't
/// do that with an object in the image. The cell is the same in every type of a
/// slot, because it has no fields.
fn known_object(b: &mut super::Builder, id: super::KnownId, class: Class) -> ValueId {
    let known = b.known_of(id);
    if let Some(tag) = known.tag
        && known.leaves.is_empty()
    {
        let shape = known.shape;
        let ty = class
            .object_type()
            .expect("a known object is a cell or a buffer");
        return b.cell(b.built_type(ty), tag, shape, &[]);
    }
    b.push_known(id, class)
}

/// The result of an expression. `Nothing` returns normally without a value, and
/// `Never` doesn't return.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReturnValue<T> {
    Value(T),
    Nothing,
    Never,
}

impl<T> From<Option<T>> for ReturnValue<T> {
    fn from(value: Option<T>) -> Self {
        value.map_or(Self::Nothing, Self::Value)
    }
}

impl<T> ReturnValue<T> {
    fn into_option(self) -> Option<T> {
        match self {
            Self::Value(value) => Some(value),
            Self::Nothing | Self::Never => None,
        }
    }

    /// Joins two paths. If one never returns, the join has the other's result.
    fn or(self, other: Self) -> Self {
        match self {
            Self::Never => other,
            lowered => lowered,
        }
    }

    fn map<U>(self, map_value: impl FnOnce(T) -> U) -> ReturnValue<U> {
        match self {
            Self::Value(value) => ReturnValue::Value(map_value(value)),
            Self::Nothing => ReturnValue::Nothing,
            Self::Never => ReturnValue::Never,
        }
    }
}

/// Converts `arg` to `required` if its class doesn't already fit.
fn met(b: &mut super::Builder, arg: ValueId, required: Class) -> ValueId {
    if b.fits(b.class(arg), required) {
        arg
    } else {
        b.convert(required, arg)
    }
}

/// Returns the result of a join of two paths. Paths that return a value agree
/// on its type.
fn widest(
    word: super::WordWidth,
    lowered: ReturnValue<Carried>,
    other: ReturnValue<Carried>,
) -> ReturnValue<Carried> {
    match (lowered.into_option(), other.into_option()) {
        (Some(Carried::One(lowered)), Some(Carried::One(other))) => {
            ReturnValue::Value(Carried::One(word.widest(lowered, other)))
        }
        (Some(flat @ Carried::Flat(_)), Some(Carried::Flat(_))) => ReturnValue::Value(flat),
        (Some(_), Some(_)) => unreachable!("all arms of a match must return the same type"),
        _ => lowered.or(other),
    }
}

/// An arm of a match on a tag. `suffix` is the join of its result with the
/// results of all the arms after it.
struct TagArm {
    arm: barb::Arm,
    result: ReturnValue<Carried>,
    suffix: ReturnValue<Carried>,
}

// Joining each suffix separately keeps the inner joins as narrow as their own
// arms allow.
fn tag_plan(
    word: super::WordWidth,
    arms: impl Iterator<Item = barb::Arm>,
    mut result: impl FnMut(barb::Arm) -> ReturnValue<Carried>,
) -> Vec<TagArm> {
    let mut planned: Vec<_> = arms
        .map(|arm| {
            let result = result(arm);
            TagArm {
                arm,
                result,
                suffix: result,
            }
        })
        .collect();
    let mut suffix = ReturnValue::Never;
    for arm in planned.iter_mut().rev() {
        suffix = widest(word, arm.result, suffix);
        arm.suffix = suffix;
    }
    planned
}

/// Yields an arm's result. An arm that never returns yields nothing.
fn yielded(b: &mut super::Builder, result: ReturnValue<LoweredValue>, classes: &[Class]) {
    match result {
        ReturnValue::Value(lowered) => {
            let values: Vec<_> = lowered
                .values()
                .iter()
                .zip(classes)
                .map(|(&value, &class)| {
                    // The join's class holds every returned value, even if this
                    // value's own class also allows wider values from other
                    // paths.
                    if matches!(
                        (b.class(value), class),
                        (Class::Bounded(_), Class::Bounded(_))
                    ) && !b.fits(b.class(value), class)
                    {
                        b.fit_word(class, value)
                    } else {
                        met(b, value, class)
                    }
                })
                .collect();
            b.yield_(&values);
        }
        ReturnValue::Nothing => b.yield_(&[]),
        ReturnValue::Never => (),
    }
}

/// A function that is lowered as a loop. A tail call inside a nested loop can
/// continue the enclosing function's loop.
struct LoopBody {
    body: barb::Body,
    tails: Vec<barb::ExprId>,
    nested: Vec<barb::FnId>,
    beside: Option<barb::FnId>,
}

struct Round {
    id: barb::FnId,
    nested: Vec<barb::FnId>,
    params: Vec<Class>,
    destination: ReturnTo,
}

#[derive(Clone)]
enum ReturnTo {
    Entry,
    Function(Vec<Class>),
    Count(Class),
}

/// Returns `result` from the function. The entry's result is the exit status,
/// which must fit in a word. A result that might not fit is an error, and it is
/// never cut to a word.
fn returned(
    b: &mut super::Builder,
    result: ReturnValue<LoweredValue>,
    destination: &ReturnTo,
) -> Result<(), String> {
    match (result, destination) {
        (ReturnValue::Value(lowered), ReturnTo::Entry) => {
            let &[result] = lowered.values() else {
                return Err(
                    "the entry's result is a product, but its exit status is one word".to_owned(),
                );
            };
            if b.class(result) == Class::Natural {
                return Err(
                    "the entry's result is unbounded, but its exit status must fit a word"
                        .to_owned(),
                );
            }
            if !b.class(result).fits(Class::Word, b.word()) {
                return Err("the entry's result can be more than its exit status holds".to_owned());
            }
            b.ret(&[result]);
        }
        (ReturnValue::Value(lowered), ReturnTo::Function(classes)) => {
            let values: Vec<_> = lowered
                .values()
                .iter()
                .zip(classes)
                .map(|(&value, &class)| met(b, value, class))
                .collect();
            b.ret(&values);
        }
        (ReturnValue::Value(lowered), ReturnTo::Count(class)) => {
            returned_count(b, lowered.one(), *class);
        }
        (ReturnValue::Nothing, ReturnTo::Entry) => {
            let status = b.constant(Class::Word, 0);
            b.ret(&[status]);
        }
        (ReturnValue::Nothing, ReturnTo::Function(_) | ReturnTo::Count(_)) => b.ret(&[]),
        (ReturnValue::Never, _) => (),
    }
    Ok(())
}

fn returned_count(b: &mut super::Builder, value: ValueId, class: Class) {
    let actual = b.class(value);
    let fit = if matches!(actual, Class::Word | Class::Bounded(_))
        && !b.fits(actual, class)
        && class.width().is_some_and(|bits| (33..64).contains(&bits))
    {
        b.fit_word(class, value)
    } else {
        met(b, value, class)
    };
    b.ret(&[fit]);
}

#[derive(Clone, Copy)]
struct CallSite {
    function: barb::FnId,
    arguments: barb::Range,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrependOrder {
    Forward,
    Reverse,
}

struct RoutineArgument {
    atom: barb::Atom,
    ty: barb::TypeId,
}

struct Lowering<'a> {
    /// Whether the target has instructions that compare floats. If it doesn't,
    /// floats are compared by their bit patterns.
    floats: bool,
    /// The routine that compares binary64 values on a target whose word is
    /// narrower than 64 bits.
    wide_not_above: Option<FunctionId>,
    word_bytes: u64,
    barb: &'a barb::Program,
    facts: &'a barb::Facts,
    /// The ranges of the program's floats. They show which products have a
    /// rounding error that an exact split can compute.
    splits: &'a barb::FloatRanges,
    carries: Vec<Storage>,
    leaves: Vec<Class>,
    /// The leaves of every sequence held, with one run for each buffer type.
    sequences: Vec<barb::Range>,
    takes: Vec<Vec<bool>>,
    callees: Vec<Callee>,
    byte_equalities: std::cell::RefCell<BTreeMap<super::TypeId, FunctionId>>,
    byte_tables: std::cell::RefCell<BTreeMap<[u8; 256], super::DataId>>,
    stored: &'a super::data_layout::StoredLists,
    dense_tags: tagged_text::DenseTags,
    emptied: emptied::Emptied,
    byte_views: std::cell::RefCell<BTreeMap<ValueId, stored::ViewOwner>>,
    byte_owners: std::cell::RefCell<BTreeMap<super::TypeId, FunctionId>>,
    /// The first layout error. The callbacks that build regions can't return an
    /// error, so it is recorded here and returned later.
    error: std::cell::RefCell<Option<String>>,
    /// Cached results of calls to functions without parameters. An entry is
    /// `None` if the result can't be stored in the image.
    formed_calls: std::cell::RefCell<rustc_hash::FxHashMap<barb::FnId, Option<Rc<Formed>>>>,
    looping: std::cell::RefCell<Vec<barb::ExprId>>,
    round: std::cell::RefCell<Vec<Round>>,
    onward: std::cell::RefCell<Vec<barb::ExprId>>,
    /// The function that is written beside each one. See [`written_beside`].
    beside: Vec<Option<barb::FnId>>,
}

/// The value of each source local, or `None` if it carries nothing.
type Locals = [Option<LoweredValue>];

impl Lowering<'_> {
    /// Returns the type of the cells that hold values of `ty`.
    fn cells(&self, ty: barb::TypeId) -> super::TypeId {
        match self.carries[ty.index()] {
            Storage::Cell(cells) => cells,
            _ => unreachable!("a type held as a cell"),
        }
    }

    /// Returns the type of the buffer that holds a sequence of `ty`.
    fn buffer(&self, ty: barb::TypeId) -> super::TypeId {
        let Storage::Seq(run) = self.carries[ty.index()] else {
            unreachable!("a type held as a sequence");
        };
        self.leaves[run.range()][0]
            .object_type()
            .expect("a sequence's first leaf is its buffer")
    }

    /// Replaces a sequence's length with a constant if range analysis knows it
    /// exactly.
    ///
    /// Questions such as whether an index is in bounds can then be answered
    /// here. If only a range is known, the length stays a word. Converting it
    /// to a narrower class would cost more than the answers save.
    fn known_length(
        &self,
        b: &mut super::Builder,
        lowered: LoweredValue,
        count: barb::Bounds,
    ) -> LoweredValue {
        let LoweredValue::Flat { leaves, values } = &lowered else {
            return lowered;
        };
        // This target can't hold a sequence with a length that doesn't fit in a
        // word.
        if !self.sequences.contains(leaves)
            || count.high != Some(count.low)
            || !Class::Bounded(count).fits(Class::Word, b.word())
        {
            return lowered;
        }
        let len = b.constant(Class::Bounded(count), count.low);
        let slice = b.list_slice(values);
        let form = b.list_form(slice.buffer);
        LoweredValue::list(*leaves, form, BufferSlice { len, ..slice })
    }

    fn binding_length(
        &self,
        b: &mut super::Builder,
        binding: barb::ExprId,
        value: LoweredValue,
    ) -> LoweredValue {
        let bounds = self.facts.expression_bounds(binding);
        if self.word_bytes == 8
            && bounds.low != 0
            && bounds.high == Some(bounds.low)
            && let barb::Expr::Call(function, _) = self.barb.expr(binding)
            && matches!(self.callees[function.index()], Callee::Function(_))
            && self.facts.result_bounds(function) != bounds
            && let LoweredValue::Flat { leaves, .. } = &value
            && self.sequences.contains(leaves)
            && self.is_byte_sequence(self.barb.function(function).result)
        {
            let slice = b.list_slice(value.values());
            let len = b.fit_word(Class::Bounded(bounds), slice.len);
            let form = b.list_form(slice.buffer);
            return LoweredValue::list(*leaves, form, BufferSlice { len, ..slice });
        }
        self.known_length(b, value, bounds)
    }

    fn is_sequence(&self, ty: barb::TypeId) -> bool {
        matches!(self.carries[ty.index()], Storage::Seq(_))
    }

    fn arithmetic(&self) -> super::WordWidth {
        let bits = u16::try_from(self.word_bytes * 8).expect("a word's width");
        super::WordWidth::new(bits)
    }

    /// Returns the class of a value of `ty` with these bounds. Two scalars of
    /// the same type can have different widths.
    fn carried(&self, ty: barb::TypeId, bounds: barb::Bounds) -> Carried {
        self.carries[ty.index()]
            .representation(bounds)
            .expect("a carried type has a class")
    }

    fn classes<'a>(&'a self, carried: &'a Carried) -> &'a [Class] {
        classes(&self.leaves, carried)
    }

    fn join(&self, result: ReturnValue<Carried>) -> Vec<Class> {
        result
            .into_option()
            .map_or_else(Vec::new, |carried| self.classes(&carried).to_vec())
    }

    fn field_carried(&self, ctor: barb::CtorId, at: usize) -> Option<Carried> {
        field_carried(self.barb, self.facts, &self.carries, ctor, at)
    }

    /// Returns the shape of a cell of `ctor`: the leaves of each field that
    /// carries anything, in order.
    fn cell_shape(&self, b: &mut super::Builder, ctor: barb::CtorId) -> ShapeId {
        if self.stored.has_bounded() {
            return self.stored_shape(b, ctor, 0..self.barb.fields(ctor).len());
        }
        let leaves: Vec<Class> = self
            .fields_carried(ctor)
            .flatten()
            .flat_map(|carried| self.classes(&carried).to_vec())
            .collect();
        b.shape(&leaves)
    }

    /// Returns the shape of an element of the sequence that `push` builds.
    /// `element` is the index of the field that holds the element.
    fn element_shape(&self, b: &mut super::Builder, push: barb::CtorId, element: usize) -> ShapeId {
        if self.stored.has_bounded() || self.one_tag(push, element) {
            return self.stored_shape(b, push, element..element + 1);
        }
        let leaves = self
            .field_carried(push, element)
            .map(|carried| self.classes(&carried).to_vec())
            .unwrap_or_default();
        b.shape(&leaves)
    }

    fn sequence_shape(&self, b: &mut super::Builder, ty: barb::TypeId) -> ShapeId {
        let owner = peeled(self.barb, ty).expect("a sequence is not cyclic");
        let (push, element) =
            element_field(self.barb, owner).expect("a sequence operation is of a sequence");
        self.element_shape(b, push, element)
    }

    fn fields_carried(&self, ctor: barb::CtorId) -> impl Iterator<Item = Option<Carried>> + '_ {
        (0..self.barb.fields(ctor).len()).map(move |at| self.field_carried(ctor, at))
    }

    fn width(&self, id: barb::ExprId) -> Class {
        width(self.facts.expression_bounds(id))
    }

    fn function(
        &self,
        machine: &mut super::builder::Batch<'_>,
        ids: FunctionIds,
        body: barb::Body,
    ) -> Result<(), String> {
        let id = ids.source;
        let destination = self.return_destination(id);
        if let Some(plan) = self.loop_plan(id, body) {
            self.looped(machine, ids, plan, &destination)?;
        } else {
            machine.try_define(ids.machine, |b, params| {
                let result = self.lower_function_result(b, id, body, params);
                returned(b, result, &destination)
            })?;
        }
        // A layout error found while building the body is returned here.
        self.error.borrow_mut().take().map_or(Ok(()), Err)
    }

    fn loop_plan(&self, id: barb::FnId, body: barb::Body) -> Option<LoopBody> {
        if self.barb.entry() == id {
            return None;
        }
        let tails = self.tail_calls(id, body);
        let nested = self.nested_loops(id, body);
        let beside = self.beside[id.index()];
        (!tails.is_empty() || !nested.is_empty() || beside.is_some()).then_some(LoopBody {
            body,
            tails,
            nested,
            beside,
        })
    }

    fn return_destination(&self, id: barb::FnId) -> ReturnTo {
        if self.barb.entry() == id {
            return ReturnTo::Entry;
        }
        let result = self.barb.function(id).result;
        let carried = self.carries[result.index()].representation(self.facts.result_bounds(id));
        if let Some(Carried::One(class @ Class::Bounded(_))) = carried
            && self.word_bytes == 8
            && peeled(self.barb, result).is_some_and(|ty| {
                matches!(
                    barb::type_shape(self.barb, ty),
                    barb::TypeShape::Natural { .. }
                )
            })
        {
            return ReturnTo::Count(class);
        }
        ReturnTo::Function(carried.map_or_else(Vec::new, |carried| self.classes(&carried).to_vec()))
    }

    fn parameter_layouts(&self, id: barb::FnId) -> impl Iterator<Item = Option<Carried>> {
        parameter_layouts(
            self.barb,
            &self.carries,
            &self.takes[id.index()],
            id,
            self.facts.parameter_bounds(id).iter().copied(),
        )
    }

    fn parameters(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        params: &[ValueId],
    ) -> Vec<Option<LoweredValue>> {
        let mut remaining = params;
        let mut locals: Vec<_> = self
            .parameter_layouts(id)
            .zip(self.facts.parameter_bounds(id))
            .map(|(layout, &bounds)| {
                let layout = layout?;
                let (values, rest) = remaining.split_at(self.classes(&layout).len());
                remaining = rest;
                Some(self.known_length(b, LoweredValue::of(layout, values), bounds))
            })
            .collect();
        self.skip_misses(b, id, &mut locals);
        if self.facts.skips_common_prefix(id) {
            self.skip_common_prefix(b, self.barb.params(id)[0], &mut locals);
        }
        if let Some(repeated) = self.facts.repeated(id) {
            self.repeat_onto_nothing(b, id, repeated, &mut locals);
        }
        locals
    }

    /// Turns a repetition onto an empty sequence into one new buffer filled
    /// with the element.
    ///
    /// `f(x, n, [])` becomes `f(x, 0, [x, x, ...])`, so nothing is left to
    /// repeat. The element must be one scalar that a fill can write: either one
    /// byte wide, or zero.
    fn repeat_onto_nothing(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        repeated: barb::Repeated,
        locals: &mut [Option<LoweredValue>],
    ) {
        let &[_, _, list_type] = self.barb.params(id) else {
            return;
        };
        let [element, Some(LoweredValue::One(count)), Some(list)] = locals else {
            return;
        };
        if !self.is_sequence(list_type) {
            return;
        }
        if !counts_down_to_zero(b, *count) {
            return;
        }
        let Some(field) = self.repeated_byte(b, id, repeated, element.as_ref()) else {
            return;
        };
        let shape = self.sequence_shape(b, list_type);
        let chosen = Self::fill_empty_repetition(b, *count, list.values(), shape, field);
        *count = chosen[0];
        *list = LoweredValue::Flat {
            leaves: list.leaves(),
            values: chosen[1..].into(),
        };
    }

    fn fill_empty_repetition(
        b: &mut super::Builder,
        count_now: ValueId,
        leaves: &[ValueId],
        shape: ShapeId,
        field: ValueId,
    ) -> Vec<ValueId> {
        let form = b.list_form(leaves[0]);
        let len = *form.length(leaves);
        let start_class = form
            .start(leaves)
            .map_or(Class::Word, |&start| b.class(start));
        let fields = [field];
        let classes: Vec<_> = std::iter::once(count_now)
            .chain(leaves.iter().copied())
            .map(|value| b.class(value))
            .collect();
        let ty = b
            .class(leaves[0])
            .object_type()
            .expect("a buffer has a type");
        let empty = onto_nothing(b, count_now, len);
        b.if_(
            empty,
            &classes,
            |b| {
                let fresh = b.buffer_repeat(ty, count_now, &fields, shape);
                let none = b.constant(classes[0], 0);
                let zero = b.constant(start_class, 0);
                let filled = b.convert(b.class(len), count_now);
                let filled = form.pack(fresh, zero, filled);
                let results: Vec<_> = std::iter::once(none)
                    .chain(filled.iter().copied())
                    .collect();
                b.yield_(&results);
            },
            |b| {
                let results: Vec<_> = std::iter::once(count_now)
                    .chain(leaves.iter().copied())
                    .collect();
                b.yield_(&results);
            },
        )
    }

    /// Returns the scalar that a repetition adds, in the class that the
    /// sequence stores, if a fill can write it.
    ///
    /// It must be at most one byte wide, or zero at any width. A natural that
    /// is zero is included. A small natural is stored as twice its value and
    /// holds no claim, so zero is the zero word.
    fn repeated_byte(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        repeated: barb::Repeated,
        element: Option<&LoweredValue>,
    ) -> Option<ValueId> {
        let &[element_type, _, list_type] = self.barb.params(id) else {
            return None;
        };
        let &[leaf] = &self.element_classes(list_type)[..] else {
            return None;
        };
        if leaf != Class::Natural && leaf.width().is_none_or(|bits| bits == 0) {
            return None;
        }
        let field = match repeated {
            barb::Repeated::Parameter => element?.values().to_vec(),
            barb::Repeated::Constant(constant) => {
                let carried = self.carried(element_type, barb::Bounds::ANY);
                let value = self.lower_static_value(b, carried, self.barb.constant(constant));
                value.values().to_vec()
            }
        };
        let &[field] = &field[..] else {
            return None;
        };
        let Some(bits) = leaf.width() else {
            return (b.constant_value(field) == Some(0)).then(|| b.constant(Class::ZERO, 0));
        };
        let held = |n: u64| {
            leaf.facts()
                .is_some_and(|bounds| n >= bounds.low && bounds.high.is_none_or(|high| n <= high))
        };
        // A fill writes single bytes, so a wider element can only be zero.
        match b.constant_value(field) {
            Some(n) if held(n) && (bits <= 8 || n == 0) => Some(b.constant(leaf, n)),
            _ if bits <= 8 && b.class(field).fits(leaf, b.word()) => Some(b.convert(leaf, field)),
            _ => None,
        }
    }

    fn element_classes(&self, ty: barb::TypeId) -> Vec<Class> {
        let owner = peeled(self.barb, ty).expect("a sequence is not cyclic");
        let Some((push, element)) = element_field(self.barb, owner) else {
            return Vec::new();
        };
        let Some(carried) = self.field_carried(push, element) else {
            return Vec::new();
        };
        let mut classes = self.classes(&carried).to_vec();
        if self.one_tag(push, element) {
            classes[0] = Class::fixed(0);
        }
        classes
    }

    /// Drops the elements that two sequence parameters have in common at the
    /// start. A block comparison finds how many there are.
    fn skip_common_prefix(
        &self,
        b: &mut super::Builder,
        ty: barb::TypeId,
        locals: &mut [Option<LoweredValue>],
    ) {
        let [Some(left), Some(right)] = locals else {
            return;
        };
        if !self.is_sequence(ty) {
            return;
        }
        let shape = self.sequence_shape(b, ty);
        let runs = [b.list_slice(left.values()), b.list_slice(right.values())];
        let same = b.buffer_difference(runs, shape);
        for (sequence, slice) in [left, right].into_iter().zip(runs) {
            let start = b.binary_at(Class::Word, Binary::Add, slice.start, same);
            let len = b.binary_at(Class::Word, Binary::Sub, slice.len, same);
            let form = b.list_form(slice.buffer);
            *sequence = LoweredValue::list(
                sequence.leaves(),
                form,
                BufferSlice {
                    start,
                    len,
                    ..slice
                },
            );
        }
    }

    fn body(
        &self,
        b: &mut super::Builder,
        body: barb::Body,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        if let Some(search) = ranges::search(self, b, body, locals) {
            return self.range_search(b, search, locals, statics);
        }
        self.lower_body(b, body, locals, statics)
            .map(|value| self.own_bytes(b, value))
    }

    fn lower_body(
        &self,
        b: &mut super::Builder,
        body: barb::Body,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        let bindings = self.barb.bindings(body.bindings);
        let modular = modular_powers::find(self, body, locals.len());
        let inputs = |at| modular.at(at).map_or(Vec::new(), |inputs| inputs.to_vec());
        // Building a constant at its first use keeps the fields of its records
        // from staying live across every push of a large list literal.
        let mut deferred: BTreeMap<usize, barb::ExprId> = BTreeMap::new();
        for (at, &binding) in bindings.iter().enumerate() {
            if modular.skips(at) {
                locals.push(None);
                statics.push(None);
                continue;
            }
            let settled = self.settled(b, binding, statics);
            if matches!(settled.build, constants::BuildAt::FirstRead) {
                deferred.insert(locals.len(), binding);
                locals.push(None);
                statics.push(settled.fact);
                continue;
            }
            if !deferred.is_empty() {
                self.build_read(b, binding, &inputs(at), &mut deferred, locals, statics);
            }
            let later = bindings[at + 1..].iter().chain([&body.tail]).copied();
            let modular = modular.at(at);
            let value = match self.bound(b, binding, later, modular, locals, statics) {
                ReturnValue::Value(value) => Some(self.binding_length(b, binding, value)),
                ReturnValue::Nothing => None,
                ReturnValue::Never => return ReturnValue::Never,
            };
            locals.push(value);
            statics.push(settled.fact);
        }
        if let Some(lowered) = self.formed_tail(b, body.tail, statics) {
            return ReturnValue::Value(lowered);
        }
        if !deferred.is_empty() {
            let inputs = inputs(bindings.len());
            self.build_read(b, body.tail, &inputs, &mut deferred, locals, statics);
        }
        self.body_expr(b, body.tail, modular.at(bindings.len()), locals, statics)
    }
}

/// Returns whether the repetition adds at least one element to an empty
/// sequence. A buffer with no elements is the shared empty one, which is never
/// written.
fn onto_nothing(b: &mut super::Builder, count: ValueId, len: ValueId) -> ValueId {
    let zero = b.constant(b.class(len), 0);
    let empty = b.compare(Relation::Equal, len, zero);
    b.both(empty, |b| {
        let none = b.constant(b.class(count), 0);
        let repeated = b.compare(Relation::Equal, count, none);
        let one = b.constant(Class::Word, 1);
        b.binary(Binary::Xor, repeated, one)
    })
}

/// Returns whether a repetition's count is held in a word and can be zero.
/// Filling the buffer sets the count to zero.
fn counts_down_to_zero(b: &super::Builder, count: ValueId) -> bool {
    let class = b.class(count);
    class.fits(Class::Word, b.word()) && class.facts().is_none_or(|bounds| bounds.low == 0)
}
