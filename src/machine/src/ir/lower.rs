//! Lower Barb into machine IR through [`lower`].
//! Bounds select scalar widths only when they prove that values fit.
//! Large products use cells because sharing is cheaper than copying.
//! Sequence slices share buffers, so dropping a prefix allocates nothing.
//! External argument layouts come from the routine contract, including
//! passing a byte string as an address and length.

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
use loops::written_where_called;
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

/// Lower Barb using semantic facts and the target's routine bounds.
///
/// # Errors
/// Returns an error if lowering cannot satisfy the target's routine contracts.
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
    let entry_ids = FunctionIds {
        source: entry,
        machine: main,
    };
    let callees = declare(&demand, routines, &mut machine, entry_ids)?;
    attach_contracts(optimized, &callees, &mut machine, stored.has_bounded());
    attach_places(&demand, &callees, &mut machine);
    if let Some(report) = report {
        super::data_layout::describe_values(report, &demand, &machine, routines.word());
        describe_functions(optimized, &callees, &machine, report);
        report.note_host_reads(program, &optimized.host_reads());
        report.stored_lists = stored.describe(program);
    }

    let unread = barb::FloatRanges::default();
    let splits = splits(optimized, &callees).unwrap_or(&unread);
    let lowering = lowering(demand, splits, routines, callees, &mut machine, &stored);
    for (id, callee) in program.function_ids().zip(&lowering.callees) {
        if callee.lowered_body().is_some() && program.function(id).body().is_some() {
            lowering.function(&mut machine, id)?;
        }
    }
    validate_between_passes(&machine)?;
    Ok(constant_calls::replace_constant_calls(&machine))
}

fn attach_contracts(
    optimized: &barb::Optimized,
    callees: &[Callee],
    machine: &mut Program,
    bounded_text: bool,
) {
    let program = optimized.program();
    let facts = optimized.facts();
    for (source, callee) in program.function_ids().zip(callees) {
        let Some(id) = callee.lowered_body() else {
            continue;
        };
        let function = &mut machine.functions[id];
        function.tree_role = Some(facts.tree_role(source));
        function.contract.numeric = if facts.signed_add(program, source) {
            super::contract::NumericRole::SignedAdd
        } else if facts.prepends_decimal(program, source) {
            super::contract::NumericRole::PrependDecimal
        } else {
            super::contract::NumericRole::Other
        };
        // Only bounded text uses this proof. Keep result analysis lazy on other targets.
        function.contract.returns_piece =
            bounded_text && !optimized.returned_pieces(source).is_empty();
        if facts.pure(source) && matches!(function.returns, super::Returns::Values(_)) {
            function.contract.effects = if facts.returns(source) {
                super::Effects::Inert
            } else {
                super::Effects::MayHang
            };
        }
    }
}

/// Say what of the source each function and each parameter of it is.
fn attach_places(demand: &Demand<'_>, callees: &[Callee], machine: &mut Program) {
    let program = demand.program;
    for (source, callee) in program.function_ids().zip(callees) {
        if let (Some(id), Some(place)) = (callee.lowered_body(), program.written(source)) {
            machine.note_written(id, place);
            let parameters = demand.named_params(source).into_iter();
            let written = parameters.map(|named| program.source_parameter(source, named.source));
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

/// Barb's magnitudes of floats, where a product's error is lowered without
/// the instruction, the only reader of them, since they take a walk of the
/// program to find.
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
    callees: Vec<Callee>,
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
    };
    lowering.emptied = emptied::Emptied::of(&lowering);
    lowering
}

/// A machine program holding the entry, for the target `routines` are of.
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

/// A routine that only computes, so a call nothing reads can go.
fn declare_inert(routine: &Routine, machine: &mut Program) -> FunctionId {
    let id = routine.declare(machine);
    machine.mark_inert(id);
    id
}

/// Tests can lower a shape the optimization schedule would rewrite.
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
    /// Its place among Barb's parameters.
    source: usize,
}

#[derive(Clone, Copy)]
struct FunctionIds {
    source: barb::FnId,
    machine: FunctionId,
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

/// The image can store these values instead of constructing them at runtime.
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
    /// The machine function a source function's body is lowered into.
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

/// A list literal of many elements is a long chain of pushes. Dropping it a
/// link at a time keeps the stack flat, where the drop Rust writes would
/// take a frame per element.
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

/// Keep one entry per source function without inventing IDs for intrinsics.
#[derive(Clone)]
enum Callee {
    Unreachable,
    Instruction(barb::Operation),
    Float(barb::float::Float),
    /// The target's routine for a float whose patterns are wider than a word.
    WideFloat(FunctionId),
    /// A float operation that needs a fused multiply-add, where the
    /// target has none, or only some of its processors have one.
    Detected {
        float: barb::float::Float,
        fallback: fused::Fallback,
    },
    /// A recognized truncation, which the target's instruction computes
    /// where the integer part fits a signed word and `fallback`, the
    /// definition, elsewhere.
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
    /// A target maximum beyond which the length conversion exits.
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
    routines: &Routines,
    machine: &mut Program,
    FunctionIds {
        source: entry,
        machine: main,
    }: FunctionIds,
) -> Result<Vec<Callee>, String> {
    let (program, facts) = (demand.program, demand.facts);
    let mut callees = Vec::with_capacity(program.functions().len());
    let mut too_long = None;
    let mut never = None;
    let mut available = None;
    let written = written_where_called(demand, entry);
    for (id, reached) in program.function_ids().zip(&demand.reached) {
        if id == entry {
            callees.push(Callee::Function(main));
            continue;
        }
        if !reached {
            callees.push(Callee::Unreachable);
            continue;
        }
        if let Some(operation) = facts.operation(id) {
            callees.push(Callee::Instruction(operation));
            continue;
        }
        if let Some(rotation) = facts.rotation(id) {
            callees.push(Callee::Rotation(rotation));
            continue;
        }
        if let Some(conversion) = facts.tag_conversion(id) {
            callees.push(Callee::Tags(conversion));
            continue;
        }
        if let Some(float) = float_here(facts, routines, id) {
            let callee = routines
                .wide_float(WideFloat::Operation(float.operation))
                .filter(|_| float.format.bits() > routines.word())
                .map_or(Callee::Float(float), |routine| {
                    Callee::WideFloat(declare_inert(routine, machine))
                });
            callees.push(callee);
            continue;
        }
        if let Some(count) = facts.bit_count(id) {
            let method = if routines.counts().has(count.count) {
                CountMethod::Native
            } else {
                CountMethod::Software
            };
            callees.push(Callee::Count(
                count,
                CountPlan {
                    word: routines.word(),
                    method,
                },
            ));
            continue;
        }
        if let Some(operation) = facts.sequence_operation(id) {
            callees.push(Callee::Sequence(operation));
            continue;
        }
        let function = program.function(id);
        let name = program.name(function.name);
        let returns = demand.signature(id).returns;
        let named = demand.named_params(id);
        let named = borrow_parameters(&named);
        // External signatures use the provider contract before width analysis.
        if written[id.index()] {
            let demand::Signature { params, returns } = demand.signature(id);
            callees.push(Callee::Inline { params, returns });
            continue;
        }
        callees.push(match function.definition {
            barb::Definition::Body(_) => {
                let lowered = if uninhabited(program, function.result) {
                    machine.declare_never_named(name, &named)
                } else {
                    machine.declare_named(name, &named, &returns)
                };
                if let Some(format) = facts
                    .truncation(id)
                    .filter(|format| routines.truncates() && format.bits() <= routines.word())
                {
                    callees.push(Callee::Truncation {
                        format,
                        fallback: lowered,
                    });
                    continue;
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
                // Several source declarations can share a provider symbol.
                let outside = program.name(symbol);
                if outside == barb::TOO_LONG {
                    let fail = *too_long.get_or_insert_with(|| out_of_room(machine));
                    callees.push(Callee::TooLong(fail));
                    continue;
                }
                if outside == barb::AS_LENGTH {
                    let checked = routines
                        .length()
                        .high
                        .map(|most| (most, *too_long.get_or_insert_with(|| out_of_room(machine))));
                    callees.push(Callee::AsLength(checked));
                    continue;
                }
                let required = contract(program, routines, id)?;
                // No reachable call bounds this routine’s parameters.
                if !facts.is_called(id) {
                    let fail = *never.get_or_insert_with(|| never_called(machine));
                    callees.push(Callee::NeverCalled(fail));
                    continue;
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
        });
    }
    Ok(callees)
}

/// Use the same exit status as an oversized allocation.
pub(super) fn out_of_room(machine: &mut Program) -> FunctionId {
    let exit = machine.external("exit!", &[Class::Word], super::Returns::Never);
    let fail = machine.declare_never("seq.too_long", &[]);
    machine.define(fail, |b, _| {
        let status = b.constant(Class::Word, 2);
        b.call(exit, &[status]);
    });
    fail
}

/// Reaching this routine means the reachability analysis was wrong.
fn never_called(machine: &mut Program) -> FunctionId {
    let exit = machine.external("exit!", &[Class::Word], super::Returns::Never);
    let fail = machine.declare_never("never.called", &[]);
    machine.define(fail, |b, _| {
        let status = b.constant(Class::Word, 70);
        b.call(exit, &[status]);
    });
    fail
}

/// How many kinds of class hold a claim: naturals, buffers and cells, the
/// order a sum held by value lays out their slots in after its numbers.
const COUNTED: usize = 3;

/// Which kind of class holding a claim `class` is, in the order of
/// [`COUNTED`].
const fn counted(class: Class) -> Option<usize> {
    match class {
        Class::Natural => Some(0),
        Class::Buffer(_) => Some(1),
        Class::Cell(_) => Some(2),
        Class::Word | Class::Bounded(_) | Class::Address | Class::Frame(_) => None,
    }
}

/// An index is in bounds when its maximum is below the minimum length.
fn below(b: &super::Builder, index: ValueId, len: ValueId) -> bool {
    let most = b.class(index).facts().and_then(|facts| facts.high);
    let least = b.class(len).facts().map(|facts| facts.low);
    matches!((most, least), (Some(most), Some(least)) if most < least)
}

impl Storage {
    fn carried(self) -> bool {
        match self {
            Self::Scalar
            | Self::Exact
            | Self::Cell(_)
            | Self::Flat(_)
            | Self::Seq(_)
            | Self::Tagged(_)
            | Self::Signed(_) => true,
            Self::Erased => false,
            Self::Undemanded => panic!("a lowered type must have been demanded"),
        }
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

    /// The leaves a product or a sequence is held as.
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

/// A width depends on the proven value range and does not specify storage.
fn width(bounds: barb::Bounds) -> Class {
    // The full semantic range is needed to prove that a width change preserves
    // the value.
    // Zero remains a scalar, and physical storage and ABI slots are target
    // decisions.
    if bounds.width().is_some() {
        Class::Bounded(bounds)
    } else {
        Class::Natural
    }
}

/// A type with no constructors has no machine value.
fn uninhabited(program: &barb::Program, id: barb::TypeId) -> bool {
    barb::type_shape(program, id) == barb::TypeShape::Uninhabited
}

/// A type whose constructors all carry nothing says which one it is and
/// says nothing else, so a value of one is which: the tag, in a word.
/// `Bool` is such a type, and so is an ordering, and so is anything a
/// program writes as a run of bare names.
///
/// A single nullary constructor is erased rather than tagged: a value that
/// could not have been anything else says nothing by being itself.
fn tagged(program: &barb::Program, id: barb::TypeId) -> bool {
    barb::type_shape(program, id) == barb::TypeShape::Enumeration
}

/// The known object `id`, as `class`. A cell of no fields is made as one
/// rather than named: every one of its constructor is the same, which a
/// region holding none in its nodes, where it is the null pointer, reads.
/// Having no fields, it is alike in every type of a slot.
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

/// A result with no value can either reach its continuation or never return.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReturnValue<T> {
    Value(T),
    Nothing,
    Never,
}

impl<T> From<Option<T>> for ReturnValue<T> {
    /// A type that carries nothing can still return normally.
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

    /// Where two paths join. A path that does not come back says nothing
    /// about what the join carries, so the other one says it.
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

/// A value must fit the width that consumes it.
fn met(b: &mut super::Builder, arg: ValueId, required: Class) -> ValueId {
    if b.fits(b.class(arg), required) {
        arg
    } else {
        b.convert(required, arg)
    }
}

/// Arms that return a value agree on its type.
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

/// A tagged arm, what it returns, and the join of that with what all
/// following arms return.
struct TagArm {
    arm: barb::Arm,
    result: ReturnValue<Carried>,
    suffix: ReturnValue<Carried>,
}

// Returning arms of a well-typed match agree on whether they carry a value.
// Keeping each suffix width preserves narrower joins.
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

/// An arm that never returns needs no join value.
fn yielded(b: &mut super::Builder, result: ReturnValue<LoweredValue>, classes: &[Class]) {
    match result {
        ReturnValue::Value(lowered) => {
            let values: Vec<_> = lowered
                .values()
                .iter()
                .zip(classes)
                .map(|(&value, &class)| {
                    // The join holds every returned value, even if its
                    // source slot also holds wider values on other paths.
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

/// A tail call inside a nested loop can advance the enclosing function loop.
struct LoopBody {
    body: barb::Body,
    tails: Vec<barb::ExprId>,
    nested: Vec<barb::FnId>,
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

/// The entry's implicit status is a host word, not a request for modulo.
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
    /// Whether the machine compares IEEE values itself, so that a float
    /// comparison is one comparison rather than one on bit patterns.
    floats: bool,
    /// What compares binary64 patterns where a word is narrower than one.
    wide_not_above: Option<FunctionId>,
    word_bytes: u64,
    barb: &'a barb::Program,
    facts: &'a barb::Facts,
    /// Which products' errors split exactly, read from Barb's magnitudes
    /// of floats.
    splits: &'a barb::FloatRanges,
    carries: Vec<Storage>,
    leaves: Vec<Class>,
    /// The leaves of every sequence held, a run for each type of buffer.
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
    /// Region callbacks return values, so lowering records a deferred layout
    /// error.
    error: std::cell::RefCell<Option<String>>,
    /// Cache results of constant calls that produced a value.
    formed_calls: std::cell::RefCell<rustc_hash::FxHashMap<barb::FnId, Option<Rc<Formed>>>>,
    looping: std::cell::RefCell<Vec<barb::ExprId>>,
    round: std::cell::RefCell<Vec<Round>>,
    onward: std::cell::RefCell<Vec<barb::ExprId>>,
}

/// Local values, one entry per source local: `None` where it carries nothing.
type Locals = [Option<LoweredValue>];

impl Lowering<'_> {
    /// The type of the cells a value of `ty` is held as.
    fn cells(&self, ty: barb::TypeId) -> super::TypeId {
        match self.carries[ty.index()] {
            Storage::Cell(cells) => cells,
            _ => unreachable!("a type held as a cell"),
        }
    }

    /// The type of the buffer a sequence of `ty` is held in.
    fn buffer(&self, ty: barb::TypeId) -> super::TypeId {
        let Storage::Seq(run) = self.carries[ty.index()] else {
            unreachable!("a type held as a sequence");
        };
        self.leaves[run.range()][0]
            .object_type()
            .expect("a sequence's first leaf is its buffer")
    }

    /// A sequence whose length range analysis knows outright, with that
    /// length as its length leaf, a constant whose class says so: asking
    /// whether an index is within it, or how many a drop leaves, is then
    /// returned here rather than asked. A length known only to lie in a
    /// range is left a word: converting it to a class saying so costs more
    /// where it is read than the questions it returns save.
    fn known_length(
        &self,
        b: &mut super::Builder,
        lowered: LoweredValue,
        count: barb::Bounds,
    ) -> LoweredValue {
        let LoweredValue::Flat { leaves, values } = &lowered else {
            return lowered;
        };
        // A length past the word is of a sequence this target cannot hold.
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

    /// Whether a value of `ty` is held as a sequence.
    fn is_sequence(&self, ty: barb::TypeId) -> bool {
        matches!(self.carries[ty.index()], Storage::Seq(_))
    }

    fn arithmetic(&self) -> super::WordWidth {
        let bits = u16::try_from(self.word_bytes * 8).expect("a word's width");
        super::WordWidth::new(bits)
    }

    /// Two scalar values with the same type may use different widths.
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

    /// The shape an object of `ctor` is stored as: every leaf of every field
    /// that carries anything, in order.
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

    /// The shape of each element of the sequence `push` builds, whose
    /// element is its field `element`.
    fn element_shape(&self, b: &mut super::Builder, push: barb::CtorId, element: usize) -> ShapeId {
        if self.stored.has_bounded() {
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
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence operation is of a sequence");
        };
        self.element_shape(b, push, usize::from(recursive == 0))
    }

    fn fields_carried(&self, ctor: barb::CtorId) -> impl Iterator<Item = Option<Carried>> + '_ {
        (0..self.barb.fields(ctor).len()).map(move |at| self.field_carried(ctor, at))
    }

    fn width(&self, id: barb::ExprId) -> Class {
        width(self.facts.expression_bounds(id))
    }

    fn function(&self, machine: &mut Program, id: barb::FnId) -> Result<(), String> {
        let body = self
            .barb
            .function(id)
            .body()
            .expect("a function with a body");
        let Some(into) = self.callees[id.index()].lowered_body() else {
            unreachable!("only machine functions have bodies to lower");
        };
        let destination = self.return_destination(id);
        if let Some(plan) = self.loop_plan(id, body) {
            let ids = FunctionIds {
                source: id,
                machine: into,
            };
            self.looped(machine, ids, plan, &destination)?;
        } else {
            machine.try_define(into, |b, params| {
                let result = self.lower_function_result(b, id, body, params);
                returned(b, result, &destination)
            })?;
        }
        // Emission defers layout errors until the body has been built.
        self.error.borrow_mut().take().map_or(Ok(()), Err)
    }

    fn loop_plan(&self, id: barb::FnId, body: barb::Body) -> Option<LoopBody> {
        if self.barb.entry() == id {
            return None;
        }
        let tails = self.tail_calls(id, body);
        let nested = self.nested_loops(id, body);
        (!tails.is_empty() || !nested.is_empty()).then_some(LoopBody {
            body,
            tails,
            nested,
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

    /// The source parameters, as the machine ones hold them. Erased and
    /// unused parameters take no machine slot and a flat product takes one
    /// per leaf; the rest match in order.
    fn parameters(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        params: &[ValueId],
    ) -> Vec<Option<LoweredValue>> {
        let mut taken = params.iter().copied();
        let mut locals: Vec<_> = self
            .barb
            .params(id)
            .iter()
            .zip(self.facts.parameter_bounds(id))
            .zip(&self.takes[id.index()])
            .map(|((ty, bounds), used)| {
                (*used && self.carries[ty.index()].carried()).then(|| {
                    let carried = self.carried(*ty, *bounds);
                    let values: Vec<_> = self
                        .classes(&carried)
                        .iter()
                        .map(|_| taken.next().expect("a parameter"))
                        .collect();
                    self.known_length(b, LoweredValue::of(carried, &values), *bounds)
                })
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

    /// A repetition onto an empty sequence as one fresh buffer filled with
    /// the element, and nothing left to repeat: `f(x, n, [])` is
    /// `f(x, 0, [x, x, ...])`. Only for an element of one scalar that a fill
    /// writes: one byte wide, or zero, a natural's zero among them.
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

    /// The one scalar a repetition puts before its sequence, at the class
    /// the sequence holds it at, where a fill can write it: one byte wide,
    /// or zero at any width. A natural that is zero is the zero word, since
    /// a natural below half a word is held as twice itself, and holds no
    /// claim, so it is filled as the scalar zero.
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
        // A wider element is filled only where it is zero, every byte of
        // which a fill of zeros writes.
        match b.constant_value(field) {
            Some(n) if held(n) && (bits <= 8 || n == 0) => Some(b.constant(leaf, n)),
            _ if bits <= 8 && b.class(field).fits(leaf, b.word()) => Some(b.convert(leaf, field)),
            _ => None,
        }
    }

    fn element_classes(&self, ty: barb::TypeId) -> Vec<Class> {
        let owner = peeled(self.barb, ty).expect("a sequence is not cyclic");
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, owner)
        else {
            return Vec::new();
        };
        self.field_carried(push, usize::from(recursive == 0))
            .map(|carried| self.classes(&carried).to_vec())
            .unwrap_or_default()
    }

    /// Two sequence parameters with their common first elements dropped,
    /// found by a block comparison of their elements.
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
            let start = b.binary(Binary::Add, slice.start, same);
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
        // Deferring constants until first use keeps record fields from staying
        // live
        // across every push in large list literals.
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

/// Whether a repetition of `count` is onto an empty sequence of `len`, and
/// puts something there: a buffer of no elements is the empty one, which is
/// never written.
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

/// Whether a repetition's count is held in a word and may be zero: nothing
/// is left to repeat once the fill is made.
fn counts_down_to_zero(b: &super::Builder, count: ValueId) -> bool {
    let class = b.class(count);
    class.fits(Class::Word, b.word()) && class.facts().is_none_or(|bounds| bounds.low == 0)
}
