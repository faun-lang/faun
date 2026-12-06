//! Lower Barb into machine IR through [`lower`].
//! Bounds select scalar widths only when they prove that values fit.
//! Large products use cells because sharing is cheaper than copying.
//! Sequence slices share buffers, so dropping a prefix allocates nothing.
//! External argument layouts come from the routine contract, including
//! passing a byte string as an address and length.

mod bit_counts;
use bit_counts::bits_counted;
mod demand;
use demand::Demand;
use demand::field_carried;
use demand::reachable;
mod loops;
use loops::calls_of;
use loops::float_here;
use loops::is_intrinsic;
use loops::tail_calls;
use loops::tails;
use loops::unbounded_callers;
use loops::written_where_called;
mod externals;
use externals::argument_bytes;
use externals::authority;
pub use externals::barb_target;
use externals::byte_element;
use externals::byte_shaped;
use externals::leaf_names;
use externals::peeled;
use externals::provided;
use externals::requires_authority;
mod calls;
mod constants;
mod construct;
mod flow;
mod host_calls;
mod matches;

use super::{BufferPosition, BufferSlice};
use std::collections::BTreeMap;
use std::rc::Rc;

use barb::index::append_range;

use super::model::{Binary, Class, FunctionId, Relation, ShapeId, ValueId};
use super::program::Program;
use super::validate::validate;
use crate::platform::{
    Built, Parameter, Returns, Routine, Routines, describe_classes, describe_parameters,
};

#[path = "lower/constant_calls.rs"]
mod constant_calls;
#[path = "lower/modular_powers.rs"]
mod modular_powers;

#[cfg(test)]
#[path = "lower/tests.rs"]
mod tests;

/// Select representations using Barb facts and the target’s routine bounds.
///
/// # Errors
/// Reports the first type for which lowering cannot choose a representation.
pub fn lower(optimized: &barb::Optimized, routines: &Routines) -> Result<Program, String> {
    Prepared::new(optimized, routines).build_with_arguments()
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

/// Lower a program that needs only the argument count.
///
/// # Errors
/// As [`lower`].
pub fn lower_counting_arguments(
    optimized: &barb::Optimized,
    routines: &Routines,
) -> Result<Program, String> {
    Prepared::new(optimized, routines).counted()
}

/// This symbol identifies whether lowering still uses the argument list.
pub const BUILD_ARGUMENTS: &str = "host.arguments";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arguments {
    Constructed,
    /// The unused argument list is empty.
    Counted,
}

/// Both argument modes reuse optimized Barb and its facts.
pub(crate) struct Prepared<'a> {
    program: &'a barb::Program,
    routines: &'a Routines,
    facts: &'a barb::Facts,
}

impl<'a> Prepared<'a> {
    pub(crate) const fn new(optimized: &'a barb::Optimized, routines: &'a Routines) -> Self {
        Self {
            program: optimized.program(),
            routines,
            facts: optimized.facts(),
        }
    }

    pub(crate) fn build_with_arguments(&self) -> Result<Program, String> {
        lowered(
            self.program,
            self.routines,
            self.facts,
            Arguments::Constructed,
        )
    }

    pub(crate) fn counted(&self) -> Result<Program, String> {
        lowered(self.program, self.routines, self.facts, Arguments::Counted)
    }
}

fn lowered(
    program: &barb::Program,
    routines: &Routines,
    facts: &barb::Facts,
    required: Arguments,
) -> Result<Program, String> {
    let entry = program.entry();
    // Unused declarations and detached expressions need no representation.
    let demand = Demand::discover(program, facts, routines, entry)?;
    let EntryParameters { params, arguments } =
        entry_parameters(&demand, entry, routines, required)?;
    let borrowed = borrow_parameters(&params);
    let (mut machine, main) =
        Program::new_with_params(program.name(program.function(entry).name), &borrowed);
    let entry_ids = FunctionIds {
        source: entry,
        machine: main,
    };
    let callees = declare(&demand, routines, &mut machine, entry_ids)?;
    transfer_facts(&mut machine, program, &callees, facts);
    let bytes = argument_bytes(program, facts, entry, &demand.carries);

    let lowering = Lowering {
        floats: routines.floats(),
        barb: program,
        facts,
        carries: demand.carries,
        leaves: demand.leaves,
        takes: demand.takes,
        callees,
        error: std::cell::RefCell::default(),
        formed_calls: std::cell::RefCell::default(),
        looping: std::cell::RefCell::default(),
        round: std::cell::RefCell::default(),
        onward: std::cell::RefCell::default(),
        arguments: arguments.map(|at| entry_arguments(&mut machine, routines, required, bytes, at)),
    };
    for (id, callee) in program.function_ids().zip(&lowering.callees) {
        if matches!(callee, Callee::Function(_)) && program.function(id).body().is_some() {
            lowering.function(&mut machine, id)?;
        }
    }
    validate(&machine)?;
    Ok(constant_calls::replace_constant_calls(&machine))
}

fn entry_arguments(
    machine: &mut Program,
    routines: &Routines,
    required: Arguments,
    bytes: Class,
    at: usize,
) -> EntryArguments {
    let input = match required {
        Arguments::Constructed => {
            ArgumentInput::Array(declare_argument_builder(machine, routines, bytes))
        }
        Arguments::Counted => ArgumentInput::Count,
    };
    EntryArguments { at, input }
}

/// Semantic facts do not replace machine IR terminators.
fn transfer_facts(
    machine: &mut Program,
    program: &barb::Program,
    callees: &[Callee<'_>],
    facts: &barb::Facts,
) {
    for (at, callee) in program.function_ids().zip(callees) {
        if let Callee::Function(id) = callee {
            machine.functions[*id].tree_role = Some(facts.tree_role(at));
            if facts.pure(at) && matches!(machine.functions[*id].returns, super::Returns::Values(_))
            {
                machine.mark_inert(*id);
            }
        }
    }
}

#[derive(PartialEq, Eq)]
struct NamedParameter {
    name: String,
    class: Class,
}

struct EntryParameters {
    params: Vec<NamedParameter>,
    arguments: Option<usize>,
}

#[derive(Clone, Copy)]
struct FunctionIds {
    source: barb::FnId,
    machine: FunctionId,
}

#[derive(Clone, Copy)]
struct EntryArguments {
    at: usize,
    input: ArgumentInput,
}

#[derive(Clone, Copy)]
enum ArgumentInput {
    Array(FunctionId),
    Count,
}

fn borrow_parameters(params: &[NamedParameter]) -> Vec<(&str, Class)> {
    params
        .iter()
        .map(|param| (param.name.as_str(), param.class))
        .collect()
}

/// Request the argument array’s address only if the list is used.
fn entry_parameters(
    demand: &Demand<'_>,
    entry: barb::FnId,
    routines: &Routines,
    required: Arguments,
) -> Result<EntryParameters, String> {
    let mut params = demand.named_params(entry);
    let arguments = params.windows(3).position(|run| {
        run == [
            NamedParameter {
                name: "args.0".to_owned(),
                class: Class::Buffer,
            },
            NamedParameter {
                name: "args.1".to_owned(),
                class: Class::Word,
            },
            NamedParameter {
                name: "args.2".to_owned(),
                class: Class::Word,
            },
        ]
    });
    if let Some(at) = arguments {
        let arguments: &[&str] = match required {
            Arguments::Constructed => &["argc", "argv"],
            Arguments::Counted => &["argc"],
        };
        let arguments = arguments
            .iter()
            .map(|&name| {
                routines
                    .startup(name)
                    .map(|value| NamedParameter {
                        name: name.to_owned(),
                        class: value.class,
                    })
                    .ok_or_else(|| {
                        format!("the target does not provide `{name}` to the entry point")
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        params.splice(at..at + SEQUENCE_LEAVES.len(), arguments);
    }
    Ok(EntryParameters { params, arguments })
}

/// Marking the helper inert lets pruning remove unused argument construction.
fn declare_argument_builder(
    machine: &mut Program,
    routines: &Routines,
    bytes: Class,
) -> FunctionId {
    let word = u64::from(routines.word() / 8);
    let constructor = machine.declare(
        BUILD_ARGUMENTS,
        &[Class::Word, Class::Address],
        &SEQUENCE_LEAVES,
    );
    machine.define(constructor, |b, args| {
        let list = Lowering::arguments(b, args[0], args[1], word, bytes);
        b.ret(&list);
    });
    machine.mark_inert(constructor);
    constructor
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
}

impl Fact {
    const fn bytes(&self) -> Option<Known> {
        match self {
            Self::Bytes(known) => Some(*known),
            Self::Formed(_) => None,
        }
    }
}

enum Formed {
    Constant(barb::ConstId),
    Leaves(Rc<[super::KnownLeaf]>),
    /// Defer flattening so a chain of pushes is laid out once.
    Pushed {
        element: Vec<super::KnownLeaf>,
        rest: Rc<Self>,
        len: u64,
    },
}

/// Keep one entry per source function without inventing IDs for intrinsics.
#[derive(Clone)]
enum Callee<'a> {
    Unreachable,
    Instruction(barb::Operation),
    Float(barb::float::Float),
    Rotation(barb::Rotation),
    Count(barb::BitCount, u16, bool),
    Sequence(barb::SequenceOperation),
    Function(FunctionId),
    TooLong(FunctionId),
    /// An unreachable external uses a nonreturning placeholder.
    NeverCalled(FunctionId),
    /// A target maximum beyond which the length conversion exits.
    AsLength(Option<(u64, FunctionId)>),
    /// A loop with one call site needs no separate function.
    Inline {
        params: Vec<Class>,
        returns: Vec<Class>,
    },
    External {
        id: FunctionId,
        routine: &'a Routine,
        host_args: Vec<HostArgument>,
    },
    Built {
        routine: &'a Routine,
        built: &'a Built,
        primitive: FunctionId,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HostArgument {
    Value(Class),
    Bytes,
}

fn describe_host_arguments(arguments: &[HostArgument]) -> String {
    if arguments.is_empty() {
        return "nothing".to_owned();
    }
    arguments
        .iter()
        .map(|arguments| match arguments {
            HostArgument::Bytes => "a byte string".to_owned(),
            HostArgument::Value(class) => describe_classes(std::slice::from_ref(class)),
        })
        .collect::<Vec<_>>()
        .join(" and ")
}

#[expect(
    clippy::too_many_lines,
    reason = "one dispatch over demanded declarations and their contracts"
)]
fn declare<'a>(
    demand: &Demand<'_>,
    routines: &'a Routines,
    machine: &mut Program,
    FunctionIds {
        source: entry,
        machine: main,
    }: FunctionIds,
) -> Result<Vec<Callee<'a>>, String> {
    let (program, facts) = (demand.program, demand.facts);
    let mut callees = Vec::with_capacity(program.functions().len());
    let mut too_long = None;
    let mut never = None;
    let written = written_where_called(demand, entry);
    for (id, reached) in program.function_ids().zip(&demand.reached) {
        if id == entry {
            callees.push(Callee::Function(main));
            continue;
        }
        // Callers emit intrinsics directly, so no definition is needed.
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
        if let Some(float) = float_here(facts, routines, id) {
            callees.push(Callee::Float(float));
            continue;
        }
        if let Some(count) = facts.bit_count(id) {
            let word = routines.word();
            callees.push(Callee::Count(
                count,
                word,
                routines.counts().has(count.count),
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
                Callee::Function(if uninhabited(program, function.result) {
                    machine.declare_never_named(name, &named)
                } else {
                    machine.declare_named(name, &named, &returns)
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
                    let checked = forwarded_length_bound(routines)
                        .map(|most| (most, *too_long.get_or_insert_with(|| out_of_room(machine))));
                    callees.push(Callee::AsLength(checked));
                    continue;
                }
                let Some(required) = routines.get(outside) else {
                    return Err(format!(
                        "the target does not provide the external routine `{name}`"
                    ));
                };
                // No reachable call bounds this routine’s parameters.
                if !facts.is_called(id) {
                    let fail = *never.get_or_insert_with(|| never_called(machine));
                    callees.push(Callee::NeverCalled(fail));
                    continue;
                }
                let host_args = demand.host_arguments(id, required)?;
                provided(required, &host_args, &returns).map_err(|error| {
                    let culprits = unbounded_callers(program, facts, id);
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
                if let Some(built) = &required.built {
                    let (Built::Put(through) | Built::Read(through)) = built;
                    let Some(primitive) = routines.get(through) else {
                        return Err(format!(
                            "the target does not provide `{through}`, which `{outside}` requires"
                        ));
                    };
                    callees.push(Callee::Built {
                        routine: required,
                        built,
                        primitive: primitive.declare(machine),
                    });
                    continue;
                }
                let taken = demand.host_parameter_names(id, required);
                let borrowed: Vec<_> = taken.iter().map(String::as_str).collect();
                Callee::External {
                    id: required.declare_named(machine, &borrowed),
                    routine: required,
                    host_args,
                }
            }
        });
    }
    Ok(callees)
}

/// Require 16 spare bits before forwarding a list length bound.
/// Otherwise products can require multiword arithmetic for small values.
fn forwarded_length_bound(routines: &Routines) -> Option<u64> {
    let word = routines.word();
    let most = routines.length().high?;
    let bits = u16::try_from(u64::BITS - most.leading_zeros()).ok()?;
    (bits + 16 <= word).then_some(most)
}

/// Use the same exit status as an oversized allocation.
fn out_of_room(machine: &mut Program) -> FunctionId {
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

/// The most leaves a product or scalar-tagged sum holds flat. Wider
/// aggregates remain cells to bound copying and register pressure; targets
/// with smaller calling conventions pack the leaves at their boundaries.
///
/// A step of a machine emulator answering its state, its ports and what
/// happened is some twenty leaves: held flat, rather than as a cell made and
/// freed every step, it runs two and a half times as fast, and no benchmark
/// of `just bench` changes by an instruction or a byte.
const FLAT_LEAVES: usize = 32;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Storage {
    Undemanded,
    Erased,
    Scalar,
    Cell,
    /// A product held as its leaves: a run in the leaf pool, never empty.
    Flat(barb::Range),
    /// A sequence: a buffer, where in it the sequence starts, and a length,
    /// as [`SEQUENCE_LEAVES`] says.
    Seq,
    /// A sum held as its tag and its slots: a run in the leaf pool, the tag
    /// first, then machine numbers, arbitrary-precision numbers and an optional buffer.
    Tagged(barb::Range),
}

/// The leaves every sequence is held as, which open every leaf pool.
const SEQUENCE_LEAVES: [Class; 3] = [Class::Buffer, Class::Word, Class::Word];

/// A sequence whose length range analysis knows outright, with that length
/// as its length leaf, a constant whose class says so: asking whether an
/// index is within it, or how many a drop leaves, is then answered here
/// rather than asked. A length known only to lie in a range is left a word:
/// converting it to a class saying so costs more where it is read than the
/// questions it answers save.
fn counted(b: &mut super::Builder, lowered: LoweredValue, count: barb::Bounds) -> LoweredValue {
    let LoweredValue::Flat { leaves, values } = &lowered else {
        return lowered;
    };
    if *leaves != sequence_run() || count.high != Some(count.low) {
        return lowered;
    }
    let len = b.constant(Class::Bounded(count), count.low);
    LoweredValue::Flat {
        leaves: *leaves,
        values: [values[0], values[1], len].as_slice().into(),
    }
}

/// Whether `index` is surely below `len`: the most it can be is less than
/// the least `len` can be, so asking would answer yes every time.
fn below(b: &super::Builder, index: ValueId, len: ValueId) -> bool {
    let most = b.class(index).facts().and_then(|facts| facts.high);
    let least = b.class(len).facts().map(|facts| facts.low);
    matches!((most, least), (Some(most), Some(least)) if most < least)
}

/// The run [`SEQUENCE_LEAVES`] occupy.
fn sequence_run() -> barb::Range {
    barb::Range::of(0, SEQUENCE_LEAVES.len())
}

impl Storage {
    fn carried(self) -> bool {
        match self {
            Self::Scalar | Self::Cell | Self::Flat(_) | Self::Seq | Self::Tagged(_) => true,
            Self::Erased => false,
            Self::Undemanded => panic!("a lowered type must have been demanded"),
        }
    }

    /// What a value is held as, given what the tier above proved about it.
    /// Only a scalar's class reads the bounds.
    fn representation(self, bounds: barb::Bounds) -> Option<Carried> {
        match self {
            Self::Scalar => Some(Carried::One(width(bounds))),
            Self::Cell => Some(Carried::One(Class::Cell)),
            Self::Flat(leaves) | Self::Tagged(leaves) => Some(Carried::Flat(leaves)),
            Self::Seq => Some(Carried::Flat(sequence_run())),
            Self::Erased => None,
            Self::Undemanded => panic!("a lowered type must have been demanded"),
        }
    }
}

/// What one source value is held in: one machine value at a class, or a
/// flat product's leaves, at the classes its run in the leaf pool says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Carried {
    One(Class),
    Flat(barb::Range),
}

/// The classes a value is held at, one per machine value.
fn classes<'a>(leaves: &'a [Class], carried: &'a Carried) -> &'a [Class] {
    match carried {
        Carried::One(class) => std::slice::from_ref(class),
        Carried::Flat(run) => &leaves[run.range()],
    }
}

/// The machine values holding one source value.
#[derive(Clone, Debug)]
enum LoweredValue {
    One(ValueId),
    /// A product's leaves, at the classes of its run in the leaf pool.
    Flat {
        leaves: barb::Range,
        values: Rc<[ValueId]>,
    },
}

impl LoweredValue {
    /// What `values` hold, where they are held as `carried` says.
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

    /// The one value a scalar or a cell is held in.
    ///
    /// # Panics
    /// If this is a product held flat, which nothing reads as one value.
    fn one(&self) -> ValueId {
        match self {
            Self::One(value) => *value,
            Self::Flat { .. } => panic!("a scalar or a cell, not a flat product"),
        }
    }

    fn carried(&self, b: &super::Builder) -> Carried {
        match self {
            Self::One(value) => Carried::One(b.class(*value)),
            Self::Flat { leaves, .. } => Carried::Flat(*leaves),
        }
    }
}

/// The narrowest class holding every value a term answers. A width is what
/// a value needs and not what it wraps at, so this narrows nothing: what a
/// target holds it in is whatever it has that is at least this wide.
///
/// Where nothing bounds the values, only an arbitrary-precision natural
/// preserves the semantics. A target may reject it, but may not wrap it.
fn width(bounds: barb::Bounds) -> Class {
    // Everything worked out above is carried, not just how wide it makes
    // the value: what a value can be is what says whether reading it at
    // another width takes anything off it. The singleton zero needs no
    // value bits and is still a scalar; physical storage and
    // calling-convention slots are target decisions.
    if bounds.width().is_some() {
        Class::Bounded(bounds)
    } else {
        Class::Natural
    }
}

/// A type with no constructors has no values, so nothing holds one and
/// nothing is passed. What is said to answer one does not answer.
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
fn known_object(b: &mut super::Builder, id: super::KnownId, class: Class) -> ValueId {
    let known = b.known_of(id);
    if let Some(tag) = known.tag
        && known.leaves.is_empty()
    {
        let shape = known.shape;
        return b.cell(tag, shape, &[]);
    }
    b.push_known(id, class)
}

/// What a term answers: a value, nothing because its type carries nothing,
/// or nothing ever because the term does not come back.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReturnValue<T> {
    Value(T),
    Nothing,
    Never,
}

impl<T> From<Option<T>> for ReturnValue<T> {
    /// What something that may hold a value answers. A type carrying nothing
    /// holds none, and that is `Nothing`: it is the term that says `Never`,
    /// not the storage.
    fn from(value: Option<T>) -> Self {
        value.map_or(Self::Nothing, Self::Value)
    }
}

impl<T> ReturnValue<T> {
    /// The value, where there is one. `Nothing` and `Never` both hold none:
    /// what tells them apart is what a region does after them, not what it
    /// carries out.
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

/// A value at the width that reads it, where what reads it was worked
/// out from the same bounds the value was.
///
/// A class is what a term could need rather than what it does: a field
/// stepped down from a scrutinee is held at the scrutinee's width, while the
/// tier above may have proved it smaller. So narrowing here takes nothing
/// off, and what it narrows to is a width that tier chose.
///
/// Nothing like that holds where a width came from outside. A routine reads
/// what it reads whatever a program worked out, so a value not fitting one
/// is a program refused rather than a value quietly made to fit -- which is
/// what [`super::model::Op::Convert`] is for, a program asking.
fn met(b: &mut super::Builder, arg: ValueId, required: Class) -> ValueId {
    if b.class(arg).fits(required) {
        arg
    } else {
        b.convert(required, arg)
    }
}

/// Where two arms meet: what they leave with is one place, so it is as wide
/// as either of them needs. A flat product's leaves are held at the classes
/// its type says, so two arms answering one already agree.
fn widest(lowered: ReturnValue<Carried>, other: ReturnValue<Carried>) -> ReturnValue<Carried> {
    match (lowered.into_option(), other.into_option()) {
        (Some(Carried::One(lowered)), Some(Carried::One(other))) => {
            ReturnValue::Value(Carried::One(super::arithmetic::widest(lowered, other)))
        }
        (Some(flat @ Carried::Flat(_)), Some(Carried::Flat(_))) => ReturnValue::Value(flat),
        (Some(_), Some(_)) => unreachable!("all arms of a match must return the same type"),
        _ => lowered.or(other),
    }
}

/// A tagged arm and the join of this arm with all following arms.
struct TagArm {
    arm: barb::Arm,
    suffix: ReturnValue<Carried>,
}

// Analyze each body once, then accumulate joins backward. Returning arms of a
// well-typed match agree on whether they carry a value, so widest is associative
// here. Keep the narrower suffix joins, not just the width of the whole match.
fn tag_plan(
    arms: impl Iterator<Item = barb::Arm>,
    mut result: impl FnMut(barb::Body) -> ReturnValue<Carried>,
) -> Vec<TagArm> {
    let mut planned: Vec<_> = arms
        .map(|arm| TagArm {
            suffix: result(arm.body),
            arm,
        })
        .collect();
    let mut suffix = ReturnValue::Never;
    for arm in planned.iter_mut().rev() {
        suffix = widest(arm.suffix, suffix);
        arm.suffix = suffix;
    }
    planned
}

/// Leave an arm with what its body answered. An arm that does not come back
/// never reaches the join, so it carries nothing there.
fn yielded(b: &mut super::Builder, result: ReturnValue<LoweredValue>, classes: &[Class]) {
    match result {
        ReturnValue::Value(lowered) => {
            let values: Vec<_> = lowered
                .values()
                .iter()
                .zip(classes)
                .map(|(&value, &class)| met(b, value, class))
                .collect();
            b.yield_(&values);
        }
        ReturnValue::Nothing => b.yield_(&[]),
        ReturnValue::Never => (),
    }
}

/// A function lowered as a loop, and the loops it holds where it answers
/// that call it in tail position: inner loops whose rounds go on to its next
/// one, as a loop nested in another goes on to the outer loop's next round
/// when it ends.
struct LoopBody {
    body: barb::Body,
    tails: Vec<barb::ExprId>,
    nested: Vec<barb::FnId>,
}

struct Round {
    id: barb::FnId,
    nested: Vec<barb::FnId>,
    /// What it goes round with, one class per machine value.
    params: Vec<Class>,
    destination: ReturnTo,
}

#[derive(Clone)]
enum ReturnTo {
    Entry,
    /// The classes a function answers at, one per machine value.
    Function(Vec<Class>),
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
            let result = met(b, result, Class::Word);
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
        (ReturnValue::Nothing, ReturnTo::Entry) => {
            let status = b.constant(Class::Word, 0);
            b.ret(&[status]);
        }
        (ReturnValue::Nothing, ReturnTo::Function(_)) => b.ret(&[]),
        (ReturnValue::Never, _) => (),
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct CallSite {
    function: barb::FnId,
    arguments: barb::Range,
}

#[derive(Clone, Copy)]
struct BuiltRoutine<'a> {
    routine: &'a Routine,
    implementation: &'a Built,
    primitive: FunctionId,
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
    barb: &'a barb::Program,
    facts: &'a barb::Facts,
    /// Whether a value of each barb type takes a place, by type.
    carries: Vec<Storage>,
    /// Every flat product's leaf classes, one run per product type.
    leaves: Vec<Class>,
    /// Which source parameters survive into each machine signature.
    takes: Vec<Vec<bool>>,
    callees: Vec<Callee<'a>>,
    /// The first thing emission found it cannot lay out, read back once a
    /// body is built. Region callbacks answer values rather than results,
    /// so a refusal is kept here instead of returned from each of them.
    error: std::cell::RefCell<Option<String>>,
    /// What each constant called so far answers, where it answers a value
    /// formed of known parts.
    formed_calls: std::cell::RefCell<std::collections::HashMap<barb::FnId, Option<Rc<Formed>>>>,
    /// The function being lowered as a loop, and the calls of itself in
    /// tail position, each of which goes round again rather than calling.
    looping: std::cell::RefCell<Vec<barb::ExprId>>,
    /// The loops being lowered whose held loops go on to their next round,
    /// the innermost last: the function's own, and each held loop inside it.
    round: std::cell::RefCell<Vec<Round>>,
    /// The calls, in tail position, that a held loop makes of the function
    /// holding it, each of which leaves the held loop for the function's
    /// next round.
    onward: std::cell::RefCell<Vec<barb::ExprId>>,
    /// Where among the entry's parameters the arguments' count and array
    /// are, and the routine making the list of strings from them, where the
    /// program reads the list.
    arguments: Option<EntryArguments>,
}

/// Local values, one entry per source local: `None` where it carries nothing.
type Locals = [Option<LoweredValue>];

impl Lowering<'_> {
    /// What a term answers as. Two scalar values of one type may be held
    /// at different widths, while an aggregate keeps the representation
    /// selected for its source type.
    fn carried(&self, ty: barb::TypeId, bounds: barb::Bounds) -> Carried {
        self.carries[ty.index()]
            .representation(bounds)
            .expect("a carried type has a class")
    }

    fn classes<'a>(&'a self, carried: &'a Carried) -> &'a [Class] {
        classes(&self.leaves, carried)
    }

    /// What a join carries out, one class per machine value.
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
        let leaves = self
            .field_carried(push, element)
            .map(|carried| self.classes(&carried).to_vec())
            .unwrap_or_default();
        b.shape(&leaves)
    }

    /// The shape of each element of a sequence of type `ty`.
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

    /// What each field of `ctor` is held as, in order.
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
        let Callee::Function(into) = self.callees[id.index()] else {
            unreachable!("only machine functions have bodies to lower");
        };
        let entry = self.barb.entry() == id;
        let destination = self.return_destination(id);
        if let Some(plan) = self.loop_plan(id, body) {
            let ids = FunctionIds {
                source: id,
                machine: into,
            };
            self.looped(machine, ids, plan, &destination)?;
        } else {
            machine.try_define(into, |b, params| {
                let params = if entry {
                    self.build_entry_arguments(b, params)
                } else {
                    params.to_vec()
                };
                let result = self.lower_function_result(b, id, body, &params);
                returned(b, result, &destination)
            })?;
        }
        // A body is built before this can be read: emission answers values,
        // and what it could not lay out is said once, here, where lowering
        // can still refuse the program.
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
        ReturnTo::Function(
            self.carries[result.index()]
                .representation(self.facts.result_bounds(id))
                .map_or_else(Vec::new, |carried| self.classes(&carried).to_vec()),
        )
    }

    /// The entry's parameters, with the arguments' count and array made the
    /// list of strings the program holds.
    fn build_entry_arguments(&self, b: &mut super::Builder, params: &[ValueId]) -> Vec<ValueId> {
        let Some(EntryArguments { at, input }) = self.arguments else {
            return params.to_vec();
        };
        // How many there are is the count: a program that asks only that
        // reads no list, and the call making one goes.
        let (list, arguments) = match input {
            ArgumentInput::Array(constructor) => {
                let list = b.call(constructor, &[params[at], params[at + 1]]);
                ([list[0], list[1]], 2)
            }
            ArgumentInput::Count => {
                let strings = b.shape(&SEQUENCE_LEAVES);
                ([b.buffer_empty(strings), b.constant(Class::Word, 0)], 1)
            }
        };
        let mut params = params.to_vec();
        params.splice(at..at + arguments, [list[0], list[1], params[at]]);
        params
    }

    /// Each of `count` strings whose addresses lie from `array`, a word of
    /// `word` bytes each, as a sequence of byte strings: pushed from the
    /// last, each read up to the nought byte that ends it.
    fn arguments(
        b: &mut super::Builder,
        count: ValueId,
        array: ValueId,
        word: u64,
        bytes: Class,
    ) -> [ValueId; 3] {
        let strings = b.shape(&SEQUENCE_LEAVES);
        let empty = b.buffer_empty(strings);
        let none = b.constant(Class::Word, 0);
        let built = b.loop_(&[empty, none, none], &SEQUENCE_LEAVES, |b, state| {
            let (buffer, first, len) = (state[0], state[1], state[2]);
            let done = b.compare(Relation::Equal, len, count);
            b.exit_if(done, |b| b.break_(&[buffer, first, len]));
            let one = b.constant(Class::Word, 1);
            let rest = b.binary(Binary::Sub, count, len);
            let index = b.binary(Binary::Sub, rest, one);
            let width = b.constant(Class::Word, word);
            let offset = b.binary(Binary::Mul, index, width);
            let base = b.convert(Class::Word, array);
            let slot = b.binary(Binary::Add, base, offset);
            let slot = b.convert(Class::Address, slot);
            let start = b.load(super::Width::Word, slot, super::Offset::Words(0));
            let start = b.convert(Class::Address, start);
            let length = Self::terminated(b, start);
            let text = Self::pushed_bytes(b, start, length, bytes);
            let [longer, earlier] =
                b.buffer_push(BufferSlice::new(buffer, first, len), strings, &text);
            let more = b.binary(Binary::Add, len, one);
            b.continue_(&[longer, earlier, more]);
        });
        [built[0], built[1], built[2]]
    }

    /// How many bytes lie from `start` before a nought one.
    fn terminated(b: &mut super::Builder, start: ValueId) -> ValueId {
        let none = b.constant(Class::Word, 0);
        b.loop_(&[none], &[Class::Word], |b, state| {
            let len = state[0];
            let base = b.convert(Class::Word, start);
            let place = b.binary(Binary::Add, base, len);
            let place = b.convert(Class::Address, place);
            let byte = b.load(super::Width::Byte, place, super::Offset::Bytes(0));
            let zero = b.constant(Class::Word, 0);
            let ended = b.compare(Relation::Equal, byte, zero);
            b.exit_if(ended, |b| b.break_(&[len]));
            let one = b.constant(Class::Word, 1);
            let more = b.binary(Binary::Add, len, one);
            b.continue_(&[more]);
        })[0]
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
        self.barb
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
                    counted(b, LoweredValue::of(carried, &values), *bounds)
                })
            })
            .collect()
    }

    /// Each binding takes the next local, then the tail answers.
    fn body(
        &self,
        b: &mut super::Builder,
        body: barb::Body,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) -> ReturnValue<LoweredValue> {
        let bindings = self.barb.bindings(body.bindings);
        let modular = modular_powers::find(self, body, locals.len());
        // Values known outright, each built where something first reads it
        // rather than where it is bound: a body binding six hundred records
        // and then a list of them held every record's parts across every
        // push. One nothing reads is never built.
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
                let inputs = modular.at(at).map_or(Vec::new(), |inputs| inputs.to_vec());
                self.build_read(b, (binding, &inputs), &mut deferred, locals, statics);
            }
            let value = match self.body_expr(b, binding, modular.at(at), locals, statics) {
                ReturnValue::Value(value) => {
                    Some(counted(b, value, self.facts.expression_bounds(binding)))
                }
                ReturnValue::Nothing => None,
                ReturnValue::Never => return ReturnValue::Never,
            };
            locals.push(value);
            statics.push(settled.fact);
        }
        // A modular power's call answers no value formed of known parts.
        if let Some(lowered) = self.formed_tail(b, body.tail, statics) {
            return ReturnValue::Value(lowered);
        }
        if !deferred.is_empty() {
            let inputs = modular
                .at(bindings.len())
                .map_or(Vec::new(), |inputs| inputs.to_vec());
            self.build_read(b, (body.tail, &inputs), &mut deferred, locals, statics);
        }
        self.body_expr(b, body.tail, modular.at(bindings.len()), locals, statics)
    }
}
