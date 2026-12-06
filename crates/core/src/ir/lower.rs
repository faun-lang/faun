//! Lowering barb into the machine tier.
//!
//! This is where a value stops being a term and becomes storage, which is
//! this tier's job rather than barb's or a target's. The rules so far:
//!
//! - a spine-shaped type whose elements carry nothing is an unbounded
//!   natural. Proven bounds can select a fixed width; unknown bounds cannot.
//!   `Zero` is nought, `Succ(n)` is `n + 1`, and a match tests for nought.
//! - a type with no constructors has no values, so a term answering one
//!   does not answer: what it does is laid out, and nothing after it is.
//! - a type with one value says nothing by being itself, so it is not held:
//!   nothing is passed, nothing is tested, and its one arm runs.
//! - a one-constructor, one-field product has the representation of its field;
//!   construction and projection add no machine operation. This is asked
//!   before anything asks whether a value is held as a cell, since a wrapper
//!   around a product is held as that product.
//! - a product -- one constructor, several fields -- is held flat: as the
//!   values its fields are held as, end to end, with no object of its own.
//!   Constructing one allocates nothing and taking it apart reads nothing.
//!   Whether it fits a target's registers is the target's question, answered
//!   by [`crate::ir::fit`]. A product on a cycle made only of products has no
//!   values, and one with more than [`FLAT_LEAVES`] leaves is a cell: a
//!   value that large is cheaper shared than copied.
//! - a sequence -- a two-constructor sum whose step holds one element and
//!   the rest of itself -- is a buffer and a length, held flat like a
//!   product of two leaves. The sequence is the buffer's last `len`
//!   elements, so its rest is the same buffer one shorter: taking a sequence
//!   apart builds nothing, and adding to one writes in place where nothing
//!   else holds the buffer. A definition recognized as its length is never
//!   emitted; a call to one reads the length leaf. Nor is one recognized as
//!   putting one sequence's elements before another's, reversed or in
//!   order: a call to one is a single buffer operation.
//! - a bounded, nonrecursive sum of numbers and at most one sequence buffer
//!   per arm is held flat: a tag, scalar slots, natural slots, then an optional
//!   buffer slot. An unused numeric slot holds zero. An unused buffer slot
//!   holds an immortal empty buffer, safe to retain and release like any other.
//! - everything else with fields is a managed cell.
//! - a cell's fields are held at the class the cell says, which is the class
//!   a projection reads them back at. A field held flat is its leaves, laid
//!   inline among the cell's own fields.
//!
//! Nothing here recognises a routine by name. What a call to something
//! outside hands over is read off that routine's contract, so a byte string
//! becoming an address and a length is one entry in [`crate::platform::Takes`]
//! rather than a rule about one routine.
//!
//! Targets without arbitrary-precision support reject that class explicitly.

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

/// Lower a whole program, or say what it holds that this tier cannot yet
/// represent.
///
/// Ranges are worked out here, from what the program says and what the
/// target says of values from outside it: what its routines answer and what
/// it hands the entry. Barb knows no target, so how wide anything is held is
/// decided here, and the program's own facts are left as they were.
///
/// # Errors
///
/// Names the first type whose representation is not decided.
pub fn lower(optimized: &barb::Optimized, routines: &Routines) -> Result<Program, String> {
    Prepared::new(optimized, routines).build_with_arguments()
}

/// [`lower`], for a program built by hand and not optimized: what a test of
/// a shape the schedule would have rewritten lowers.
///
/// # Errors
/// As [`lower`].
#[cfg(test)]
pub(crate) fn lower_built(program: &barb::Program, routines: &Routines) -> Result<Program, String> {
    lower(&built(program, routines), routines)
}

/// `program`, built by hand, as lowering for `routines` reads it, without
/// the schedule.
#[cfg(test)]
pub(crate) fn built(program: &barb::Program, routines: &Routines) -> barb::Optimized {
    barb::test_support::unoptimized(program.clone(), &barb_target(program, routines))
}

/// The same, where the program is known to read only how many arguments it
/// was handed: the list is never made, and nothing of it is left to hold.
///
/// # Errors
/// As [`lower`].
pub fn lower_counting_arguments(
    optimized: &barb::Optimized,
    routines: &Routines,
) -> Result<Program, String> {
    Prepared::new(optimized, routines).counted()
}

/// The name of the routine making the arguments a list, which a caller may
/// look for to learn whether anything still reads the list.
pub const BUILD_ARGUMENTS: &str = "host.arguments";

/// What the entry does with the arguments it is handed.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Arguments {
    /// Makes them the list of strings the program holds.
    Constructed,
    /// Counts them, and holds an empty list the program never reads.
    Counted,
}

/// Barb optimized for the target and its facts, shared by both ways of
/// passing arguments.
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

/// Lay out the prepared program with the selected way of passing arguments.
fn lowered(
    program: &barb::Program,
    routines: &Routines,
    facts: &barb::Facts,
    required: Arguments,
) -> Result<Program, String> {
    let entry = program.entry();
    // Only values actually lowered need a representation. Merely declaring
    // a library type (or retaining an old expression in the arena) does not.
    let demand = Demand::discover(program, facts, routines, entry)?;
    let (entry_params, arguments) = entry_parameters(&demand, entry, routines, required)?;
    let (mut machine, main) = begun(program, entry, &entry_params);
    let callees = declare(&demand, routines, &mut machine, (entry, main))?;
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
        arguments: arguments.map(|at| {
            let constructor = (required == Arguments::Constructed)
                .then(|| declare_argument_builder(&mut machine, routines, bytes));
            (at, constructor)
        }),
    };
    for (id, callee) in program.function_ids().zip(&lowering.callees) {
        if matches!(callee, Callee::Function(_)) && program.function(id).body().is_some() {
            lowering.function(&mut machine, id)?;
        }
    }
    validate(&machine)?;
    Ok(constant_calls::replace_constant_calls(&machine))
}

/// Carry semantic summaries into machine IR; never remove its terminators.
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

/// The machine program, begun with its entry taking `params`.
fn begun(
    program: &barb::Program,
    entry: barb::FnId,
    params: &NamedParams,
) -> (Program, FunctionId) {
    let borrowed: Vec<_> = params
        .iter()
        .map(|(name, class)| (name.as_str(), *class))
        .collect();
    Program::new_with_params(program.name(program.function(entry).name), &borrowed)
}

/// Parameters by name and class, in order.
type NamedParams = Vec<(String, Class)>;

/// The entry's parameters as a machine hands them over, and where among them
/// the arguments are, where the entry reads them. The arguments come as C
/// lays them out, a count and where their addresses lie, and are made a list
/// of strings where the entry begins; only a program reading the list is
/// handed where it lies. Each is held as the target's startup table says.
fn entry_parameters(
    demand: &Demand<'_>,
    entry: barb::FnId,
    routines: &Routines,
    required: Arguments,
) -> Result<(NamedParams, Option<usize>), String> {
    let mut params = demand.named_params(entry);
    let arguments = params.windows(3).position(|run| {
        run == [
            ("args.0".to_owned(), Class::Buffer),
            ("args.1".to_owned(), Class::Word),
            ("args.2".to_owned(), Class::Word),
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
                    .map(|value| (name.to_owned(), value.class))
                    .ok_or_else(|| format!("the target hands the entry no `{name}`"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        params.splice(at..at + SEQUENCE_LEAVES.len(), arguments);
    }
    Ok((params, arguments))
}

/// The routine making the arguments a list of strings, which does nothing
/// else, so a call of it nothing reads goes.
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
        let list = Lowering::arguments(b, (args[0], args[1]), (word, bytes));
        b.ret(&list);
    });
    machine.mark_inert(constructor);
    constructor
}

/// A run of bytes known before the program runs, as a local holding one is:
/// all of it, or all but as many of its first as a local counts.
#[derive(Clone, Copy)]
struct Known {
    value: barb::ConstId,
    skip: Option<barb::Atom>,
}

/// What lowering knows of a local before the program runs: a run of bytes
/// something outside may read where it lies, or a value formed of known
/// parts alone, which is laid out in the image rather than built.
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

/// A value formed of known parts alone.
enum Formed {
    /// One the tier above worked out.
    Constant(barb::ConstId),
    /// The leaves it is carried in, one for a value carried as one.
    Leaves(Rc<[super::KnownLeaf]>),
    /// A sequence of one element, its leaves, before a known rest, and how
    /// long the whole is: laid out, element after element, only where it
    /// is read, so a list written out as pushes is laid out once.
    Pushed {
        element: Vec<super::KnownLeaf>,
        rest: Rc<Self>,
        len: u64,
    },
}

/// One entry per source function; no fabricated IDs for non-functions.
#[derive(Clone)]
enum Callee<'a> {
    Unreachable,
    Instruction(barb::Operation),
    /// Answered by the target's own IEEE 754 instruction.
    Float(barb::float::Float),
    Rotation(barb::Rotation),
    /// A count of a word's bits, on a machine whose word is this many bits:
    /// answered by the machine's own instruction where it has one, and
    /// otherwise worked out where it is called with shifts and masks.
    Count(barb::BitCount, u16, bool),
    /// Answered from how the sequence it is handed is held.
    Sequence(barb::SequenceOperation),
    Function(FunctionId),
    /// Running out of room: what a walk building a list a step at a time
    /// calls where it is handed more steps than a list could hold elements.
    /// The routine it calls leaves as one allocation too large does.
    TooLong(FunctionId),
    /// A routine nothing calls as the program runs, though code it never
    /// reaches names it: a call that does not come back, to the function
    /// it is, which stops the program, were it ever made.
    NeverCalled(FunctionId),
    /// A number handed on as a list's length: itself, where it is no more
    /// than the longest list a target holds, and running out of room, with
    /// the routine `TooLong` calls, where it is. Itself alone where the
    /// target says nothing of how long a list may be.
    AsLength(Option<(u64, FunctionId)>),
    /// A loop called from one place, written there: nothing else calls it,
    /// so it need not be a function of its own. What it goes round with,
    /// and what it leaves with, at the classes a function would take them.
    Inline {
        params: Vec<Class>,
        returns: Vec<Class>,
    },
    External {
        id: FunctionId,
        routine: &'a Routine,
        /// What each argument it is handed becomes, after erasure.
        host_args: Vec<HostArgument>,
    },
    /// A routine built here on a primitive, which reads or fills bytes
    /// where they lie.
    Built {
        routine: &'a Routine,
        built: &'a Built,
        primitive: FunctionId,
    },
}

/// `count` of the bits of `value`, a number of the count's width and no
/// wider than a word: the machine's instruction where it has one, and
/// otherwise shifts and masks written where the count is asked for.
fn bits_of(
    b: &mut super::Builder,
    count: barb::BitCount,
    value: ValueId,
    (word, has_native_count): (u16, bool),
) -> ValueId {
    if has_native_count {
        return b.count(count, value);
    }
    let bits = count.bits;
    let ones = |b: &mut super::Builder, value: ValueId| ones(b, bits, value, word);
    match count.count {
        barb::Count::Ones => ones(b, value),
        // Every bit below the highest set one set, so that what is not set
        // is what lies above it.
        barb::Count::LeadingZeros => {
            let class = Class::fixed(bits);
            let mut smeared = value;
            let mut by = 1;
            while by < bits {
                let moved = b.shift(class, super::Direction::Down, smeared, by);
                smeared = b.binary_at(class, Binary::Or, smeared, moved);
                by *= 2;
            }
            let set = ones(b, smeared);
            let most = counted_class(bits);
            let width = b.constant(most, u64::from(bits));
            b.binary_at(most, Binary::Sub, width, set)
        }
        // The bits below the lowest set one are the set bits of `!x & (x -
        // 1)`, taken modulo the width: every bit, where `x` is nought.
        barb::Count::TrailingZeros => {
            let class = Class::fixed(bits);
            let all = mask(bits);
            let less = if class.wraps() {
                let one = b.constant(class, 1);
                b.binary_at(class, Binary::Sub, value, one)
            } else {
                let wider = Class::fixed(bits + 1);
                let all_of = b.constant(wider, all);
                let more = b.binary_at(wider, Binary::Add, value, all_of);
                b.convert(class, more)
            };
            let every = b.constant(class, all);
            let unset = b.binary_at(class, Binary::Xor, value, every);
            let below = b.binary_at(class, Binary::And, unset, less);
            ones(b, below)
        }
    }
}

/// Every bit of a number `bits` wide.
const fn mask(bits: u16) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

/// What a count of a number `bits` wide can be: nought to the width.
fn counted_class(bits: u16) -> Class {
    Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(u64::from(bits)),
    })
}

/// The set bits of `value`, a number `bits` wide, as Hacker's Delight
/// counts them: in pairs, then nibbles, then bytes. The bytes are summed by
/// one product where the machine's word is at least 32 bits, as rustc sums
/// them, and by shifting on a narrower one, which would work a product out
/// with a routine of its own.
fn ones(b: &mut super::Builder, bits: u16, value: ValueId, word: u16) -> ValueId {
    let class = Class::fixed(bits);
    let all = mask(bits);
    let pattern = |b: &mut super::Builder, of: u64| b.constant(class, of & all);
    let down = |b: &mut super::Builder, value: ValueId, by: u16| {
        b.shift(class, super::Direction::Down, value, by)
    };
    // Each pair of bits holds how many of its two were set, which is never
    // more than the pair was, so nothing is borrowed.
    let halves = down(b, value, 1);
    let odd = pattern(b, 0x5555_5555_5555_5555);
    let high = b.binary_at(class, Binary::And, halves, odd);
    let pairs = b.binary_at(class, Binary::Sub, value, high);
    // Each nibble holds how many of its four were set.
    let even = pattern(b, 0x3333_3333_3333_3333);
    let low = b.binary_at(class, Binary::And, pairs, even);
    let moved = down(b, pairs, 2);
    let upper = b.binary_at(class, Binary::And, moved, even);
    let nibbles = b.binary_at(class, Binary::Add, low, upper);
    // Each byte holds how many of its eight were set.
    let moved = down(b, nibbles, 4);
    let both = b.binary_at(class, Binary::Add, nibbles, moved);
    let nibble = pattern(b, 0x0f0f_0f0f_0f0f_0f0f);
    let mut summed = b.binary_at(class, Binary::And, both, nibble);
    let most = counted_class(bits);
    if bits > 8 && word >= 32 {
        // A product by a byte of one in every byte adds every byte into
        // the highest, taken modulo sixty-four bits, which wrap.
        let wide = Class::fixed(64);
        let lowered = b.convert(wide, summed);
        let ones = b.constant(wide, 0x0101_0101_0101_0101 & all);
        let product = b.binary_at(wide, Binary::Mul, lowered, ones);
        let top = b.shift(wide, super::Direction::Down, product, bits - 8);
        let low_byte = b.constant(wide, 0xff);
        let counted = b.binary_at(wide, Binary::And, top, low_byte);
        return b.convert(most, counted);
    }
    // And the lowest byte, once each byte is added into it, how many of
    // them all were.
    let mut by = 8;
    while by < bits {
        let moved = down(b, summed, by);
        summed = b.binary_at(class, Binary::Add, summed, moved);
        by *= 2;
    }
    let low_byte = b.constant(class, 0xff & all);
    let counted = b.binary_at(class, Binary::And, summed, low_byte);
    b.convert(most, counted)
}

/// `count` of each word of `value`, a number wider than one word, at a
/// word's width, the lowest word's first.
fn word_counts(
    b: &mut super::Builder,
    count: barb::BitCount,
    value: ValueId,
    (word, has_native_count): (u16, bool),
) -> Vec<ValueId> {
    let part = barb::BitCount {
        count: count.count,
        bits: word,
    };
    (0..count.bits / word)
        .map(|at| {
            let moved = if at == 0 {
                value
            } else {
                // A shift answers at its operand's width, and the word is
                // then read below it.
                let class = b.class(value);
                b.shift(class, super::Direction::Down, value, at * word)
            };
            let piece = b.convert(Class::fixed(word), moved);
            bits_of(b, part, piece, (word, has_native_count))
        })
        .collect()
}

/// `count` of the bits of `value`, on a machine whose word is `word` bits:
/// one count where the value fits a word, and otherwise one a word, put
/// together. A word's count of zeros is the word's width only where the
/// word is nought, and only then does the count go on into the next word.
fn bits_counted(
    b: &mut super::Builder,
    count: barb::BitCount,
    value: ValueId,
    (word, has_native_count): (u16, bool),
) -> ValueId {
    if count.bits <= word {
        return bits_of(b, count, value, (word, has_native_count));
    }
    let most = Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(u64::from(count.bits)),
    });
    let counts = word_counts(b, count, value, (word, has_native_count));
    // Where a word is nought, its count, the word's width, and what the
    // words after it count.
    let onward = |b: &mut super::Builder, here: ValueId, after: ValueId| {
        let class = b.class(here);
        let whole = b.shift(
            class,
            super::Direction::Down,
            here,
            u16::try_from(word.trailing_zeros()).expect("a word's width"),
        );
        let more = b.binary_at(most, Binary::Mul, whole, after);
        b.binary_at(most, Binary::Add, here, more)
    };
    match count.count {
        barb::Count::Ones => counts[1..].iter().fold(counts[0], |sum, &next| {
            b.binary_at(most, Binary::Add, sum, next)
        }),
        barb::Count::TrailingZeros => counts
            .iter()
            .rev()
            .copied()
            .reduce(|after, here| onward(b, here, after))
            .expect("a count of at least one word"),
        barb::Count::LeadingZeros => counts
            .iter()
            .copied()
            .reduce(|after, here| onward(b, here, after))
            .expect("a count of at least one word"),
    }
}

/// What one argument of a call to something outside becomes.
///
/// A byte string is not one machine value, so what a routine is handed is
/// not always what a program wrote. This is read from the routine's
/// contract, so a second routine taking a string needs nothing added here.
#[derive(Clone, Copy, PartialEq, Eq)]
enum HostArgument {
    Value(Class),
    Bytes,
}

/// What a call hands over, for saying so beside what a routine reads.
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
    (entry, main): (barb::FnId, FunctionId),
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
        // A definition the tier below has an instruction for is never
        // emitted: its callers write the instruction instead. Neither is one
        // nothing reaches, which has no callers to write anything.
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
        let (_, returns) = demand.signature(id);
        let named = demand.named_params(id);
        let named: Vec<_> = named
            .iter()
            .map(|(name, class)| (name.as_str(), *class))
            .collect();
        // External functions carry the provider's machine contract. They
        // share function IDs and calls with bodies, not the narrowing policy.
        if written[id.index()] {
            let (params, returns) = demand.signature(id);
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
                // A provider may answer for several source declarations.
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
                    return Err(format!("nothing answers for `{name}`"));
                };
                // A routine the walk found nothing calling is named only
                // where the program never goes, so nothing bounds what it
                // would be handed, and nothing need: a call to it is never
                // made, and stands as one that does not come back.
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
                        let verb = if culprits.len() == 1 { "hands" } else { "hand" };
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
                            "nothing answers for `{through}`, which `{outside}` is built on"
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

/// The most a number handed on as a list's length is taken to be: the
/// longest list the target holds, where what is worked out of one still fits
/// a word with sixteen bits to spare, as a 47-bit length does a 64-bit word.
/// Where a length is nearly a word, a product of one is wider than a word,
/// worked out a word at a time, which costs more than a natural's arithmetic
/// on the small numbers it mostly is; there a length is handed on as it is.
fn forwarded_length_bound(routines: &Routines) -> Option<u64> {
    let word = routines.word();
    let most = routines.length().high?;
    let bits = u16::try_from(u64::BITS - most.leading_zeros()).ok()?;
    (bits + 16 <= word).then_some(most)
}

/// The routine a program calls where it has run out of room: it leaves with
/// the status an allocation too large leaves with.
fn out_of_room(machine: &mut Program) -> FunctionId {
    let exit = machine.external("exit!", &[Class::Word], super::Returns::Never);
    let fail = machine.declare_never("seq.too_long", &[]);
    machine.define(fail, |b, _| {
        let status = b.constant(Class::Word, 2);
        b.call(exit, &[status]);
    });
    fail
}

/// What a call never made calls in its place: the program stopped, with
/// the status a broken invariant has, were it ever reached.
fn never_called(machine: &mut Program) -> FunctionId {
    let exit = machine.external("exit!", &[Class::Word], super::Returns::Never);
    let fail = machine.declare_never("never.called", &[]);
    machine.define(fail, |b, _| {
        let status = b.constant(Class::Word, 70);
        b.call(exit, &[status]);
    });
    fail
}

/// Which loops are written where they are called rather than as functions
/// of their own: each called from one place besides itself, or from one
/// place besides itself and the loops it holds. A loop it holds is written
/// where it answers and goes on to its next round only by calling it as
/// what it answers, which lowering makes leave for that round rather than
/// call it; so that one place must hold it too, being a function lowered
/// as a loop, other than the entry, or held itself.
fn written_where_called(demand: &Demand<'_>, entry: barb::FnId) -> Vec<bool> {
    let program = demand.program;
    let looping = loops(demand, entry);
    let sites = outside_calls(program, &demand.reached);
    let mut hosts: Vec<Option<(barb::FnId, barb::ExprId)>> = (0..sites.len())
        .map(|at| match sites[at].as_slice() {
            &[site] if looping[at] => Some(site),
            _ => None,
        })
        .collect();
    loop {
        let mut more = false;
        for id in program.function_ids() {
            let at = id.index();
            if !looping[at] || hosts[at].is_some() {
                continue;
            }
            let rest: Vec<_> = sites[at]
                .iter()
                .filter(|&&(caller, _)| !can_nest_loop(program, &hosts, entry, caller, id))
                .collect();
            let &[&site] = rest.as_slice() else {
                continue;
            };
            hosts[at] = Some(site);
            if can_nest_loop(program, &hosts, entry, id, site.0) {
                more = true;
            } else {
                hosts[at] = None;
            }
        }
        if !more {
            break;
        }
    }
    hosts.iter().map(Option::is_some).collect()
}

/// The IEEE 754 operation a call of `id` is answered by, where Barb
/// recognized one and the machine computes it itself. Barb recognizes the
/// standard's float routines whatever the target; a machine without float
/// instructions walks the routine's body as it would any definition's.
fn float_here(
    facts: &barb::Facts,
    routines: &Routines,
    id: barb::FnId,
) -> Option<barb::float::Float> {
    facts.float(id).filter(|_| routines.floats())
}

/// Whether a call of `id` is answered here without walking its body: an
/// operation, a sequence question, a rotation or a count of a word's bits
/// the tier below writes as what it is, and a float the machine works out
/// itself.
fn is_intrinsic(facts: &barb::Facts, routines: &Routines, id: barb::FnId) -> bool {
    facts.operation(id).is_some()
        || facts.sequence_operation(id).is_some()
        || facts.rotation(id).is_some()
        || facts.bit_count(id).is_some()
        || float_here(facts, routines, id).is_some()
}

/// Which definitions reached are loops lowering may write where they are
/// called: neither the entry nor answered by the tier below.
fn loops(demand: &Demand<'_>, entry: barb::FnId) -> Vec<bool> {
    let (program, facts) = (demand.program, demand.facts);
    program
        .function_ids()
        .map(|id| {
            demand.reached[id.index()]
                && id != entry
                && facts.operation(id).is_none()
                && float_here(facts, demand.routines, id).is_none()
                && facts.sequence_operation(id).is_none()
                && is_recursive_or_diverging(program, id)
        })
        .collect()
}

/// Whether `id` goes round by calling itself only as what it answers, and
/// leaves on some path: a loop. One answering nothing is left a function,
/// since it never leaves, and so is one every path of which goes round
/// again: nothing follows a loop that never leaves.
fn is_recursive_or_diverging(program: &barb::Program, id: barb::FnId) -> bool {
    let Some(body) = program.function(id).body() else {
        return false;
    };
    if uninhabited(program, program.function(id).result) {
        return false;
    }
    let tails = tail_calls(program, id, body);
    !tails.is_empty()
        && leaves(program, id, body)
        && calls_of(program, body, id)
            .iter()
            .all(|expr| tails.contains(expr))
}

/// Every call of each definition from a function reached other than
/// itself, and where, by the definition called: one walk of the program.
fn outside_calls(
    program: &barb::Program,
    reached: &[bool],
) -> Vec<Vec<(barb::FnId, barb::ExprId)>> {
    let mut found = vec![Vec::new(); program.functions().len()];
    for (caller, &reached) in program.function_ids().zip(reached) {
        let Some(body) = program.function(caller).body().filter(|_| reached) else {
            continue;
        };
        let mut waiting = vec![body];
        while let Some(body) = waiting.pop() {
            for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
                match program.expr(expr) {
                    barb::Expr::Call(callee, _) if callee != caller => {
                        found[callee.index()].push((caller, expr));
                    }
                    barb::Expr::Match(_, arms) => {
                        waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
                    }
                    _ => {}
                }
            }
        }
    }
    found
}

/// Whether the loop `lowered`, written where it is called, is written where
/// `host` answers and calls `host` only as what it answers, with `host`
/// lowered as a loop for it to go on to: a function of its own other than
/// the entry, or held itself.
fn can_nest_loop(
    program: &barb::Program,
    hosts: &[Option<(barb::FnId, barb::ExprId)>],
    entry: barb::FnId,
    inner: barb::FnId,
    host: barb::FnId,
) -> bool {
    let mut inner = inner;
    let mut host = host;
    // A chain of hosts is no longer than there are functions.
    for _ in 0..hosts.len() {
        let Some((called_from, site)) = hosts[inner.index()] else {
            return false;
        };
        let (Some(host_body), Some(body)) = (
            program.function(host).body(),
            program.function(inner).body(),
        ) else {
            return false;
        };
        let onward = tail_calls(program, host, body);
        if called_from != host
            || !tails(program, host_body).contains(&site)
            || onward.is_empty()
            || calls_of(program, body, host).len() != onward.len()
        {
            return false;
        }
        match hosts[host.index()] {
            None => return host != entry,
            Some((outer, _)) => (inner, host) = (host, outer),
        }
    }
    false
}

/// Every call of `id` in `body`.
fn calls_of(program: &barb::Program, body: barb::Body, id: barb::FnId) -> Vec<barb::ExprId> {
    let mut found = Vec::new();
    let mut waiting = vec![body];
    while let Some(body) = waiting.pop() {
        for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
            match program.expr(expr) {
                barb::Expr::Call(callee, _) if callee == id => found.push(expr),
                barb::Expr::Match(_, arms) => {
                    waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
                }
                _ => {}
            }
        }
    }
    found
}

/// The definitions calling `callee` with an argument no bound was found
/// for, by name and in the order they are declared: where a routine is
/// refused a number it may not hold, the calls to look at. Each local is
/// bounded as the facts bound it: a parameter by what its definition is
/// handed, a binding by what it answers, and an arm's field by the field.
fn unbounded_callers(
    program: &barb::Program,
    facts: &barb::Facts,
    callee: barb::FnId,
) -> Vec<String> {
    let mut callers = Vec::new();
    for (id, function) in program.function_ids().zip(program.functions()) {
        let Some(body) = function.body() else {
            continue;
        };
        let locals = facts.parameter_bounds(id).to_vec();
        if passes_unbounded_value(program, facts, callee, body, locals) {
            callers.push(format!("`{}`", program.name(function.name)));
        }
    }
    callers
}

/// Whether `body`, its locals bounded by `locals`, calls `callee` with an
/// argument that has no greatest bound.
fn passes_unbounded_value(
    program: &barb::Program,
    facts: &barb::Facts,
    callee: barb::FnId,
    body: barb::Body,
    mut locals: Vec<barb::Bounds>,
) -> bool {
    let unbounded = |locals: &[barb::Bounds], args| {
        program.atoms(args).iter().any(|atom| {
            locals
                .get(atom.0.index())
                .is_none_or(|bounds| bounds.high.is_none())
        })
    };
    for &expr in program.bindings(body.bindings).iter().chain([&body.tail]) {
        match program.expr(expr) {
            barb::Expr::Call(id, args) if id == callee && unbounded(&locals, args) => return true,
            barb::Expr::Match(_, arms) => {
                for arm in program.arms(arms) {
                    let mut inner = locals.clone();
                    inner.extend(
                        (0..program.ctor(arm.ctor).fields.len())
                            .map(|field| facts.field_bounds(program, arm.ctor, field)),
                    );
                    if passes_unbounded_value(program, facts, callee, arm.body, inner) {
                        return true;
                    }
                }
            }
            _ => {}
        }
        locals.push(facts.expression_bounds(expr));
    }
    false
}

/// Whether some path through `body` answers without calling `id` again.
fn leaves(program: &barb::Program, id: barb::FnId, body: barb::Body) -> bool {
    let mut waiting = vec![body];
    while let Some(body) = waiting.pop() {
        match program.expr(body.tail) {
            barb::Expr::Call(callee, _) if callee == id => {}
            barb::Expr::Match(_, arms) => {
                waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
            }
            _ => return true,
        }
    }
    false
}

/// The calls of `id` in `body` that are what it answers.
fn tail_calls(program: &barb::Program, id: barb::FnId, body: barb::Body) -> Vec<barb::ExprId> {
    tails(program, body)
        .into_iter()
        .filter(|&expr| matches!(program.expr(expr), barb::Expr::Call(callee, _) if callee == id))
        .collect()
}

/// What `body` answers: its tail, and the tails of each arm of a match
/// there.
fn tails(program: &barb::Program, body: barb::Body) -> Vec<barb::ExprId> {
    let mut found = Vec::new();
    let mut waiting = vec![body];
    while let Some(body) = waiting.pop() {
        match program.expr(body.tail) {
            barb::Expr::Match(_, arms) => {
                waiting.extend(program.arms(arms).iter().map(|arm| arm.body));
            }
            _ => found.push(body.tail),
        }
    }
    found
}

/// The routine answering for a name nothing defines, checked against what
/// that name means.
///
/// What a routine reads is what it is handed, and a value of a type that
/// carries nothing is not handed over at all. So a status that carries
/// nothing is no status, and saying so here beats three targets reading
/// past the end of their arguments.
fn provided(
    required: &Routine,
    arguments: &[HostArgument],
    returns: &[Class],
) -> Result<(), String> {
    let name = required.name.as_str();
    // Unlike internal range-proven narrowing, a host signature is not a
    // proof that its argument fits. In particular runtime Natural support
    // must never turn an implicit effect argument into modulo-word Convert.
    for (actual, &expected) in arguments.iter().zip(&required.parameters) {
        match (actual, expected) {
            (
                HostArgument::Bytes,
                Parameter::StaticBytes | Parameter::Bytes | Parameter::Address,
            ) => {}
            (HostArgument::Value(actual), Parameter::Scalar(expected)) if actual.fits(expected) => {
            }
            (HostArgument::Value(actual), Parameter::Scalar(expected)) => {
                return Err(format!(
                    "`{name}` requires {expected:?}, but its argument needs {actual:?}; host arguments must be proven to fit"
                ));
            }
            (actual, expected) => {
                return Err(format!(
                    "`{name}` reads {}, and is handed {}",
                    describe_parameters(std::slice::from_ref(&expected)),
                    describe_host_arguments(std::slice::from_ref(actual)),
                ));
            }
        }
    }
    let result_class: Vec<Class> = match required.returns {
        Returns::Filled => [SEQUENCE_LEAVES.as_slice(), &[Class::Word]].concat(),
        _ => required.result_class().into_iter().collect(),
    };
    if returns.len() != result_class.len() {
        return Err(format!(
            "`{name}` answers {}, and what is taken back is {}",
            describe_classes(&result_class),
            describe_classes(returns),
        ));
    }
    Ok(())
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

/// Function and representation demand follow the same paths as emission:
/// recognized definitions become instructions, impossible arms disappear,
/// and a body stops at its first binding that cannot return.
struct Demand<'a> {
    program: &'a barb::Program,
    facts: &'a barb::Facts,
    routines: &'a Routines,
    reached: Vec<bool>,
    waiting: Vec<barb::FnId>,
    /// Parameters whose values survive into the machine calling convention.
    takes: Vec<Vec<bool>>,
    // Every lowered introduction must demand its type first. Undemanded is
    // distinct from erased, so a missed visit cannot silently discard a value.
    carries: Vec<Storage>,
    /// Every flat product's leaf classes, one run per product type.
    leaves: Vec<Class>,
}

impl<'a> Demand<'a> {
    fn discover(
        program: &'a barb::Program,
        facts: &'a barb::Facts,
        routines: &'a Routines,
        entry: barb::FnId,
    ) -> Result<Self, String> {
        let mut demand = Self {
            program,
            facts,
            routines,
            reached: vec![false; program.functions().len()],
            waiting: vec![entry],
            takes: read_before_walking(program, facts, routines),
            carries: vec![Storage::Undemanded; program.types().len()],
            leaves: SEQUENCE_LEAVES.to_vec(),
        };
        while let Some(id) = demand.waiting.pop() {
            if std::mem::replace(&mut demand.reached[id.index()], true) {
                continue;
            }
            let function = program.function(id);
            demand.type_(function.result)?;
            if !is_intrinsic(facts, routines, id)
                && let Some(body) = function.body()
            {
                demand.body(body)?;
            }
        }
        demand.discover_parameters();
        demand.represent_parameters()?;
        Ok(demand)
    }

    fn represent_parameters(&mut self) -> Result<(), String> {
        for id in self.program.function_ids() {
            let at = id.index();
            if !self.reached[at] {
                continue;
            }
            let types: Vec<_> = self
                .program
                .params(id)
                .iter()
                .zip(&self.takes[at])
                .filter_map(|(&ty, &used)| used.then_some(ty))
                .collect();
            for ty in types {
                self.type_(ty)?;
            }
        }
        Ok(())
    }

    fn discover_parameters(&mut self) {
        loop {
            let previous = self.takes.clone();
            let mut changed = false;
            for id in self.program.function_ids() {
                let at = id.index();
                if !self.reached[at] || is_intrinsic(self.facts, self.routines, id) {
                    continue;
                }
                let Some(body) = self.program.function(id).body() else {
                    continue;
                };
                let mut found = vec![false; self.program.params(id).len()];
                self.demanded_parameters(body, &previous, &mut found);
                for (is_read, found) in self.takes[at].iter_mut().zip(found) {
                    if found && !*is_read {
                        *is_read = true;
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// A flat product parameter is one machine parameter per leaf. Each is
    /// named for the field it is held in where a definition named one, so a
    /// target can supply the entry's by name, and otherwise for the
    /// parameter and its place.
    fn named_params(&self, id: barb::FnId) -> Vec<(String, Class)> {
        let mut named = Vec::new();
        for (((name, ty), bounds), _) in self
            .program
            .parameter_names(id)
            .zip(self.program.params(id))
            .zip(self.facts.parameter_bounds(id))
            .zip(&self.takes[id.index()])
            .filter(|(((_, ty), _), used)| **used && self.carries[ty.index()].carried())
        {
            let carried = self.carries[ty.index()]
                .representation(*bounds)
                .expect("a carried parameter has a class");
            let leaves = leaf_names(self, *ty, carried, name);
            named.extend(
                leaves
                    .into_iter()
                    .zip(classes(&self.leaves, &carried).iter().copied()),
            );
        }
        named
    }

    /// What each argument a call to something outside hands over, after
    /// erasure.
    ///
    /// What a byte string becomes is read off the routine's contract rather
    /// than off the type, because the same run of bytes is a managed value
    /// where a program holds one and an address and a length where
    /// something outside reads one.
    /// What one carried argument is, for saying so where a routine reads
    /// something else. A managed value is the only thing a byte string can
    /// be, so it is named as one here.
    fn carried_sentence(&self, carried: &[(&barb::TypeId, &barb::Bounds)]) -> String {
        if carried.is_empty() {
            return "nothing".to_owned();
        }
        carried
            .iter()
            .map(
                |(ty, bounds)| match self.carries[ty.index()].representation(**bounds) {
                    Some(Carried::One(Class::Cell)) => {
                        describe_host_arguments(&[HostArgument::Bytes])
                    }
                    Some(Carried::One(class)) => {
                        describe_host_arguments(&[HostArgument::Value(class)])
                    }
                    Some(Carried::Flat(_)) if self.carries[ty.index()] == Storage::Seq => {
                        describe_host_arguments(&[HostArgument::Bytes])
                    }
                    Some(Carried::Flat(_)) => "a product".to_owned(),
                    None => unreachable!("an argument handed over is carried"),
                },
            )
            .collect::<Vec<_>>()
            .join(" and ")
    }

    /// The parameters of a declaration a routine reads: past the authority
    /// it is asked with, and carrying something.
    fn read_by(
        &self,
        id: barb::FnId,
        required: &Routine,
    ) -> Result<Vec<(&barb::TypeId, &barb::Bounds)>, String> {
        let call = authority(required);
        if self.program.params(id).len() < call {
            return Err(format!(
                "`{}` is asked with authority, and a declaration of it takes none",
                required.name
            ));
        }
        Ok(self
            .program
            .params(id)
            .iter()
            .zip(self.facts.parameter_bounds(id))
            .skip(call)
            .filter(|(ty, _)| self.carries[ty.index()] != Storage::Erased)
            .collect())
    }

    fn host_arguments(
        &self,
        id: barb::FnId,
        required: &Routine,
    ) -> Result<Vec<HostArgument>, String> {
        let name = required.name.as_str();
        let carried = self.read_by(id, required)?;
        // What is handed over is converted to what the routine reads, so
        // what has to agree is how many of them: a value of a type carrying
        // nothing is not handed over at all, and then there is no value
        // where one is read. An argument is counted once here even where a
        // machine reads it as two, which a byte string is.
        if carried.len() != required.parameters.len() {
            return Err(format!(
                "`{name}` reads {}, and is handed {}",
                describe_parameters(&required.parameters),
                self.carried_sentence(&carried),
            ));
        }
        carried
            .into_iter()
            .zip(&required.parameters)
            .map(|((ty, bounds), takes)| match takes {
                Parameter::StaticBytes | Parameter::Bytes | Parameter::Address => {
                    // The primitive reads the bytes where they lie, so each
                    // must be held in one byte.
                    let one_byte = |ty| {
                        byte_element(self.program, self.facts, &self.carries, ty)
                            .width()
                            .is_some_and(|bits| (1..=8).contains(&bits))
                    };
                    if byte_shaped(self.program, *ty) && one_byte(*ty) {
                        Ok(HostArgument::Bytes)
                    } else {
                        Err(format!(
                            "`{name}` reads a byte string, and `{}` is not one",
                            self.program.name(self.program.type_(*ty).name)
                        ))
                    }
                }
                Parameter::Scalar(_) => match self.carries[ty.index()].representation(*bounds) {
                    Some(Carried::One(class)) => Ok(HostArgument::Value(class)),
                    _ => Err(format!(
                        "`{name}` reads {}, and `{}` is a product",
                        describe_parameters(std::slice::from_ref(takes)),
                        self.program.name(self.program.type_(*ty).name)
                    )),
                },
            })
            .collect()
    }

    /// One diagnostic name per handed argument, in the same order.
    fn host_parameter_names(&self, id: barb::FnId, required: &Routine) -> Vec<String> {
        self.program
            .parameter_names(id)
            .zip(self.program.params(id))
            .skip(authority(required))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased)
            .map(|(name, _)| name.to_owned())
            .collect()
    }

    /// Erased and unused parameters take no machine slot; a flat product
    /// takes one per leaf.
    fn signature(&self, id: barb::FnId) -> (Vec<Class>, Vec<Class>) {
        let mut params = Vec::new();
        for ((ty, bounds), _) in self
            .program
            .params(id)
            .iter()
            .zip(self.facts.parameter_bounds(id))
            .zip(&self.takes[id.index()])
            .filter(|((ty, _), used)| **used && self.carries[ty.index()].carried())
        {
            let carried = self.carries[ty.index()]
                .representation(*bounds)
                .expect("a carried parameter has a class");
            params.extend_from_slice(classes(&self.leaves, &carried));
        }
        let result = self.program.function(id).result;
        let returns = self.carries[result.index()]
            .representation(self.facts.result_bounds(id))
            .map_or_else(Vec::new, |carried| classes(&self.leaves, &carried).to_vec());
        (params, returns)
    }

    fn type_(&mut self, ty: barb::TypeId) -> Result<(), String> {
        if self.carries[ty.index()] != Storage::Undemanded {
            return Ok(());
        }
        let storage = represent(self.program, ty)?;
        // Held as a cell until it is known to be held flat, which is also
        // what a cycle back to it through a sum reads meanwhile. A sum's
        // fields are read when it is lowered, not here, so that reading is
        // never kept.
        self.carries[ty.index()] = storage;
        if storage == Storage::Cell
            && let Some(product) = flattened(self.program, ty)
            && let Some(flat) = self.flatten(ty, product)?
        {
            self.carries[ty.index()] = flat;
            return Ok(());
        }
        if storage == Storage::Cell
            && let Some(sum) = summed(self.program, ty)
            && let Some(tagged) = self.tag(ty, sum)?
        {
            self.carries[ty.index()] = tagged;
            return Ok(());
        }
        if matches!(storage, Storage::Cell | Storage::Seq) {
            return self.type_fields(ty);
        }
        Ok(())
    }

    /// How a product is held once its fields are demanded: flat where its
    /// leaves fit, erased where there are none, and `None` to keep it a
    /// cell. A wrapper around a product is held as that product, with the
    /// same run of leaves, so the two are never told apart.
    fn flatten(
        &mut self,
        ty: barb::TypeId,
        product: barb::TypeId,
    ) -> Result<Option<Storage>, String> {
        if product != ty {
            self.type_(product)?;
            let inner = self.carries[product.index()];
            return Ok(matches!(inner, Storage::Flat(_) | Storage::Erased).then_some(inner));
        }
        let barb::TypeShape::Product { constructor } = barb::type_shape(self.program, ty) else {
            unreachable!("a flattened type is a product");
        };
        let fields = self.program.fields(constructor).to_vec();
        for &field in &fields {
            self.type_(field)?;
        }
        let mut leaves = Vec::new();
        for at in 0..fields.len() {
            let carried = field_carried(self.program, self.facts, &self.carries, constructor, at);
            if let Some(carried) = carried {
                leaves.extend_from_slice(classes(&self.leaves, &carried));
            }
        }
        Ok((leaves.len() <= FLAT_LEAVES).then(|| {
            if leaves.is_empty() {
                Storage::Erased
            } else {
                Storage::Flat(append_range(&mut self.leaves, &leaves))
            }
        }))
    }

    /// How a sum is held once its fields are demanded: as its tag and slots
    /// for numbers and up to one buffer per arm, and `None` to keep it a
    /// cell. A wrapper around a sum is held as that sum.
    #[expect(
        clippy::too_many_lines,
        reason = "demanding the fields and laying out their slots are one decision"
    )]
    fn tag(&mut self, ty: barb::TypeId, sum: barb::TypeId) -> Result<Option<Storage>, String> {
        if sum != ty {
            self.type_(sum)?;
            let inner = self.carries[sum.index()];
            return Ok(matches!(inner, Storage::Tagged(_)).then_some(inner));
        }
        let ctors: Vec<_> = (0..self.program.ctors(ty).len())
            .map(|tag| {
                self.program
                    .ctor_at(ty, u32::try_from(tag).expect("a sane tag"))
            })
            .collect();
        for &ctor in &ctors {
            for field in self.program.fields(ctor).to_vec() {
                self.type_(field)?;
            }
        }
        let mut scalars: Vec<Class> = Vec::new();
        let mut naturals = 0;
        let mut buffers = 0;
        for &ctor in &ctors {
            let (mut scalar, mut natural, mut buffer) = (0, 0, 0);
            for at in 0..self.program.fields(ctor).len() {
                let Some(carried) =
                    field_carried(self.program, self.facts, &self.carries, ctor, at)
                else {
                    continue;
                };
                for &class in classes(&self.leaves, &carried) {
                    match class {
                        Class::Natural => natural += 1,
                        Class::Bounded(_) | Class::Word => {
                            match scalars.get_mut(scalar) {
                                Some(slot) => *slot = super::arithmetic::widest(*slot, class),
                                None => scalars.push(class),
                            }
                            scalar += 1;
                        }
                        Class::Buffer => buffer += 1,
                        // Neither class has a safe inactive value.
                        Class::Cell | Class::Address => return Ok(None),
                    }
                }
            }
            naturals = usize::max(naturals, natural);
            buffers = usize::max(buffers, buffer);
        }
        if buffers > 1 || 1 + scalars.len() + naturals + buffers > FLAT_LEAVES {
            return Ok(None);
        }
        let most = u64::try_from(ctors.len() - 1).expect("a sane constructor count");
        let mut leaves = vec![Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(most),
        })];
        leaves.extend(scalars);
        leaves.extend(std::iter::repeat_n(Class::Natural, naturals));
        leaves.extend(std::iter::repeat_n(Class::Buffer, buffers));
        Ok(Some(Storage::Tagged(append_range(
            &mut self.leaves,
            &leaves,
        ))))
    }

    /// Demand every field of every constructor, as a cell's.
    fn type_fields(&mut self, ty: barb::TypeId) -> Result<(), String> {
        let fields: Vec<_> = self
            .program
            .ctors(ty)
            .iter()
            .flat_map(|ctor| self.program.types_of(ctor.fields))
            .copied()
            .collect();
        for field in fields {
            self.type_(field)?;
        }
        Ok(())
    }

    /// Mark parameters read on paths that can actually execute.
    fn demanded_parameters(
        &self,
        body: barb::Body,
        takes: &[Vec<bool>],
        found: &mut [bool],
    ) -> bool {
        for &expr in self
            .program
            .bindings(body.bindings)
            .iter()
            .chain([&body.tail])
        {
            match self.program.expr(expr) {
                barb::Expr::Atom(atom) => mark_parameter(atom, found),
                barb::Expr::Static(_) => {}
                barb::Expr::Con(_, args) => {
                    for &atom in self.program.atoms(args) {
                        mark_parameter(atom, found);
                    }
                }
                barb::Expr::Call(called, args) => {
                    for (&atom, &needed) in
                        self.program.atoms(args).iter().zip(&takes[called.index()])
                    {
                        if needed {
                            mark_parameter(atom, found);
                        }
                    }
                    if uninhabited(self.program, self.program.function(called).result) {
                        return false;
                    }
                }
                barb::Expr::Match(scrutinee, arms) => {
                    mark_parameter(scrutinee, found);
                    let mut returns = false;
                    for arm in reachable(self.program, arms, self.facts.scrutinee_bounds(expr)) {
                        returns |= self.demanded_parameters(arm.body, takes, found);
                    }
                    if !returns {
                        return false;
                    }
                }
            }
        }
        true
    }

    /// Whether this body can return, matching `Lowering::body`.
    fn body(&mut self, body: barb::Body) -> Result<bool, String> {
        for &expr in self
            .program
            .bindings(body.bindings)
            .iter()
            .chain([&body.tail])
        {
            if !self.expr(expr)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn expr(&mut self, expr: barb::ExprId) -> Result<bool, String> {
        match self.program.expr(expr) {
            barb::Expr::Atom(_) => {}
            barb::Expr::Static(value) => self.type_(self.program.constant(value).owner())?,
            barb::Expr::Con(ctor, _) => self.type_(self.program.ctor(ctor).owner)?,
            barb::Expr::Call(id, _) => {
                self.waiting.push(id);
                return Ok(!uninhabited(self.program, self.program.function(id).result));
            }
            barb::Expr::Match(_, arms) => {
                let mut returns = false;
                for arm in reachable(self.program, arms, self.facts.scrutinee_bounds(expr)) {
                    for &ty in self.program.fields(arm.ctor) {
                        self.type_(ty)?;
                    }
                    // Visit every reachable arm, even after one can return.
                    returns |= self.body(arm.body)?;
                }
                return Ok(returns);
            }
        }
        Ok(true)
    }
}

fn mark_parameter(atom: barb::Atom, found: &mut [bool]) {
    if let Some(used) = found.get_mut(atom.0.index()) {
        *used = true;
    }
}

/// Shared by demand discovery, answer analysis, and emission: types in an
/// impossible arm do not need storage any more than its calls need code.
fn reachable(
    program: &barb::Program,
    arms: barb::Range,
    bounds: barb::Bounds,
) -> impl Iterator<Item = barb::Arm> + '_ {
    program.arms(arms).iter().copied().filter(move |arm| {
        match barb::type_shape(program, program.ctor(arm.ctor).owner) {
            // A number's bounds are what it counts to, and a sequence's how
            // many elements it holds: nought is the empty arm's alone.
            barb::TypeShape::Natural { empty, .. } | barb::TypeShape::Sequence { empty, .. }
                if arm.ctor == empty =>
            {
                bounds.low == 0
            }
            barb::TypeShape::Natural { .. } | barb::TypeShape::Sequence { .. } => {
                bounds.high != Some(0)
            }
            // What the tier above found a value's constructor can be, the
            // same for a sum whose constructors carry something as for one
            // whose do not: an arm for one it cannot be is never taken, and
            // what that arm would work out, nothing there knows.
            barb::TypeShape::Enumeration | barb::TypeShape::Sum => {
                let tag = u64::from(program.tag(arm.ctor));
                tag >= bounds.low && bounds.high.is_none_or(|high| tag <= high)
            }
            barb::TypeShape::Uninhabited
            | barb::TypeShape::Unit { .. }
            | barb::TypeShape::Wrapper { .. }
            | barb::TypeShape::Product { .. }
            | barb::TypeShape::Spine { .. } => true,
        }
    })
}

/// The class a type's values take. Numbers and tags are decided so far.
fn represent(program: &barb::Program, id: barb::TypeId) -> Result<Storage, String> {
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
                // A number takes a place. How wide is not a question about the
                // type -- every natural has the same type and they are not all
                // the same size -- so it is asked of each value.
                return Ok(Storage::Scalar);
            }
            // A sequence is a buffer and how many of its elements it holds.
            barb::TypeShape::Sequence { .. } => return Ok(Storage::Seq),
            barb::TypeShape::Spine { .. }
            | barb::TypeShape::Product { .. }
            | barb::TypeShape::Sum => {
                return Ok(Storage::Cell);
            }
        }
    }
    Err(format!("`{name}` has a cyclic transparent representation"))
}

/// The product a type is held flat as, if it is one: read through wrappers,
/// and refused where the product reaches itself through products alone,
/// which no value does in a total program and no finite run could hold.
fn flattened(program: &barb::Program, id: barb::TypeId) -> Option<barb::TypeId> {
    let product = peeled(program, id)?;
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

/// The sum a type is held as a tagged union of, if it may be one: read
/// through wrappers, and refused where the sum reaches itself through the
/// types of its fields, which no run of slots bounds.
fn summed(program: &barb::Program, id: barb::TypeId) -> Option<barb::TypeId> {
    let sum = peeled(program, id)?;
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

/// What field `at` of `ctor` is held as, where it carries anything.
///
/// A number is as wide as every value built into that field, which is all a
/// reader of it can know. A tag nothing bounds is a word.
fn field_carried(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    ctor: barb::CtorId,
    at: usize,
) -> Option<Carried> {
    let ty = program.fields(ctor)[at];
    let bounds = facts.field_bounds(program, ctor, at);
    match carries[ty.index()] {
        Storage::Cell => Some(Carried::One(Class::Cell)),
        Storage::Scalar if bounds.width().is_none() && tagged(program, ty) => {
            Some(Carried::One(Class::Word))
        }
        Storage::Scalar => Some(Carried::One(width(bounds))),
        Storage::Flat(run) | Storage::Tagged(run) => Some(Carried::Flat(run)),
        Storage::Seq => Some(Carried::Flat(sequence_run())),
        Storage::Erased => None,
        Storage::Undemanded => panic!("a bound field type must have been demanded"),
    }
}

/// Which parameters are read before any body is walked: every one of a
/// declaration something outside answers or an equation recognized as an
/// operation, but for the authority a routine is asked with, which is handed
/// over and not read.
fn read_before_walking(
    program: &barb::Program,
    facts: &barb::Facts,
    routines: &Routines,
) -> Vec<Vec<bool>> {
    program
        .function_ids()
        .zip(program.functions())
        .map(|(id, function)| {
            let mut takes = vec![
                function.body().is_none() || is_intrinsic(facts, routines, id);
                program.params(id).len()
            ];
            if let Some(first) = takes.first_mut()
                && requires_authority(program, routines, function)
            {
                *first = false;
            }
            takes
        })
        .collect()
}

/// How many of a declaration's first parameters a routine takes as the
/// authority it is asked with, rather than reads: one or none.
const fn authority(routine: &Routine) -> usize {
    if routine.authority { 1 } else { 0 }
}

/// Whether a declaration with no body is answered by a routine asked with
/// authority.
fn requires_authority(
    program: &barb::Program,
    routines: &Routines,
    function: &barb::Function,
) -> bool {
    function
        .provider()
        .and_then(|provider| routines.get(program.name(provider)))
        .is_some_and(|routine| routine.authority)
}

/// What Barb is told of the target `routines` describe, for `program`:
/// what each routine it answers for answers, what it hands the entry, how
/// wide its word is, and how long a list can be there.
#[must_use]
pub fn barb_target(program: &barb::Program, routines: &Routines) -> barb::Target {
    barb::Target {
        word: routines.word(),
        longest: routines.length().high.unwrap_or(u64::MAX),
        routines: routines
            .all()
            .filter_map(|routine| {
                Some(barb::RoutineBounds {
                    name: routine.name.clone(),
                    result: external_result_bounds(routine, routines)?,
                })
            })
            .collect(),
        entry: entry_parameter_bounds(program, routines, program.entry()),
    }
}

/// What a call of `routine` answers, as its contract says: a number of the
/// class it answers, or the bytes a primitive filled and what it answered
/// beside them. Every byte is one; the word beside them is a count or an
/// error that far short of the top of a word, `-errno`, so it is bounded by
/// the word, never by how long a list can be, which would cut the error's
/// high bits off and leave it a count.
fn external_result_bounds(
    routine: &Routine,
    routines: &Routines,
) -> Option<barb::ExternalValueBounds> {
    match routine.returns {
        Returns::Filled => Some(barb::ExternalValueBounds::Fields(vec![
            barb::ExternalValueBounds::Elements(Box::new(barb::ExternalValueBounds::Natural(BYTE))),
            barb::ExternalValueBounds::Natural(routines.word_bounds()),
        ])),
        _ => routine.bounds().map(barb::ExternalValueBounds::Natural),
    }
}

/// What a byte can be.
const BYTE: barb::Bounds = barb::Bounds {
    low: 0,
    high: Some(255),
};

/// What the entry is handed, by parameter. A startup value is named, as a
/// parameter of the entry or a field of a type the entry is handed, through
/// wrappers and products, and holds what the target's startup table says;
/// the arguments are strings of bytes the target handed over, so their
/// bytes are bytes.
fn entry_parameter_bounds(
    program: &barb::Program,
    routines: &Routines,
    entry: barb::FnId,
) -> Vec<barb::ExternalValueBounds> {
    let mut seen = vec![false; program.types().len()];
    program
        .parameter_names(entry)
        .zip(program.params(entry))
        .map(|(name, &ty)| startup_value_bounds(program, routines, Some(name), ty, &mut seen))
        .collect()
}

/// What a value of `ty` the target hands the entry holds, named `name`.
fn startup_value_bounds(
    program: &barb::Program,
    routines: &Routines,
    name: Option<&str>,
    ty: barb::TypeId,
    seen: &mut Vec<bool>,
) -> barb::ExternalValueBounds {
    if let Some(name) = name {
        if let Some(bounds) = startup(program, routines, name, ty) {
            return barb::ExternalValueBounds::Natural(bounds);
        }
        if name == "args"
            && let barb::TypeShape::Sequence { element, .. } = barb::type_shape(program, ty)
            && byte_places(program, element).is_some()
        {
            let bytes = barb::ExternalValueBounds::Elements(Box::new(
                barb::ExternalValueBounds::Natural(BYTE),
            ));
            return barb::ExternalValueBounds::Elements(Box::new(bytes));
        }
    }
    let (barb::TypeShape::Wrapper { constructor, .. } | barb::TypeShape::Product { constructor }) =
        barb::type_shape(program, ty)
    else {
        return barb::ExternalValueBounds::Anything;
    };
    // A record reaching itself through records alone holds nothing more
    // the second time round.
    if std::mem::replace(&mut seen[ty.index()], true) {
        return barb::ExternalValueBounds::Anything;
    }
    let fields = program
        .fields(constructor)
        .to_vec()
        .into_iter()
        .enumerate()
        .map(|(at, field)| {
            let name = program.field_name(constructor, at);
            startup_value_bounds(program, routines, name, field, seen)
        })
        .collect();
    seen[ty.index()] = false;
    barb::ExternalValueBounds::Fields(fields)
}

/// What the startup value named `name` holds, where the target produces one
/// and `ty` is a number.
fn startup(
    program: &barb::Program,
    routines: &Routines,
    name: &str,
    ty: barb::TypeId,
) -> Option<barb::Bounds> {
    let natural = matches!(
        barb::type_shape(program, ty),
        barb::TypeShape::Natural { .. }
    );
    routines
        .startup(name)
        .filter(|_| natural)
        .map(crate::platform::Startup::bounds)
}

/// Each leaf's name, for a value of `ty` held as `carried`: the name of the
/// field it is held in, reading through wrappers and flat products, where a
/// definition named one, and `fallback` with its place where none did.
/// What a run of wrappers around `ty` holds, and the name the innermost
/// named field gives it, or `fallback` where none is named.
fn unwrapped(
    program: &barb::Program,
    mut ty: barb::TypeId,
    fallback: &str,
) -> (barb::TypeId, String) {
    let mut storage_name = fallback.to_owned();
    for _ in 0..=program.types().len() {
        let barb::TypeShape::Wrapper { constructor, field } = barb::type_shape(program, ty) else {
            break;
        };
        if let Some(name) = program.field_name(constructor, 0) {
            name.clone_into(&mut storage_name);
        }
        ty = field;
    }
    (ty, storage_name)
}

fn leaf_names(
    demand: &Demand<'_>,
    ty: barb::TypeId,
    carried: Carried,
    fallback: &str,
) -> Vec<String> {
    let program = demand.program;
    let count = classes(&demand.leaves, &carried).len();
    let placed = |base: &str| (0..count).map(|at| format!("{base}.{at}")).collect();
    let (ty, storage_name) = unwrapped(program, ty, fallback);
    let (Carried::Flat(_), barb::TypeShape::Product { constructor }) =
        (carried, barb::type_shape(program, ty))
    else {
        return if count == 1 {
            vec![storage_name]
        } else {
            placed(&storage_name)
        };
    };
    let mut found = Vec::with_capacity(count);
    for at in 0..program.fields(constructor).len() {
        let Some(inner) = field_carried(program, demand.facts, &demand.carries, constructor, at)
        else {
            continue;
        };
        let field = program
            .field_name(constructor, at)
            .map_or_else(|| format!("{storage_name}.{at}"), str::to_owned);
        found.extend(leaf_names(
            demand,
            program.fields(constructor)[at],
            inner,
            &field,
        ));
    }
    if found.len() == count {
        found
    } else {
        placed(fallback)
    }
}

/// Whether a type's values are a run of bytes: a sequence whose element is
/// a number no wider than one. Wrappers are read through, since one adds
/// nothing to what a value is.
/// The class a byte string of type `id` holds each byte at, as the program
/// reads it back: whatever every byte stored in it fits.
fn byte_element(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    id: barb::TypeId,
) -> Class {
    peeled(program, id)
        .and_then(|id| match barb::type_shape(program, id) {
            barb::TypeShape::Sequence {
                push, recursive, ..
            } => field_carried(program, facts, carries, push, usize::from(recursive == 0)),
            _ => None,
        })
        .and_then(|carried| match carried {
            Carried::One(class) => Some(class),
            Carried::Flat(_) => None,
        })
        .unwrap_or(Class::fixed(8))
}

/// The class each byte of the strings the entry is handed as `args` is held
/// at. They are the element of the sequence a field of that name holds,
/// read through wrappers and records as the entry's parameters are named: a
/// program may hold other sequences of numbers, so the strings are found by
/// where they are handed, not by their shape. A byte, where it holds none.
fn argument_bytes(
    program: &barb::Program,
    facts: &barb::Facts,
    entry: barb::FnId,
    carries: &[Storage],
) -> Class {
    fn within(program: &barb::Program, ty: barb::TypeId, name: &str) -> Option<barb::TypeId> {
        let (ty, name) = unwrapped(program, ty, name);
        match barb::type_shape(program, ty) {
            barb::TypeShape::Sequence { element, .. } if name == "args" => Some(element),
            barb::TypeShape::Product { constructor } => (0..program.fields(constructor).len())
                .find_map(|at| {
                    let field = program.field_name(constructor, at)?;
                    within(program, program.fields(constructor)[at], field)
                }),
            _ => None,
        }
    }
    program
        .params(entry)
        .iter()
        .find_map(|&ty| within(program, ty, ""))
        .filter(|&strings| {
            peeled(program, strings).is_some_and(|lowered| carries[lowered.index()] == Storage::Seq)
        })
        .map_or(Class::fixed(8), |strings| {
            byte_element(program, facts, carries, strings)
        })
}

fn byte_shaped(program: &barb::Program, id: barb::TypeId) -> bool {
    let Some(id) = peeled(program, id) else {
        return false;
    };
    let barb::TypeShape::Sequence { element, .. } = barb::type_shape(program, id) else {
        return false;
    };
    peeled(program, element).is_some_and(|element| {
        matches!(
            barb::type_shape(program, element),
            barb::TypeShape::Natural { .. }
        )
    })
}

/// Where a byte string's bytes are held, where its element is a type of its
/// own around a number: that type's field, and the sequence's element field.
/// A value of a byte type is a byte wherever it was built, so saying so of
/// every one is saying nothing false.
fn byte_places(program: &barb::Program, id: barb::TypeId) -> Option<[(barb::CtorId, usize); 2]> {
    let barb::TypeShape::Sequence {
        element,
        push,
        recursive,
        ..
    } = barb::type_shape(program, peeled(program, id)?)
    else {
        return None;
    };
    let barb::TypeShape::Wrapper { constructor, field } = barb::type_shape(program, element) else {
        return None;
    };
    matches!(
        barb::type_shape(program, peeled(program, field)?),
        barb::TypeShape::Natural { .. }
    )
    .then_some([(constructor, 0), (push, usize::from(recursive == 0))])
}

/// Read through one-field products. Bounded by the declared types, so a
/// cycle ends the walk rather than running forever.
fn peeled(program: &barb::Program, mut id: barb::TypeId) -> Option<barb::TypeId> {
    for _ in 0..=program.types().len() {
        match barb::type_shape(program, id) {
            barb::TypeShape::Wrapper { field, .. } => id = field,
            _ => return Some(id),
        }
    }
    None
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
        (Some(_), Some(_)) => unreachable!("the arms of one match answer one type"),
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
    looping: std::cell::RefCell<Option<(barb::FnId, Vec<barb::ExprId>)>>,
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
    arguments: Option<(usize, Option<FunctionId>)>,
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
        // What it leaves with: a word from the entry, whatever the program
        // worked in, and otherwise the width it was declared at.
        let destination = if entry {
            ReturnTo::Entry
        } else {
            let result = self.barb.function(id).result;
            ReturnTo::Function(
                self.carries[result.index()]
                    .representation(self.facts.result_bounds(id))
                    .map_or_else(Vec::new, |carried| self.classes(&carried).to_vec()),
            )
        };
        let (tails, nested) = if entry {
            (Vec::new(), Vec::new())
        } else {
            (self.tail_calls(id, body), self.nested_loops(id, body))
        };
        if tails.is_empty() && nested.is_empty() {
            machine.try_define(into, |b, params| {
                let params = if entry {
                    self.build_entry_arguments(b, params)
                } else {
                    params.to_vec()
                };
                let result = self.lower_function_result(b, (id, body), &params);
                returned(b, result, &destination)
            })?;
        } else {
            self.looped(machine, (id, into), (body, tails, nested), &destination)?;
        }
        // A body is built before this can be read: emission answers values,
        // and what it could not lay out is said once, here, where lowering
        // can still refuse the program.
        self.error.borrow_mut().take().map_or(Ok(()), Err)
    }

    /// The entry's parameters, with the arguments' count and array made the
    /// list of strings the program holds.
    fn build_entry_arguments(&self, b: &mut super::Builder, params: &[ValueId]) -> Vec<ValueId> {
        let Some((at, constructor)) = self.arguments else {
            return params.to_vec();
        };
        // How many there are is the count: a program that asks only that
        // reads no list, and the call making one goes.
        let (list, arguments) = if let Some(constructor) = constructor {
            let list = b.call(constructor, &[params[at], params[at + 1]]);
            ([list[0], list[1]], 2)
        } else {
            let strings = b.shape(&SEQUENCE_LEAVES);
            ([b.buffer_empty(strings), b.constant(Class::Word, 0)], 1)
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
        (count, array): (ValueId, ValueId),
        (word, bytes): (u64, Class),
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

    /// Materialize leading constant tables at loop entry. Their managed views
    /// can be borrowed on every iteration and still escape through a result.
    fn source_loop(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        mut body: barb::Body,
        args: &[ValueId],
        returns: &[Class],
        finish: impl FnOnce(&mut super::Builder, ReturnValue<LoweredValue>),
    ) -> Vec<ValueId> {
        let mut prefix = Vec::new();
        for &binding in self.barb.bindings(body.bindings) {
            let barb::Expr::Static(literal) = self.barb.expr(binding) else {
                break;
            };
            let value = self.barb.constant(literal);
            let ty = value.owner();
            if self.carries[ty.index()] != Storage::Seq {
                break;
            }
            let barb::TypeShape::Sequence { element, .. } = barb::type_shape(self.barb, ty) else {
                break;
            };
            if !self.is_byte_sequence(element) {
                break;
            }
            let bounds = self.facts.expression_bounds(binding);
            let lowered = self.lower_static_value(b, self.carried(ty, bounds), value);
            prefix.push(counted(b, lowered, bounds));
        }
        let run = body.bindings.range();
        body.bindings = barb::Range::of(run.start + prefix.len(), run.len() - prefix.len());
        b.loop_(args, returns, |b, state| {
            let mut locals = self.parameters(b, id, state);
            locals.extend(prefix.into_iter().map(Some));
            let mut statics = vec![None; locals.len()];
            let result = self.body(b, body, &mut locals, &mut statics);
            finish(b, result);
        })
    }

    /// A function calling itself in tail position, which goes round again
    /// instead: the body is a loop over the parameters, and it leaves by
    /// returning. However deep the recursion, the stack is one frame deep.
    /// So too where a loop it holds calls it: that call goes round again,
    /// from inside the held loop.
    fn looped(
        &self,
        machine: &mut Program,
        (id, into): (barb::FnId, FunctionId),
        (body, tails, nested): (barb::Body, Vec<barb::ExprId>, Vec<barb::FnId>),
        destination: &ReturnTo,
    ) -> Result<(), String> {
        *self.looping.borrow_mut() = Some((id, tails));
        let defined = machine.try_define(into, |b, params| {
            self.round.borrow_mut().push(Round {
                id,
                nested,
                params: b.parameter_classes(into).to_vec(),
                destination: destination.clone(),
            });
            let mut lowered = Ok(());
            self.source_loop(b, id, body, params, &[], |b, result| {
                lowered = returned(b, result, destination);
            });
            lowered
        });
        self.looping.borrow_mut().take();
        self.round.borrow_mut().clear();
        defined
    }

    /// The loops `body` holds where it answers, each written there, that go
    /// on to another round of `id` by calling it, and only in tail position:
    /// what [`can_nest_loop`] says, for a loop being lowered.
    fn nested_loops(&self, id: barb::FnId, body: barb::Body) -> Vec<barb::FnId> {
        tails(self.barb, body)
            .into_iter()
            .filter_map(|expr| match self.barb.expr(expr) {
                barb::Expr::Call(callee, _)
                    if callee != id
                        && matches!(self.callees[callee.index()], Callee::Inline { .. }) =>
                {
                    let nested_body = self.barb.function(callee).body()?;
                    let onward = tail_calls(self.barb, id, nested_body);
                    let all = calls_of(self.barb, nested_body, id);
                    (!onward.is_empty() && all.len() == onward.len()).then_some(callee)
                }
                _ => None,
            })
            .collect()
    }

    /// The function being lowered as a loop, where `id` is a loop it holds
    /// that goes on to its next round: what that round takes, and how the
    /// function answers.
    fn enclosing_loop(&self, id: barb::FnId) -> Option<(barb::FnId, Vec<Class>, ReturnTo)> {
        let round = self.round.borrow();
        let round = round.last().filter(|round| round.nested.contains(&id))?;
        Some((round.id, round.params.clone(), round.destination.clone()))
    }

    /// A loop held where the function lowered as a loop answers, which goes
    /// on to the function's next round by calling it: written as a loop
    /// there, left with the next round's arguments, after which the function
    /// goes round. What else it answers, the function answers, from inside
    /// it. Calling the function from inside would leave a frame on the
    /// stack for every round of the function.
    fn lower_nested_loop(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        args: &[ValueId],
        (outer, params, destination): (barb::FnId, Vec<Class>, ReturnTo),
    ) {
        let body = self.barb.function(id).body().expect("a loop has a body");
        let tails = self.tail_calls(id, body);
        let onward = tail_calls(self.barb, outer, body);
        let Callee::Inline { params: own, .. } = &self.callees[id.index()] else {
            unreachable!("a held loop is written where it is called");
        };
        // It may hold loops of its own, which go on to its next round.
        self.round.borrow_mut().push(Round {
            id,
            nested: self.nested_loops(id, body),
            params: own.clone(),
            destination: destination.clone(),
        });
        let looping = self.looping.replace(Some((id, tails)));
        let leaving = self.onward.replace(onward);
        let next = self.source_loop(b, id, body, args, &params, |b, result| {
            if let Err(why) = returned(b, result, &destination) {
                self.record_error(why);
            }
        });
        *self.looping.borrow_mut() = looping;
        *self.onward.borrow_mut() = leaving;
        self.round.borrow_mut().pop();
        b.continue_(&next);
    }

    /// Whether `expr` is a call of the function being lowered as a loop, to
    /// itself in tail position, which goes round again.
    /// A loop called from one place, as a loop there: going round where it
    /// calls itself, and leaving it with what it answers.
    fn inlined(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        args: &[ValueId],
        returns: &[Class],
    ) -> Vec<ValueId> {
        let body = self.barb.function(id).body().expect("a loop has a body");
        let tails = self.tail_calls(id, body);
        // The place calling it may be going round a loop of its own, which
        // it goes back to once this one is left.
        let outer = self.looping.replace(Some((id, tails)));
        let left = self.source_loop(b, id, body, args, returns, |b, result| match result {
            ReturnValue::Value(lowered) => {
                let values: Vec<_> = lowered
                    .values()
                    .iter()
                    .zip(returns)
                    .map(|(&value, &class)| met(b, value, class))
                    .collect();
                b.break_(&values);
            }
            ReturnValue::Nothing => b.break_(&[]),
            ReturnValue::Never => {}
        });
        *self.looping.borrow_mut() = outer;
        left
    }

    fn is_loop_back_edge(&self, expr: barb::ExprId) -> bool {
        self.looping
            .borrow()
            .as_ref()
            .is_some_and(|(_, tails)| tails.contains(&expr))
    }

    /// The calls of `id` to itself in tail position: a body's tail, and
    /// the tails of each arm of a match there.
    fn tail_calls(&self, id: barb::FnId, body: barb::Body) -> Vec<barb::ExprId> {
        tail_calls(self.barb, id, body)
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
            let (static_value, defer) = self.settled(b, binding, statics);
            if defer {
                deferred.insert(locals.len(), binding);
                locals.push(None);
                statics.push(static_value);
                continue;
            }
            if !deferred.is_empty() {
                let inputs = modular.at(at).map_or(Vec::new(), |inputs| inputs.to_vec());
                self.build_read(b, (binding, &inputs), &mut deferred, locals, statics);
            }
            match self.body_expr(b, binding, modular.at(at), locals, statics) {
                ReturnValue::Value(value) => {
                    let bounds = self.facts.expression_bounds(binding);
                    locals.push(Some(counted(b, value, bounds)));
                }
                ReturnValue::Nothing => locals.push(None),
                // A body leaves where its bindings do: nothing after this
                // one is reached, so nothing after it is lowered.
                ReturnValue::Never => return ReturnValue::Never,
            }
            statics.push(static_value);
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

    /// What is known of `binding` before the program runs, and whether it
    /// is built only where something first reads it: a value known outright
    /// held as more than one number is, and so is one formed of known parts,
    /// laid out whole there, what it is formed of never built.
    fn settled(
        &self,
        b: &mut super::Builder,
        binding: barb::ExprId,
        statics: &[Option<Fact>],
    ) -> (Option<Fact>, bool) {
        let formed = self.formed(b, binding, statics);
        let defer =
            self.aggregate_static(binding) || formed.is_some() && self.formed_aggregate(binding);
        let fact = self
            .propagate_static(binding, statics)
            .or_else(|| formed.map(Fact::Formed));
        (fact, defer)
    }

    /// Whether `expr` is a value known outright held as a cell or a buffer:
    /// one worth building only where it is read. A number costs nothing to
    /// hold where it is bound.
    fn aggregate_static(&self, expr: barb::ExprId) -> bool {
        matches!(self.barb.expr(expr), barb::Expr::Static(_)) && self.aggregate(expr)
    }

    /// Whether `ty` holds bytes: a sequence, under any wrappers, held as a
    /// buffer, whose element is carried in at most eight bits. What it is
    /// called, and whether its bytes spell text, does not matter: a row
    /// stores its length apart from its bytes.
    pub(super) fn is_byte_sequence(&self, ty: barb::TypeId) -> bool {
        if self.carries[ty.index()] != Storage::Seq {
            return false;
        }
        let Some(list) = peeled(self.barb, ty) else {
            return false;
        };
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, list)
        else {
            return false;
        };
        matches!(
            self.field_carried(push, 1 - recursive),
            Some(Carried::One(byte)) if byte.width().is_some_and(|bits| (1..=8).contains(&bits))
        )
    }

    /// What a body answers, where it answers a value formed of known parts,
    /// laid out whole.
    fn formed_tail(
        &self,
        b: &mut super::Builder,
        tail: barb::ExprId,
        statics: &[Option<Fact>],
    ) -> Option<LoweredValue> {
        if !self.formed_aggregate(tail) {
            return None;
        }
        let formed = self.formed(b, tail, statics)?;
        self.lower_formed_value(b, tail, &formed)
    }

    /// Whether `expr` builds a value held as a cell or a buffer, or as more
    /// than one value: one worth laying out whole where it is formed of
    /// known parts.
    fn formed_aggregate(&self, expr: barb::ExprId) -> bool {
        matches!(
            self.barb.expr(expr),
            barb::Expr::Con(..) | barb::Expr::Call(..)
        ) && self.aggregate(expr)
    }

    /// Whether `expr` is held as a cell or a buffer, or as more than one
    /// value, rather than as one number.
    fn aggregate(&self, expr: barb::ExprId) -> bool {
        let Some(id) = self.owner(expr) else {
            return false;
        };
        self.carries[id.index()].carried()
            && !matches!(
                self.carried(id, self.facts.expression_bounds(expr)),
                Carried::One(Class::Bounded(_) | Class::Natural | Class::Word)
            )
    }

    /// The type of a value known outright, or of one a constructor or a
    /// constant's call writes.
    fn owner(&self, expr: barb::ExprId) -> Option<barb::TypeId> {
        match self.barb.expr(expr) {
            barb::Expr::Static(value) => Some(self.barb.constant(value).owner()),
            barb::Expr::Con(ctor, _) => Some(self.barb.ctor(ctor).owner),
            barb::Expr::Call(function, _) => Some(self.barb.function(function).result),
            _ => None,
        }
    }

    /// What `expr` is formed of, where it is formed of known parts alone: a
    /// value the tier above worked out, a constant's, or a constructor of
    /// such values, wherever it is written.
    fn formed(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        statics: &[Option<Fact>],
    ) -> Option<Rc<Formed>> {
        match self.barb.expr(expr) {
            barb::Expr::Static(value) => Some(Rc::new(Formed::Constant(value))),
            barb::Expr::Atom(atom) => Self::formed_of(atom, statics),
            barb::Expr::Call(function, args) if self.barb.atoms(args).is_empty() => {
                self.formed_call(b, function)
            }
            barb::Expr::Con(ctor, args) => {
                self.formed_con(b, expr, ctor, self.barb.atoms(args), statics)
            }
            _ => None,
        }
    }

    /// What a constant answers, where it answers a value formed of known
    /// parts: worked out once for each, however many call it.
    fn formed_call(&self, b: &mut super::Builder, function: barb::FnId) -> Option<Rc<Formed>> {
        if let Some(formed) = self.formed_calls.borrow().get(&function) {
            return formed.clone();
        }
        let body = self
            .barb
            .function(function)
            .body()
            .filter(|_| self.barb.params(function).is_empty());
        let formed = body.and_then(|body| {
            let mut statics: Vec<Option<Fact>> = Vec::new();
            for &binding in self.barb.bindings(body.bindings) {
                let formed = self.formed(b, binding, &statics);
                statics.push(formed.map(Fact::Formed));
            }
            self.formed(b, body.tail, &statics)
        });
        self.formed_calls
            .borrow_mut()
            .insert(function, formed.clone());
        formed
    }

    /// What the function `id`'s `body` answers, handed `params`. A
    /// constant formed of known parts answers it laid out, as what calls it
    /// would read it.
    fn lower_function_result(
        &self,
        b: &mut super::Builder,
        (id, body): (barb::FnId, barb::Body),
        params: &[ValueId],
    ) -> ReturnValue<LoweredValue> {
        if let Some(lowered) = self.formed_constant(b, id, body) {
            return ReturnValue::Value(lowered);
        }
        let mut locals = self.parameters(b, id, params);
        let mut statics = vec![None; locals.len()];
        self.body(b, body, &mut locals, &mut statics)
    }

    /// What the constant `id` answers held as its type is, where it is
    /// formed of known parts and held as more than one number.
    fn formed_constant(
        &self,
        b: &mut super::Builder,
        id: barb::FnId,
        body: barb::Body,
    ) -> Option<LoweredValue> {
        let constant = id != self.barb.entry() && self.barb.params(id).is_empty();
        if !constant || !self.formed_aggregate(body.tail) {
            return None;
        }
        let formed = self.formed_call(b, id)?;
        self.lower_formed_value(b, body.tail, &formed)
    }

    fn formed_of(atom: barb::Atom, statics: &[Option<Fact>]) -> Option<Rc<Formed>> {
        match statics[atom.0.index()].as_ref()? {
            Fact::Formed(formed) => Some(formed.clone()),
            Fact::Bytes(Known { value, skip: None }) => Some(Rc::new(Formed::Constant(*value))),
            Fact::Bytes(_) => None,
        }
    }

    /// A constructor of values formed of known parts, as such a value.
    fn formed_con(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        ctor: barb::CtorId,
        atoms: &[barb::Atom],
        statics: &[Option<Fact>],
    ) -> Option<Rc<Formed>> {
        let owner = self.barb.ctor(ctor).owner;
        if !self.carries[owner.index()].carried() {
            return None;
        }
        if barb::single_field(self.barb, owner).is_some() {
            return Self::formed_of(atoms[0], statics);
        }
        let leaves = |leaves: Vec<super::KnownLeaf>| Some(Rc::new(Formed::Leaves(leaves.into())));
        if self.carries[owner.index()] == Storage::Seq {
            return self.formed_sequence(b, ctor, atoms, statics);
        }
        let mut fields = Vec::new();
        for (&atom, carried) in atoms.iter().zip(self.fields_carried(ctor)) {
            if let Some(carried) = carried {
                let formed = Self::formed_of(atom, statics)?;
                fields.extend(self.formed_leaves(b, &formed, carried)?);
            }
        }
        if let Storage::Tagged(run) = self.carries[owner.index()] {
            return leaves(self.known_tagged(b, ctor, run, fields));
        }
        match self.carried(owner, self.facts.expression_bounds(expr)) {
            Carried::Flat(_) => leaves(fields),
            Carried::One(Class::Cell) => {
                let shape = self.cell_shape(b, ctor);
                let id = b.known_object(super::Known {
                    tag: Some(self.barb.tag(ctor)),
                    shape,
                    count: 1,
                    leaves: super::KnownLeaves::new(fields),
                });
                leaves(vec![super::KnownLeaf::Object(id)])
            }
            Carried::One(_) if tagged(self.barb, owner) => leaves(vec![super::KnownLeaf::Number(
                u64::from(self.barb.tag(ctor)),
            )]),
            Carried::One(_) => None,
        }
    }

    /// A sequence's constructor of values formed of known parts: an empty
    /// one laid out, or one element before a formed rest.
    fn formed_sequence(
        &self,
        b: &mut super::Builder,
        ctor: barb::CtorId,
        atoms: &[barb::Atom],
        statics: &[Option<Fact>],
    ) -> Option<Rc<Formed>> {
        let owner = self.barb.ctor(ctor).owner;
        let barb::TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence's constructor belongs to a sequence");
        };
        let element = usize::from(recursive == 0);
        if ctor == empty {
            let shape = self.element_shape(b, push, element);
            let none = b.known_object(super::Known {
                tag: None,
                shape,
                count: 0,
                leaves: super::KnownLeaves::new(Vec::new()),
            });
            return Some(Rc::new(Formed::Leaves(Rc::from(vec![
                super::KnownLeaf::Object(none),
                super::KnownLeaf::Number(0),
                super::KnownLeaf::Number(0),
            ]))));
        }
        let rest = Self::formed_of(atoms[recursive], statics)?;
        let len = self.formed_len(&rest)? + 1;
        let element = match self.field_carried(ctor, element) {
            Some(carried) => {
                let formed = Self::formed_of(atoms[element], statics)?;
                self.formed_leaves(b, &formed, carried)?
            }
            None => Vec::new(),
        };
        Some(Rc::new(Formed::Pushed { element, rest, len }))
    }

    /// How long a formed sequence is.
    fn formed_len(&self, formed: &Formed) -> Option<u64> {
        match formed {
            Formed::Constant(value) => {
                let value = barb::single_field_constant(self.barb, self.barb.constant(*value));
                let barb::ConstantView::Spine(spine) = value.view() else {
                    return None;
                };
                u64::try_from(spine.elements().len()).ok()
            }
            Formed::Leaves(leaves) => match leaves.get(2) {
                Some(super::KnownLeaf::Number(len)) => Some(*len),
                _ => None,
            },
            Formed::Pushed { len, .. } => Some(*len),
        }
    }

    /// The leaves a formed value is carried in, as `carried` says, each
    /// object it holds laid out.
    fn formed_leaves(
        &self,
        b: &mut super::Builder,
        formed: &Formed,
        carried: Carried,
    ) -> Option<Vec<super::KnownLeaf>> {
        match formed {
            Formed::Constant(value) => {
                let value = self.barb.constant(*value);
                match carried {
                    Carried::One(class) => Some(vec![self.known_value(b, class, value)?]),
                    Carried::Flat(_) => {
                        let mut out = Vec::new();
                        self.known_leaves(b, value, &mut out)?;
                        Some(out)
                    }
                }
            }
            Formed::Leaves(leaves) => Some(leaves.to_vec()),
            Formed::Pushed { .. } => self.formed_pushed(b, formed, carried),
        }
    }

    /// A formed sequence of elements pushed onto a known rest, laid out as
    /// one buffer: the elements, then the rest's.
    fn formed_pushed(
        &self,
        b: &mut super::Builder,
        formed: &Formed,
        carried: Carried,
    ) -> Option<Vec<super::KnownLeaf>> {
        let mut elements: Vec<&[super::KnownLeaf]> = Vec::new();
        let mut at = formed;
        while let Formed::Pushed { element, rest, .. } = at {
            elements.push(element);
            at = rest;
        }
        let base = self.formed_leaves(b, at, carried)?;
        let Some(&super::KnownLeaf::Object(base)) = base.first() else {
            return None;
        };
        let base = b.known_of(base).clone();
        let mut leaves: Vec<super::KnownLeaf> = elements.concat();
        leaves.extend(base.leaves.iter());
        let count = u32::try_from(elements.len()).ok()? + base.count;
        let id = b.known_object(super::Known {
            tag: None,
            shape: base.shape,
            count,
            leaves: super::KnownLeaves::new(leaves),
        });
        Some(vec![
            super::KnownLeaf::Object(id),
            super::KnownLeaf::Number(0),
            super::KnownLeaf::Number(u64::from(count)),
        ])
    }

    /// A formed value, held as its type is: each object it holds laid out
    /// in the image, and each number written as it is.
    fn lower_formed_value(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        formed: &Formed,
    ) -> Option<LoweredValue> {
        let owner = self.owner(expr).expect("a formed value has a type");
        let carried = self.carried(owner, self.facts.expression_bounds(expr));
        let leaves = self.formed_leaves(b, formed, carried)?;
        let classes = self.classes(&carried).to_vec();
        let values: Vec<ValueId> = leaves
            .iter()
            .zip(&classes)
            .map(|(leaf, &class)| match leaf {
                super::KnownLeaf::Number(n) => b.constant(class, *n),
                super::KnownLeaf::Natural(magnitude) => {
                    b.natural(&num_bigint::BigUint::from_bytes_le(magnitude))
                }
                super::KnownLeaf::Object(id) => known_object(b, *id, class),
            })
            .collect();
        Some(match carried {
            Carried::One(_) => LoweredValue::One(values[0]),
            Carried::Flat(leaves) => LoweredValue::Flat {
                leaves,
                values: values.into(),
            },
        })
    }

    /// Build each value known outright, of those `deferred`, that `expr`
    /// reads, inside the arms of a match too, or that `inputs` name, where
    /// it is bound, and no longer defer it.
    fn build_read(
        &self,
        b: &mut super::Builder,
        (expr, inputs): (barb::ExprId, &[barb::Atom]),
        deferred: &mut BTreeMap<usize, barb::ExprId>,
        locals: &mut [Option<LoweredValue>],
        statics: &[Option<Fact>],
    ) {
        let mut read: Vec<usize> = inputs.iter().map(|atom| atom.0.index()).collect();
        self.reads(expr, &mut read);
        read.sort_unstable();
        for local in read {
            let Some(binding) = deferred.remove(&local) else {
                continue;
            };
            let formed = match (&statics[local], self.barb.expr(binding)) {
                (Some(Fact::Formed(formed)), barb::Expr::Con(..) | barb::Expr::Call(..)) => {
                    Some(formed.clone())
                }
                _ => None,
            };
            let value = match formed {
                Some(formed) => self
                    .lower_formed_value(b, binding, &formed)
                    .map_or(ReturnValue::Nothing, ReturnValue::Value),
                None => self.expr(b, binding, locals, statics),
            };
            if let ReturnValue::Value(value) = value {
                locals[local] = Some(counted(b, value, self.facts.expression_bounds(binding)));
            }
        }
    }

    /// Add to `out` each local `expr` reads, inside the arms of a match too.
    fn reads(&self, expr: barb::ExprId, out: &mut Vec<usize>) {
        let mut read = |barb::Atom(local): barb::Atom| {
            if !out.contains(&local.index()) {
                out.push(local.index());
            }
        };
        match self.barb.expr(expr) {
            barb::Expr::Atom(atom) => read(atom),
            barb::Expr::Static(_) => {}
            barb::Expr::Con(_, args) | barb::Expr::Call(_, args) => {
                self.barb.atoms(args).iter().for_each(|&atom| read(atom));
            }
            barb::Expr::Match(value, arms) => {
                read(value);
                for arm in self.barb.arms(arms) {
                    let body = arm.body;
                    for &inner in self.barb.bindings(body.bindings).iter().chain([&body.tail]) {
                        self.reads(inner, out);
                    }
                }
            }
        }
    }

    fn body_expr(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        modular: Option<[barb::Atom; 3]>,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        if let Some(inputs) = modular {
            let [base, exp, modulus] = inputs.map(|atom| Self::scalar(locals, atom));
            return ReturnValue::Value(LoweredValue::One(super::arithmetic::power_mod(
                b,
                self.width(expr),
                base,
                exp,
                modulus,
            )));
        }
        self.expr(b, expr, locals, statics)
    }

    fn propagate_static(&self, expr: barb::ExprId, statics: &[Option<Fact>]) -> Option<Fact> {
        match self.barb.expr(expr) {
            // Only a run of bytes is worth following: it is the one thing
            // something outside reads where it lies rather than as a value.
            barb::Expr::Static(value)
                if byte_shaped(self.barb, self.barb.constant(value).owner()) =>
            {
                Some(Fact::Bytes(Known { value, skip: None }))
            }
            barb::Expr::Atom(atom) => statics[atom.0.index()].clone(),
            // Known bytes less some of their first are still where they lie,
            // that much further on.
            barb::Expr::Call(function, args)
                if matches!(
                    self.callees[function.index()],
                    Callee::Sequence(barb::SequenceOperation::Drop)
                ) =>
            {
                let &[bytes, count] = self.barb.atoms(args) else {
                    unreachable!("a drop is of a sequence and a count");
                };
                match statics[bytes.0.index()].as_ref().and_then(Fact::bytes) {
                    Some(Known { value, skip: None }) => Some(Fact::Bytes(Known {
                        value,
                        skip: Some(count),
                    })),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn float_comparison(
        &self,
        b: &mut super::Builder,
        comparison: barb::FloatComparison,
        locals: &Locals,
    ) -> ValueId {
        let left = Self::scalar(locals, comparison.left);
        let right = Self::scalar(locals, comparison.right);
        let condition = if self.floats {
            b.float_not_above(comparison.format, right, left)
        } else {
            b.float_not_above_in_bits(comparison.format, right, left)
        };
        let yes = u64::from(self.barb.tag(comparison.yes));
        let no = u64::from(self.barb.tag(comparison.no));
        let class = width(barb::Bounds::at(yes).or(barb::Bounds::at(no)));
        b.if_(
            condition,
            &[class],
            |b| {
                let value = b.constant(class, yes);
                b.yield_(&[value]);
            },
            |b| {
                let value = b.constant(class, no);
                b.yield_(&[value]);
            },
        )[0]
    }

    fn expr(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        if let Some(comparison) = self.facts.float_comparison(expr) {
            let result = self.float_comparison(b, comparison, locals);
            return ReturnValue::Value(LoweredValue::One(b.convert(self.width(expr), result)));
        }
        match self.barb.expr(expr) {
            barb::Expr::Atom(atom) => {
                let lowered = locals[atom.0.index()].clone();
                // A natural held where its type's values are, a field of
                // one built anywhere, read where it is known to be less:
                // read as what it is known to be.
                if let Some(LoweredValue::One(value)) = &lowered
                    && b.class(*value) == Class::Natural
                {
                    let class = self.width(expr);
                    if class != Class::Natural {
                        return ReturnValue::Value(LoweredValue::One(b.convert(class, *value)));
                    }
                }
                lowered.into()
            }
            // A value the tier above worked out, as the word it lowers to:
            // which constructor for a tag, and what it counts to for a
            // number. One that carries nothing is nothing to carry.
            barb::Expr::Static(value) => {
                let value = self.barb.constant(value);
                let id = value.owner();
                if !self.carries[id.index()].carried() {
                    return ReturnValue::Nothing;
                }
                let carried = self.carried(id, self.facts.expression_bounds(expr));
                ReturnValue::Value(self.lower_static_value(b, carried, value))
            }
            barb::Expr::Con(ctor, args) => self.construct(b, expr, ctor, args, locals).into(),
            barb::Expr::Call(function, args) => self.call(b, expr, function, args, locals, statics),
            // A value of a type with one inhabitant says nothing by being
            // itself, so it is not held and there is nothing to test: the
            // one arm runs. Asking for a value here would refuse a match
            // that is already decided.
            barb::Expr::Match(scrutinee, arms) => self.branch(
                b,
                locals[scrutinee.0.index()].as_ref(),
                arms,
                locals,
                statics,
                self.facts.scrutinee_bounds(expr),
            ),
        }
    }

    /// A known value, held as its type is.
    fn lower_static_value(
        &self,
        b: &mut super::Builder,
        carried: Carried,
        value: barb::Constant<'_>,
    ) -> LoweredValue {
        match carried {
            Carried::One(class) => LoweredValue::One(self.static_value(b, class, value)),
            Carried::Flat(leaves) => {
                let mut values = Vec::new();
                self.static_leaves(b, value, &mut values);
                LoweredValue::Flat {
                    leaves,
                    values: values.into(),
                }
            }
        }
    }

    fn static_value(
        &self,
        b: &mut super::Builder,
        class: Class,
        value: barb::Constant<'_>,
    ) -> ValueId {
        let value = barb::single_field_constant(self.barb, value);
        match value.view() {
            barb::ConstantView::Constructor(ctor) if class == Class::Cell => {
                self.static_cell(b, ctor)
            }
            barb::ConstantView::Constructor(ctor) => {
                b.constant(class, u64::from(self.barb.tag(ctor.constructor())))
            }
            barb::ConstantView::Natural(number) => match number.try_u64() {
                Ok(lowered) => b.constant(class, lowered),
                Err(barb::TooWide) => b.natural(&number.to_biguint()),
            },
            // A sequence is held as two values and never reaches here; a
            // spine with wider steps is a cell nothing builds from bytes.
            barb::ConstantView::Spine(_) => {
                self.record_error(format!(
                    "`{}` is a known spine of wide steps, which this tier cannot lay out yet",
                    self.barb.name(self.barb.type_(value.owner()).name)
                ));
                b.constant(Class::Word, 0)
            }
        }
    }

    /// The fields of one known constructor, each as the values it is held
    /// in, end to end.
    fn static_fields(
        &self,
        b: &mut super::Builder,
        ctor: barb::ConstructorView<'_>,
        out: &mut Vec<ValueId>,
    ) {
        let values = ctor.fields();
        for (carried, value) in self.fields_carried(ctor.constructor()).zip(values) {
            match carried {
                Some(Carried::One(class)) => out.push(self.static_value(b, class, value)),
                Some(Carried::Flat(_)) => self.static_leaves(b, value, out),
                None => {}
            }
        }
    }

    /// A known product's leaves, or a known sequence's buffer and length.
    fn static_leaves(
        &self,
        b: &mut super::Builder,
        value: barb::Constant<'_>,
        out: &mut Vec<ValueId>,
    ) {
        if self.carries[value.owner().index()] == Storage::Seq {
            out.extend(self.static_sequence(b, value));
            return;
        }
        let storage = self.carries[value.owner().index()];
        let value = barb::single_field_constant(self.barb, value);
        let barb::ConstantView::Constructor(ctor) = value.view() else {
            unreachable!("a product constant is a constructor");
        };
        if let Storage::Tagged(run) = storage {
            let mut fields = Vec::new();
            self.static_fields(b, ctor, &mut fields);
            let lowered = self.tagged(b, ctor.constructor(), run, &fields);
            out.extend_from_slice(lowered.values());
            return;
        }
        self.static_fields(b, ctor, out);
    }

    /// Build one known object, its fields at the classes the cell says:
    /// laid out in the image where every part of it can be, and otherwise
    /// built as the program runs.
    fn static_cell(&self, b: &mut super::Builder, ctor: barb::ConstructorView<'_>) -> ValueId {
        if let Some(id) = self.known_cell(b, ctor) {
            return known_object(b, id, Class::Cell);
        }
        let mut fields = Vec::new();
        self.static_fields(b, ctor, &mut fields);
        let shape = self.cell_shape(b, ctor.constructor());
        b.cell(self.barb.tag(ctor.constructor()), shape, &fields)
    }

    /// A known object of `ctor`, every field laid out in the image, where
    /// every part of it can be.
    fn known_cell(
        &self,
        b: &mut super::Builder,
        ctor: barb::ConstructorView<'_>,
    ) -> Option<super::KnownId> {
        let mut leaves = Vec::new();
        self.known_fields(b, ctor, &mut leaves)?;
        let shape = self.cell_shape(b, ctor.constructor());
        Some(b.known_object(super::Known {
            tag: Some(self.barb.tag(ctor.constructor())),
            shape,
            count: 1,
            leaves: super::KnownLeaves::new(leaves),
        }))
    }

    /// A known value as a leaf of a known object of `class` holds it.
    fn known_value(
        &self,
        b: &mut super::Builder,
        class: Class,
        value: barb::Constant<'_>,
    ) -> Option<super::KnownLeaf> {
        let value = barb::single_field_constant(self.barb, value);
        Some(match value.view() {
            barb::ConstantView::Constructor(ctor) if class == Class::Cell => {
                super::KnownLeaf::Object(self.known_cell(b, ctor)?)
            }
            barb::ConstantView::Constructor(ctor) => {
                super::KnownLeaf::Number(u64::from(self.barb.tag(ctor.constructor())))
            }
            barb::ConstantView::Natural(number) => match number.try_u64() {
                Ok(lowered) => super::KnownLeaf::Number(lowered),
                Err(barb::TooWide) => {
                    super::KnownLeaf::Natural(number.to_biguint().to_bytes_le().into())
                }
            },
            barb::ConstantView::Spine(_) => return None,
        })
    }

    /// The leaves of one known constructor's fields, end to end.
    fn known_fields(
        &self,
        b: &mut super::Builder,
        ctor: barb::ConstructorView<'_>,
        out: &mut Vec<super::KnownLeaf>,
    ) -> Option<()> {
        let values = ctor.fields();
        for (carried, value) in self.fields_carried(ctor.constructor()).zip(values) {
            match carried {
                Some(Carried::One(class)) => out.push(self.known_value(b, class, value)?),
                Some(Carried::Flat(_)) => self.known_leaves(b, value, out)?,
                None => {}
            }
        }
        Some(())
    }

    /// A known product's leaves, or a known sequence's buffer, start and
    /// length, as a known object holds them.
    fn known_leaves(
        &self,
        b: &mut super::Builder,
        value: barb::Constant<'_>,
        out: &mut Vec<super::KnownLeaf>,
    ) -> Option<()> {
        let storage = self.carries[value.owner().index()];
        if storage == Storage::Seq {
            out.extend(self.known_sequence(b, value)?);
            return Some(());
        }
        let value = barb::single_field_constant(self.barb, value);
        let barb::ConstantView::Constructor(ctor) = value.view() else {
            unreachable!("a product constant is a constructor");
        };
        if let Storage::Tagged(run) = storage {
            let mut fields = Vec::new();
            self.known_fields(b, ctor, &mut fields)?;
            out.extend(self.known_tagged(b, ctor.constructor(), run, fields));
            return Some(());
        }
        self.known_fields(b, ctor, out)
    }

    /// A tagged union's leaves, as a known object holds them: its tag, each
    /// of `fields` in its slot, and nought or an empty buffer in the rest.
    fn known_tagged(
        &self,
        b: &mut super::Builder,
        ctor: barb::CtorId,
        run: barb::Range,
        fields: Vec<super::KnownLeaf>,
    ) -> Vec<super::KnownLeaf> {
        let mut out = Vec::new();
        {
            let classes = &self.leaves[run.range()];
            let mut leaves: Vec<Option<super::KnownLeaf>> = vec![None; classes.len()];
            leaves[0] = Some(super::KnownLeaf::Number(u64::from(self.barb.tag(ctor))));
            for (&slot, field) in self.slots(ctor, run).iter().zip(fields) {
                leaves[slot] = Some(field);
            }
            for (leaf, &class) in leaves.into_iter().zip(classes) {
                out.push(match leaf {
                    Some(leaf) => leaf,
                    None if class == Class::Buffer => {
                        let empty = b.shape(&[]);
                        super::KnownLeaf::Object(b.known_object(super::Known {
                            tag: None,
                            shape: empty,
                            count: 0,
                            leaves: super::KnownLeaves::new(Vec::new()),
                        }))
                    }
                    None => super::KnownLeaf::Number(0),
                });
            }
        }
        out
    }

    /// A known sequence as a known buffer, from its first element, and its
    /// length.
    fn known_sequence(
        &self,
        b: &mut super::Builder,
        value: barb::Constant<'_>,
    ) -> Option<[super::KnownLeaf; 3]> {
        let owner = peeled(self.barb, value.owner()).expect("a sequence is not cyclic");
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence constant has a sequence type");
        };
        let value = barb::single_field_constant(self.barb, value);
        let barb::ConstantView::Spine(spine) = value.view() else {
            unreachable!("a sequence constant is a spine");
        };
        let element = usize::from(recursive == 0);
        let shape = self.element_shape(b, push, element);
        let (leaves, count) = self.known_elements(b, spine, (push, recursive))?;
        let count = u32::try_from(count).ok()?;
        let buffer = b.known_object(super::Known {
            tag: None,
            shape,
            count,
            leaves: super::KnownLeaves::new(leaves),
        });
        Some([
            super::KnownLeaf::Object(buffer),
            super::KnownLeaf::Number(0),
            super::KnownLeaf::Number(u64::from(count)),
        ])
    }

    /// Every leaf of every element of a known sequence pushed by `push`,
    /// its rest field `recursive`, element after element, and how many
    /// elements there are.
    fn known_elements(
        &self,
        b: &mut super::Builder,
        spine: barb::SpineView<'_>,
        (push, recursive): (barb::CtorId, usize),
    ) -> Option<(Vec<super::KnownLeaf>, usize)> {
        let element = usize::from(recursive == 0);
        let mut leaves = Vec::new();
        let count = if let Some(bytes) = spine.to_bytes() {
            if let Some(carried) = self.field_carried(push, element) {
                let Carried::One(class) = carried else {
                    unreachable!("a byte is not a product");
                };
                if matches!(class, Class::Cell | Class::Buffer) {
                    return None;
                }
                leaves.extend(
                    bytes
                        .iter()
                        .map(|&byte| super::KnownLeaf::Number(u64::from(byte))),
                );
            }
            bytes.len()
        } else {
            let elements = spine.elements();
            for fields in &elements {
                for (at, &field) in fields.iter().enumerate() {
                    let at = if at >= recursive { at + 1 } else { at };
                    match self.field_carried(push, at) {
                        Some(Carried::One(class)) => {
                            leaves.push(self.known_value(b, class, field)?);
                        }
                        Some(Carried::Flat(_)) => self.known_leaves(b, field, &mut leaves)?,
                        None => {}
                    }
                }
            }
            elements.len()
        };
        Some((leaves, count))
    }

    /// Build a known sequence by pushing its elements, from its end back:
    /// the buffer is nothing else's, so each push writes in place.
    fn static_sequence(&self, b: &mut super::Builder, value: barb::Constant<'_>) -> [ValueId; 3] {
        let owner = peeled(self.barb, value.owner()).expect("a sequence is not cyclic");
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence constant has a sequence type");
        };
        let value = barb::single_field_constant(self.barb, value);
        // An empty sequence lays nothing out, whatever it would hold.
        let bytes = match value.view() {
            barb::ConstantView::Spine(spine) if spine.length() == 0u8.into() => Some(Vec::new()),
            barb::ConstantView::Spine(spine) => spine.to_bytes(),
            _ => None,
        };
        let Some(bytes) = bytes else {
            let barb::ConstantView::Spine(spine) = value.view() else {
                unreachable!("a sequence constant is a spine");
            };
            return self.static_elements(b, (value, spine), push, recursive);
        };
        if bytes.is_empty() {
            let shape = self.element_shape(b, push, usize::from(recursive == 0));
            let none = b.constant(Class::Word, 0);
            return [b.buffer_empty(shape), none, none];
        }
        // Laid out before the program runs, however long: nothing is built,
        // and its size is its bytes.
        let known = self.lower_known_sequence(b, value);
        known.expect("bytes held as no number are a count, laid out")
    }

    /// A known sequence laid out in the image whole, where every part of it
    /// can be: its buffer, from its first element, and its length.
    fn lower_known_sequence(
        &self,
        b: &mut super::Builder,
        value: barb::Constant<'_>,
    ) -> Option<[ValueId; 3]> {
        let [
            super::KnownLeaf::Object(buffer),
            _,
            super::KnownLeaf::Number(len),
        ] = self.known_sequence(b, value)?
        else {
            unreachable!("a known sequence is a buffer, a start and a length");
        };
        let buffer = b.push_known(buffer, Class::Buffer);
        let start = b.constant(Class::Word, 0);
        Some([buffer, start, b.constant(Class::Word, len)])
    }

    /// Known elements of any kind pushed one at a time, from the last, each
    /// as the values its fields are held in.
    fn static_elements(
        &self,
        b: &mut super::Builder,
        (value, spine): (barb::Constant<'_>, barb::SpineView<'_>),
        push: barb::CtorId,
        recursive: usize,
    ) -> [ValueId; 3] {
        let elements = spine.elements();
        let shape = self.element_shape(b, push, usize::from(recursive == 0));
        let len = u64::try_from(elements.len()).expect("a length fits 64 bits");
        if let Some(sequence) = self.lower_known_sequence(b, value) {
            return sequence;
        }
        // Each element built just before it is pushed, from the last, so
        // what it is built from is held no longer than its push: built all
        // first, a list of six hundred records held seven thousand values
        // across every push.
        let mut buffer = b.buffer_empty(shape);
        let mut first = b.constant(Class::Word, 0);
        for (len, fields) in elements.iter().rev().enumerate() {
            let values = self.static_element(b, fields, (push, recursive));
            let len = b.constant(
                Class::Word,
                u64::try_from(len).expect("a length fits 64 bits"),
            );
            [buffer, first] = b.buffer_push(BufferSlice::new(buffer, first, len), shape, &values);
        }
        [buffer, first, b.constant(Class::Word, len)]
    }

    /// One known element's fields, each as the values it is held in.
    fn static_element(
        &self,
        b: &mut super::Builder,
        fields: &[barb::Constant<'_>],
        (push, recursive): (barb::CtorId, usize),
    ) -> Vec<ValueId> {
        let mut values = Vec::new();
        for (at, &field) in fields.iter().enumerate() {
            let at = if at >= recursive { at + 1 } else { at };
            match self.field_carried(push, at) {
                Some(Carried::One(class)) => values.push(self.static_value(b, class, field)),
                Some(Carried::Flat(_)) => self.static_leaves(b, field, &mut values),
                None => {}
            }
        }
        values
    }

    /// Record the first thing this tier cannot lay out. Emission has no
    /// error channel of its own -- a region is built by callbacks that
    /// answer values -- so the failure is kept here and read back once the
    /// body is built, which is where lowering can still refuse the program.
    fn record_error(&self, why: String) {
        let mut error = self.error.borrow_mut();
        if error.is_none() {
            *error = Some(why);
        }
    }

    /// An instruction where the tier below has one, a platform routine where
    /// something outside answers, and a call otherwise. An argument that
    /// carries nothing is not passed.
    #[expect(
        clippy::too_many_lines,
        reason = "one dispatch over every kind of callee"
    )]
    fn call(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        function: barb::FnId,
        arguments: barb::Range,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        let (results, result_class) = match &self.callees[function.index()] {
            Callee::Instruction(operation) => {
                // An operand the enclosing branch bounds is read at the
                // width it is proven to have. Left a natural, it would be
                // read at the operation's width, which on a narrow word is
                // several words and a division to take them apart.
                let mut args = self.call_arguments(function, arguments, locals);
                for (value, &bound) in args.iter_mut().zip(self.facts.argument_bounds(expr)) {
                    if b.class(*value) == Class::Natural && width(bound) != Class::Natural {
                        *value = b.convert(width(bound), *value);
                    }
                }
                if matches!(operation, barb::Operation::Add | barb::Operation::Mul)
                    && let Some(affine) = self.facts.affine(expr)
                {
                    return ReturnValue::Value(LoweredValue::One(
                        self.affine(b, expr, affine, locals),
                    ));
                }
                return ReturnValue::Value(LoweredValue::One(self.operation(
                    b,
                    *operation,
                    self.width(expr),
                    &args,
                )));
            }
            Callee::Rotation(rotation) => {
                let args = self.call_arguments(function, arguments, locals);
                let bits = b.constant(Class::fixed(7), u64::from(rotation.bits));
                let count = self.operation(
                    b,
                    barb::Operation::Mod,
                    Class::fixed(u16::try_from(rotation.bits.ilog2()).expect("rotation width")),
                    &[args[1], bits],
                );
                let two = b.constant(Class::fixed(2), 2);
                let factor = self.operation(
                    b,
                    barb::Operation::Pow,
                    Class::fixed(rotation.bits),
                    &[two, count],
                );
                let wide = if rotation.bits <= 32 {
                    Class::fixed(rotation.bits * 2)
                } else {
                    Class::Natural
                };
                let moved = self.operation(b, barb::Operation::Mul, wide, &[args[0], factor]);
                let modulus = if rotation.bits < 64 {
                    b.constant(Class::fixed(rotation.bits + 1), 1u64 << rotation.bits)
                } else {
                    b.natural(&(num_bigint::BigUint::from(1u8) << usize::from(rotation.bits)))
                };
                let low = self.operation(
                    b,
                    barb::Operation::Mod,
                    Class::fixed(rotation.bits),
                    &[moved, modulus],
                );
                let high = self.operation(
                    b,
                    barb::Operation::Div,
                    Class::fixed(rotation.bits),
                    &[moved, modulus],
                );
                let rotated = self.operation(
                    b,
                    barb::Operation::Add,
                    Class::fixed(rotation.bits),
                    &[low, high],
                );
                return ReturnValue::Value(LoweredValue::One(b.convert(self.width(expr), rotated)));
            }
            Callee::Float(float) => {
                let args = self.call_arguments(function, arguments, locals);
                return ReturnValue::Value(LoweredValue::One(b.float(*float, &args)));
            }
            &Callee::Count(count, word, has_native_count) => {
                let args = self.call_arguments(function, arguments, locals);
                // What is counted is below the count's width, which facts
                // proved before recognizing it, so reading it there takes
                // nothing off.
                let value = if b.class(args[0]).fits(Class::fixed(count.bits)) {
                    args[0]
                } else {
                    b.convert(Class::fixed(count.bits), args[0])
                };
                let counted = bits_counted(b, count, value, (word, has_native_count));
                return ReturnValue::Value(LoweredValue::One(b.convert(self.width(expr), counted)));
            }
            Callee::Sequence(barb::SequenceOperation::Length) => {
                return ReturnValue::Value(LoweredValue::One(
                    self.length(b, expr, arguments, locals, statics),
                ));
            }
            Callee::Sequence(barb::SequenceOperation::Drop) => {
                return ReturnValue::Value(self.dropped(b, arguments, locals));
            }
            Callee::Sequence(barb::SequenceOperation::Take) => {
                return ReturnValue::Value(self.taken(b, arguments, locals));
            }
            Callee::Sequence(barb::SequenceOperation::Replace) => {
                return ReturnValue::Value(self.replaced(
                    b,
                    CallSite {
                        function,
                        arguments,
                    },
                    locals,
                ));
            }
            Callee::Sequence(barb::SequenceOperation::Append) => {
                return ReturnValue::Value(self.appended(
                    b,
                    CallSite {
                        function,
                        arguments,
                    },
                    locals,
                ));
            }
            Callee::Sequence(
                operation @ (barb::SequenceOperation::ReverseOnto
                | barb::SequenceOperation::Prepend),
            ) => {
                let order = if *operation == barb::SequenceOperation::ReverseOnto {
                    PrependOrder::Reverse
                } else {
                    PrependOrder::Forward
                };
                return ReturnValue::Value(self.prepended(
                    b,
                    CallSite {
                        function,
                        arguments,
                    },
                    locals,
                    order,
                ));
            }
            Callee::External {
                id,
                routine,
                host_args,
            } => {
                let call = (*routine, host_args.as_slice());
                let args = self.outside_arguments(b, function, arguments, locals, statics, call);
                (b.call(*id, &args), routine.result_class())
            }
            Callee::Built {
                routine,
                built,
                primitive,
            } => {
                let call = CallSite {
                    function,
                    arguments,
                };
                let built = BuiltRoutine {
                    routine,
                    implementation: built,
                    primitive: *primitive,
                };
                let results = self.built(b, call, locals, statics, built);
                (results, None)
            }
            Callee::Inline { params, returns } => {
                let mut args = self.call_arguments(function, arguments, locals);
                // A held loop going on to the next round of a held loop
                // holding it leaves for it.
                if self.onward.borrow().contains(&expr) {
                    for (arg, &required) in args.iter_mut().zip(params) {
                        *arg = met(b, *arg, required);
                    }
                    b.break_(&args);
                    return ReturnValue::Never;
                }
                if self.is_loop_back_edge(expr) {
                    for (arg, &required) in args.iter_mut().zip(params) {
                        *arg = met(b, *arg, required);
                    }
                    b.continue_(&args);
                    return ReturnValue::Never;
                }
                // The loop goes round at the classes its parameters are,
                // which is where it starts too, however narrow what starts
                // it is.
                for (arg, &required) in args.iter_mut().zip(params) {
                    if b.class(*arg) != required {
                        *arg = b.convert(required, *arg);
                    }
                }
                if let Some(enclosing_loop) = self.enclosing_loop(function) {
                    self.lower_nested_loop(b, function, &args, enclosing_loop);
                    return ReturnValue::Never;
                }
                (self.inlined(b, function, &args, returns), None)
            }
            Callee::Function(callee) => {
                let callee = *callee;
                let mut args = self.call_arguments(function, arguments, locals);
                for (at, arg) in args.iter_mut().enumerate() {
                    let required = b.parameter_classes(callee)[at];
                    *arg = met(b, *arg, required);
                }
                if self.is_loop_back_edge(expr) {
                    b.continue_(&args);
                    return ReturnValue::Never;
                }
                // A held loop going on to the next round of the function
                // holding it leaves for it.
                if self.onward.borrow().contains(&expr) {
                    b.break_(&args);
                    return ReturnValue::Never;
                }
                (b.call(callee, &args), None)
            }
            &Callee::AsLength(checked) => {
                let args = self.call_arguments(function, arguments, locals);
                let number = args[0];
                if let Some((most, fail)) = checked {
                    let lowered = b.constant(Class::Word, most);
                    let most = b.convert(Class::Natural, lowered);
                    let wide = if b.class(number) == Class::Natural {
                        number
                    } else {
                        b.convert(Class::Natural, number)
                    };
                    let past = b.compare(Relation::Less, most, wide);
                    b.fail_if(past, fail);
                }
                let class = self.width(expr);
                return ReturnValue::Value(LoweredValue::One(if b.class(number) == class {
                    number
                } else {
                    b.convert(class, number)
                }));
            }
            &(Callee::TooLong(fail) | Callee::NeverCalled(fail)) => {
                b.call(fail, &[]);
                return ReturnValue::Never;
            }
            Callee::Unreachable => unreachable!("a lowered call must have been demanded"),
        };
        self.lower_call_result(b, expr, function, &results, result_class)
    }

    /// One sequence's elements put before another's, in order or reversed:
    /// the buffer holding them, where in it they start, and how many.
    fn prepended(
        &self,
        b: &mut super::Builder,
        CallSite {
            function,
            arguments,
        }: CallSite,
        locals: &Locals,
        order: PrependOrder,
    ) -> LoweredValue {
        let &[from, onto] = self.barb.atoms(arguments) else {
            unreachable!("a prepend is of two sequences");
        };
        let sequence = self.barb.params(function)[0];
        let shape = self.sequence_shape(b, sequence);
        let lowered = |atom: barb::Atom| {
            let values = locals[atom.0.index()]
                .as_ref()
                .expect("a prepended sequence is carried")
                .values();
            BufferSlice::new(values[0], values[1], values[2])
        };
        let (from, onto) = (lowered(from), lowered(onto));
        let [buffer, first] = if order == PrependOrder::Reverse {
            b.buffer_prepend(onto, from, shape)
        } else {
            b.buffer_extend(from, onto, shape)
        };
        let len = b.binary_at(Class::Word, Binary::Add, onto.len, from.len);
        LoweredValue::Flat {
            leaves: sequence_run(),
            values: [buffer, first, len].as_slice().into(),
        }
    }

    /// A sequence without as many of its first elements as a count says:
    /// the same buffer, from that many elements on.
    fn dropped(
        &self,
        b: &mut super::Builder,
        arguments: barb::Range,
        locals: &Locals,
    ) -> LoweredValue {
        let &[sequence, count] = self.barb.atoms(arguments) else {
            unreachable!("a drop is of a sequence and a count");
        };
        let values = locals[sequence.0.index()]
            .as_ref()
            .expect("a dropped sequence is carried")
            .values();
        let (buffer, first, len) = (values[0], values[1], values[2]);
        let count = Self::scalar(locals, count);
        // A count a word holds: what is left is the length less the count,
        // stopping at nought, and it starts that much further on. Where
        // nothing is left where it starts says nothing, as nothing is read
        // there, so it needs no holding to the length.
        if !matches!(b.class(count), Class::Natural) {
            let count = met(b, count, Class::Word);
            let later = b.binary(Binary::Add, first, count);
            let rest = b.binary_at(Class::Word, Binary::Monus, len, count);
            return LoweredValue::Flat {
                leaves: sequence_run(),
                values: [buffer, later, rest].as_slice().into(),
            };
        }
        let skipped = Self::skipped(b, count, (len, None));
        let later = b.binary(Binary::Add, first, skipped);
        let rest = b.binary_at(Class::Word, Binary::Sub, len, skipped);
        LoweredValue::Flat {
            leaves: sequence_run(),
            values: [buffer, later, rest].as_slice().into(),
        }
    }

    /// A sequence's first elements: the same buffer from the same start,
    /// holding fewer, so nothing is copied.
    fn taken(
        &self,
        b: &mut super::Builder,
        arguments: barb::Range,
        locals: &Locals,
    ) -> LoweredValue {
        let &[sequence, count] = self.barb.atoms(arguments) else {
            unreachable!("a take is of a sequence and a count");
        };
        let values = locals[sequence.0.index()]
            .as_ref()
            .expect("a taken sequence is carried")
            .values();
        let (buffer, first, len) = (values[0], values[1], values[2]);
        let kept = Self::skipped(b, Self::scalar(locals, count), (len, None));
        LoweredValue::Flat {
            leaves: sequence_run(),
            values: [buffer, first, kept].as_slice().into(),
        }
    }

    /// A sequence followed by one more element: written after its last,
    /// where nothing else holds its buffer and there is room.
    fn appended(
        &self,
        b: &mut super::Builder,
        CallSite {
            function,
            arguments,
        }: CallSite,
        locals: &Locals,
    ) -> LoweredValue {
        let &[sequence, value] = self.barb.atoms(arguments) else {
            unreachable!("an append is of a sequence and an element");
        };
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, self.barb.params(function)[0])
        else {
            unreachable!("an append is to a sequence");
        };
        let &[buffer, first, len] = locals[sequence.0.index()]
            .as_ref()
            .expect("an appended sequence is carried")
            .values()
        else {
            unreachable!("a sequence is held as its buffer, start and length");
        };
        let element = usize::from(recursive == 0);
        let fields = self.element_leaves(b, (push, element), value, locals);
        let shape = self.element_shape(b, push, element);
        let [written, start] =
            b.buffer_append(BufferSlice::new(buffer, first, len), shape, &fields);
        let one = b.constant(Class::Word, 1);
        let longer = b.binary_at(Class::Word, Binary::Add, len, one);
        LoweredValue::Flat {
            leaves: sequence_run(),
            values: [written, start, longer].as_slice().into(),
        }
    }

    /// A sequence with the element a count reaches replaced by a value: the
    /// same buffer written where nothing else holds it, and the sequence
    /// unchanged where the count reaches past its last.
    fn replaced(&self, b: &mut super::Builder, call: CallSite, locals: &Locals) -> LoweredValue {
        let &[sequence, count, value] = self.barb.atoms(call.arguments) else {
            unreachable!("a replacement is of a sequence, a count and a value");
        };
        let barb::TypeShape::Sequence {
            push, recursive, ..
        } = barb::type_shape(self.barb, self.barb.params(call.function)[0])
        else {
            unreachable!("a replacement is of a sequence");
        };
        let &[buffer, first, len] = locals[sequence.0.index()]
            .as_ref()
            .expect("a replaced sequence is carried")
            .values()
        else {
            unreachable!("a sequence is held as its buffer, start and length");
        };
        let element = usize::from(recursive == 0);
        let fields = self.element_leaves(b, (push, element), value, locals);
        let shape = self.element_shape(b, push, element);
        let index = Self::skipped(b, Self::scalar(locals, count), (len, None));
        let sequence = BufferSlice::new(buffer, first, len);
        let written = if below(b, index, len) {
            b.buffer_replace(sequence, index, shape, &fields).to_vec()
        } else {
            let within = b.compare(Relation::Less, index, len);
            b.if_(
                within,
                &[Class::Buffer, Class::Word],
                |b| {
                    let written = b.buffer_replace(sequence, index, shape, &fields);
                    b.yield_(&written);
                },
                |b| b.yield_(&[buffer, first]),
            )
        };
        LoweredValue::Flat {
            leaves: sequence_run(),
            values: [written[0], written[1], len].as_slice().into(),
        }
    }

    /// As many of `len` as `count` says, or all of them where it says more:
    /// a word, since it is no more than `len` is. Where `len` is `known`
    /// and `count` can be no more, it is `count`, and nothing is asked.
    fn skipped(
        b: &mut super::Builder,
        count: ValueId,
        (len, known): (ValueId, Option<u64>),
    ) -> ValueId {
        let most = b.class(count).facts().and_then(|facts| facts.high);
        let known = known.or_else(|| b.class(len).facts().map(|facts| facts.low));
        if let (Some(most), Some(known)) = (most, known)
            && most <= known
        {
            return met(b, count, Class::Word);
        }
        let class = super::arithmetic::widest(b.class(count), Class::Word);
        let (wide_count, wide_len) = (met(b, count, class), met(b, len, class));
        let more = b.compare(Relation::Less, wide_len, wide_count);
        let skipped = b.if_(
            more,
            &[class],
            |b| b.yield_(&[wide_len]),
            |b| b.yield_(&[wide_count]),
        )[0];
        met(b, skipped, Class::Word)
    }

    /// How many elements a sequence holds, which is its length leaf.
    ///
    /// Known bytes are as many as they are, less as many as were dropped from
    /// the front of them, without asking the buffer they were built into.
    fn length(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        arguments: barb::Range,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ValueId {
        let [sequence] = self.barb.atoms(arguments) else {
            unreachable!("a length is of one sequence");
        };
        let len = if let Some(Known { value, skip }) =
            statics[sequence.0.index()].as_ref().and_then(Fact::bytes)
        {
            let known = u64::try_from(self.bytes(value).len()).expect("a length fits 64 bits");
            let total = b.constant(Class::Word, known);
            skip.map_or(total, |count| {
                let skipped = Self::skipped(b, Self::scalar(locals, count), (total, Some(known)));
                b.binary(Binary::Sub, total, skipped)
            })
        } else {
            locals[sequence.0.index()]
                .as_ref()
                .expect("a counted sequence is carried")
                .values()[2]
        };
        // A length is held in a word, which is what the tier above was told
        // a length can be; only a class with no greatest number needs it
        // converted.
        let class = self.width(expr);
        if class == Class::Natural {
            b.convert(class, len)
        } else {
            len
        }
    }

    /// What a call answers: what its result type does, which is nothing
    /// ever where that type has no values -- and at the width the name it
    /// calls was declared at, which the caller may hold wider.
    fn lower_call_result(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        function: barb::FnId,
        results: &[ValueId],
        result_class: Option<Class>,
    ) -> ReturnValue<LoweredValue> {
        let result = self.barb.function(function).result;
        self.return_kind(result).map(|()| {
            let carried = self.carried(result, self.facts.expression_bounds(expr));
            let Carried::One(class) = carried else {
                return LoweredValue::of(carried, results);
            };
            let value = *results.first().expect("a result where a type carries one");
            LoweredValue::One(if result_class == Some(Class::Word) {
                value
            } else if result_class.is_some_and(|result_class| !result_class.fits(class)) {
                b.convert(class, value)
            } else {
                value
            })
        })
    }

    /// The machine values a call hands over: each carried argument's, end
    /// to end.
    fn call_arguments(
        &self,
        function: barb::FnId,
        args: barb::Range,
        locals: &Locals,
    ) -> Vec<ValueId> {
        let mut values = Vec::new();
        for ((atom, _), _) in self
            .barb
            .atoms(args)
            .iter()
            .zip(self.barb.params(function))
            .zip(&self.takes[function.index()])
            .filter(|((_, ty), used)| **used && self.carries[ty.index()].carried())
        {
            let lowered = locals[atom.0.index()]
                .as_ref()
                .expect("a demanded call argument to carry a value");
            values.extend_from_slice(lowered.values());
        }
        values
    }

    /// The one value a scalar local is held in.
    fn scalar(locals: &Locals, atom: barb::Atom) -> ValueId {
        locals[atom.0.index()]
            .as_ref()
            .expect("a scalar local to carry a value")
            .one()
    }

    /// Materialize a target-independent affine summary as machine arithmetic.
    /// Earlier bindings may still have emitted their source operations; the
    /// machine optimizer removes those when this expression bypasses them.
    fn affine(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        affine: &barb::Affine,
        locals: &Locals,
    ) -> ValueId {
        let class = self.width(expr);
        let mut result = None;
        for &barb::AffineTerm { atom, coefficient } in &affine.terms {
            let value = Self::scalar(locals, atom);
            let term = match coefficient {
                1 => value,
                // Preserve the primitive operation already present in x+x.
                // Machine simplification can make fixed-width doubling a
                // shift, while runtime naturals retain their cheaper add.
                2 => super::arithmetic::lower(b, barb::Operation::Add, class, value, value),
                _ => {
                    let coefficient = b.constant(width(barb::Bounds::at(coefficient)), coefficient);
                    super::arithmetic::lower(b, barb::Operation::Mul, class, value, coefficient)
                }
            };
            result = Some(result.map_or(term, |lowered| {
                super::arithmetic::lower(b, barb::Operation::Add, class, lowered, term)
            }));
        }
        if affine.constant != 0 || result.is_none() {
            let constant = b.constant(width(barb::Bounds::at(affine.constant)), affine.constant);
            result = Some(result.map_or(constant, |lowered| {
                super::arithmetic::lower(b, barb::Operation::Add, class, lowered, constant)
            }));
        }
        met(
            b,
            result.expect("an affine form has a term or constant"),
            class,
        )
    }

    /// The machine values a call to something outside hands over.
    ///
    /// A byte string is handed over where it lies: its bytes go in machine
    /// data and the routine reads the address and the length. Nothing about
    /// this is one routine's rule -- it is what the contract said the
    /// routine reads, so a second one taking a string needs nothing here.
    fn outside_arguments(
        &self,
        b: &mut super::Builder,
        function: barb::FnId,
        arguments: barb::Range,
        locals: &Locals,
        statics: &[Option<Fact>],
        (routine, host_args): (&Routine, &[HostArgument]),
    ) -> Vec<ValueId> {
        let mut args = Vec::with_capacity(host_args.len());
        let carried = self
            .barb
            .atoms(arguments)
            .iter()
            .zip(self.barb.params(function))
            .skip(authority(routine))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased);
        for ((atom, _), host_arg) in carried.zip(host_args) {
            match host_arg {
                HostArgument::Value(_) => args.push(Self::scalar(locals, *atom)),
                HostArgument::Bytes => {
                    // Something outside reads bytes where they lie, which
                    // is somewhere only a value known before the program
                    // runs is. One worked out while it runs would have to
                    // be copied somewhere contiguous first, and nothing
                    // below here does that yet.
                    let whole = statics[atom.0.index()]
                        .as_ref()
                        .and_then(Fact::bytes)
                        .filter(|known| known.skip.is_none());
                    let bytes = whole.map(|known| known.value).map_or_else(
                        || {
                            self.record_error(format!(
                                "`{}` reads a byte string where it lies, and this one is worked out while the program runs",
                                self.barb.name(self.barb.function(function).name)
                            ));
                            Vec::new()
                        },
                        |literal| self.bytes(literal),
                    );
                    let data = b.data(&bytes);
                    args.push(b.address_of(data));
                    args.push(b.data_len(data));
                }
            }
        }
        args
    }

    /// A routine built here, called: what it answers.
    fn built(
        &self,
        b: &mut super::Builder,
        call: CallSite,
        locals: &Locals,
        statics: &[Option<Fact>],
        built: BuiltRoutine<'_>,
    ) -> Vec<ValueId> {
        let carried = self.call_parameter_atoms(call, built.routine);
        match built.implementation {
            Built::Put(_) => {
                let mut args = Vec::with_capacity(carried.len() + 1);
                let mut buffers = Vec::new();
                for (&RoutineArgument { atom, ty }, takes) in
                    carried.iter().zip(&built.routine.parameters)
                {
                    match takes {
                        Parameter::Scalar(_) => args.push(Self::scalar(locals, atom)),
                        Parameter::StaticBytes | Parameter::Bytes | Parameter::Address => {
                            let bytes = self.byte_element(ty);
                            let (run, buffer) = self.run(b, atom, locals, statics, bytes);
                            // Where they start, and how many where it is asked.
                            args.extend(run.into_iter().take(takes.width()));
                            buffers.extend(buffer);
                        }
                    }
                }
                let result = b.call_one(built.primitive, &args);
                // The primitive read the bytes where they lie, so what holds
                // them goes only after it answers.
                for buffer in buffers {
                    b.keep(buffer);
                }
                vec![result]
            }
            Built::Read(_) => {
                let [leading @ .., RoutineArgument { atom: count, .. }] = &carried[..] else {
                    unreachable!("a read is handed a count");
                };
                let leading: Vec<_> = leading
                    .iter()
                    .map(|argument| Self::scalar(locals, argument.atom))
                    .collect();
                let bytes = self.filled_element(self.barb.function(call.function).result);
                let count = Self::scalar(locals, *count);
                Self::filled(b, built.primitive, (&leading, count), bytes).to_vec()
            }
        }
    }

    /// The arguments a routine is called with past its authority, those
    /// carrying something, in order.
    fn call_parameter_atoms(
        &self,
        CallSite {
            function,
            arguments,
        }: CallSite,
        routine: &Routine,
    ) -> Vec<RoutineArgument> {
        self.barb
            .atoms(arguments)
            .iter()
            .zip(self.barb.params(function))
            .skip(authority(routine))
            .filter(|(_, ty)| self.carries[ty.index()] != Storage::Erased)
            .map(|(&atom, &ty)| RoutineArgument { atom, ty })
            .collect()
    }

    /// The class a byte string of type `ty` holds each byte at.
    fn byte_element(&self, ty: barb::TypeId) -> Class {
        byte_element(self.barb, self.facts, &self.carries, ty)
    }

    /// A byte string, as where it starts and how many bytes a primitive
    /// reads there, and the buffer holding them if one does: where it lies
    /// in data if it is known before the program runs, and otherwise where
    /// its bytes lie in the buffer holding them.
    fn run(
        &self,
        b: &mut super::Builder,
        atom: barb::Atom,
        locals: &Locals,
        statics: &[Option<Fact>],
        element: Class,
    ) -> ([ValueId; 2], Option<ValueId>) {
        if let Some(Known { value, skip }) = statics[atom.0.index()].as_ref().and_then(Fact::bytes)
        {
            let bytes = self.bytes(value);
            let known = u64::try_from(bytes.len()).expect("a length fits 64 bits");
            let data = b.data(&bytes);
            let at = b.address_of(data);
            let len = b.data_len(data);
            let run = skip.map_or([at, len], |count| {
                let skipped = Self::skipped(b, Self::scalar(locals, count), (len, Some(known)));
                let start = b.convert(Class::Word, at);
                let start = b.binary(Binary::Add, start, skipped);
                let rest = b.binary(Binary::Sub, len, skipped);
                [b.convert(Class::Address, start), rest]
            });
            return (run, None);
        }
        let lowered = locals[atom.0.index()]
            .as_ref()
            .expect("a string handed out is carried");
        let [buffer, first, len] = lowered.values() else {
            unreachable!("a byte string is held as a sequence");
        };
        let bytes = b.shape(&[element]);
        let at = b.buffer_at(BufferPosition::new(*buffer, *first), bytes);
        ([at, *len], Some(*buffer))
    }

    /// The class the byte string a read answers holds each byte at: the
    /// first of the pair it answers.
    fn filled_element(&self, ty: barb::TypeId) -> Class {
        let barb::TypeShape::Product { constructor } = barb::type_shape(self.barb, ty) else {
            unreachable!("a read answers a pair");
        };
        self.byte_element(self.barb.fields(constructor)[0])
    }

    /// Room for `count` bytes, which the primitive fills, handed `leading`
    /// first: as many of them as it says it filled, and what it answered,
    /// which is more than `count` only where it refused.
    fn filled(
        b: &mut super::Builder,
        primitive: FunctionId,
        (leading, count): (&[ValueId], ValueId),
        element: Class,
    ) -> [ValueId; 4] {
        let count = met(b, count, Class::Word);
        let bytes = b.shape(&[element]);
        let room = b.buffer_room(count, bytes);
        let start = b.constant(Class::Word, 0);
        let at = b.buffer_at(BufferPosition::new(room, start), bytes);
        let mut args = leading.to_vec();
        args.extend([at, count]);
        let result = b.call_one(primitive, &args);
        let read_failed = b.compare(Relation::Less, count, result);
        let got = b.if_(
            read_failed,
            &[Class::Word],
            |b| {
                let none = b.constant(Class::Word, 0);
                b.yield_(&[none]);
            },
            |b| b.yield_(&[result]),
        )[0];
        [room, start, got, result]
    }

    /// The first `total` bytes where `data` lies, as a sequence of elements
    /// of `class`: pushed from the last, since a sequence grows at its front.
    fn pushed_bytes(
        b: &mut super::Builder,
        start: ValueId,
        total: ValueId,
        class: Class,
    ) -> [ValueId; 3] {
        let bytes = b.shape(&[class]);
        let empty = b.buffer_empty(bytes);
        let none = b.constant(Class::Word, 0);
        let built = b.loop_(&[empty, none, none], &SEQUENCE_LEAVES, |b, state| {
            let (buffer, first, len) = (state[0], state[1], state[2]);
            let done = b.compare(Relation::Equal, len, total);
            b.exit_if(done, |b| b.break_(&[buffer, first, len]));
            let one = b.constant(Class::Word, 1);
            let rest = b.binary(Binary::Sub, total, len);
            let at = b.binary(Binary::Sub, rest, one);
            let base = b.convert(Class::Word, start);
            let place = b.binary(Binary::Add, base, at);
            let place = b.convert(Class::Address, place);
            let byte = b.load(super::Width::Byte, place, super::Offset::Bytes(0));
            let byte = b.convert(class, byte);
            let [longer, earlier] =
                b.buffer_push(BufferSlice::new(buffer, first, len), bytes, &[byte]);
            let more = b.binary(Binary::Add, len, one);
            b.continue_(&[longer, earlier, more]);
        });
        [built[0], built[1], built[2]]
    }

    /// The bytes a compile-time byte string holds, read off its encoding.
    ///
    /// # Panics
    /// If the constant is not the byte string its declaration said it is.
    fn bytes(&self, literal: barb::ConstId) -> Vec<u8> {
        // A nominal string wraps its bytes; the bytes are what is handed over.
        let value = barb::single_field_constant(self.barb, self.barb.constant(literal));
        let barb::ConstantView::Spine(string) = value.view() else {
            unreachable!("a byte string is spine encoded");
        };
        string
            .to_bytes()
            .expect("a byte string's elements are byte-wide naturals")
    }

    fn operation(
        &self,
        b: &mut super::Builder,
        operation: barb::Operation,
        class: Class,
        args: &[ValueId],
    ) -> ValueId {
        match operation {
            barb::Operation::Equals { yes, no } | barb::Operation::LessThan { yes, no } => {
                let relation = if matches!(operation, barb::Operation::Equals { .. }) {
                    Relation::Equal
                } else {
                    Relation::Less
                };
                let yes = u64::from(self.barb.tag(yes));
                let no = u64::from(self.barb.tag(no));
                let yes_class = width(barb::Bounds::at(yes));
                let no_class = width(barb::Bounds::at(no));
                // Both emitted arms must fit the join, even if range analysis
                // proves only the zero tag reachable. Narrow after the join
                // in that case, rather than truncating the other arm's tag.
                let join = super::arithmetic::widest(
                    class,
                    super::arithmetic::widest(yes_class, no_class),
                );
                let test = super::arithmetic::compare(b, relation, args[0], args[1]);
                let result = b.if_(
                    test,
                    &[join],
                    |b| {
                        let value = b.constant(yes_class, yes);
                        let value = met(b, value, join);
                        b.yield_(&[value]);
                    },
                    |b| {
                        let value = b.constant(no_class, no);
                        let value = met(b, value, join);
                        b.yield_(&[value]);
                    },
                )[0];
                met(b, result, class)
            }
            operation => super::arithmetic::lower(b, operation, class, args[0], args[1]),
        }
    }

    /// A tag is which constructor it is. A number's empty constructor is
    /// nought and its other one counts up -- which is not the same as its
    /// tag, since a program may write `Succ` before `Zero`. One that
    /// carries nothing builds nothing, and a product held flat is only its
    /// fields' values, so building one writes nothing either.
    fn construct(
        &self,
        b: &mut super::Builder,
        expr: barb::ExprId,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
    ) -> Option<LoweredValue> {
        let owner = self.barb.ctor(ctor).owner;
        if !self.carries[owner.index()].carried() {
            return None;
        }
        if barb::single_field(self.barb, owner).is_some() {
            let atom = self.barb.atoms(args)[0];
            return Some(
                locals[atom.0.index()]
                    .clone()
                    .expect("a transparent field to carry a value"),
            );
        }
        if self.carries[owner.index()] == Storage::Seq {
            return Some(self.construct_sequence(b, ctor, args, locals));
        }
        if let Storage::Tagged(run) = self.carries[owner.index()] {
            let mut fields = Vec::new();
            self.field_values(b, ctor, args, locals, &mut fields);
            return Some(self.tagged(b, ctor, run, &fields));
        }
        let class = match self.carried(owner, self.facts.expression_bounds(expr)) {
            Carried::Flat(leaves) => {
                let mut values = Vec::new();
                self.field_values(b, ctor, args, locals, &mut values);
                return Some(LoweredValue::Flat {
                    leaves,
                    values: values.into(),
                });
            }
            Carried::One(class) => class,
        };
        if class == Class::Cell {
            return Some(LoweredValue::One(self.object(b, ctor, args, locals)));
        }
        if tagged(self.barb, owner) {
            return Some(LoweredValue::One(
                b.constant(class, u64::from(self.barb.tag(ctor))),
            ));
        }
        Some(LoweredValue::One(self.count(b, class, args, locals)))
    }

    /// An object of `ctor` holding `args`, stored as its shape says.
    fn object(
        &self,
        b: &mut super::Builder,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
    ) -> ValueId {
        let mut fields = Vec::new();
        self.field_values(b, ctor, args, locals, &mut fields);
        let shape = self.cell_shape(b, ctor);
        b.cell(self.barb.tag(ctor), shape, &fields)
    }

    /// A tagged union of `ctor`, whose fields' leaves are `fields`: its tag,
    /// then each leaf in its slot, with inactive slots safe to pass or discard.
    fn tagged(
        &self,
        b: &mut super::Builder,
        ctor: barb::CtorId,
        run: barb::Range,
        fields: &[ValueId],
    ) -> LoweredValue {
        let classes = &self.leaves[run.range()];
        let mut values: Vec<Option<ValueId>> = vec![None; classes.len()];
        values[0] = Some(b.constant(classes[0], u64::from(self.barb.tag(ctor))));
        for (&slot, &value) in self.slots(ctor, run).iter().zip(fields) {
            values[slot] = Some(met(b, value, classes[slot]));
        }
        let values: Vec<_> = values
            .into_iter()
            .zip(classes)
            .map(|(value, &class)| {
                value.unwrap_or_else(|| {
                    if class == Class::Buffer {
                        let empty = b.shape(&[]);
                        b.buffer_empty(empty)
                    } else {
                        b.constant(class, 0)
                    }
                })
            })
            .collect();
        LoweredValue::Flat {
            leaves: run,
            values: values.into(),
        }
    }

    /// Where in a tagged union's run each leaf of `ctor`'s fields is held,
    /// in order: numbers a machine holds in the slots after the tag, and
    /// arbitrary-precision ones after those, and the optional buffer last.
    fn slots(&self, ctor: barb::CtorId, run: barb::Range) -> Vec<usize> {
        let classes = &self.leaves[run.range()];
        let scalars = classes[1..]
            .iter()
            .take_while(|&&class| !matches!(class, Class::Natural | Class::Buffer))
            .count();
        let (mut scalar, mut natural) = (0, 0);
        let mut slots = Vec::new();
        for carried in self.fields_carried(ctor).flatten() {
            for &class in self.classes(&carried) {
                if class == Class::Buffer {
                    slots.push(classes.len() - 1);
                } else if class == Class::Natural {
                    slots.push(1 + scalars + natural);
                    natural += 1;
                } else {
                    slots.push(1 + scalar);
                    scalar += 1;
                }
            }
        }
        slots
    }

    /// An empty sequence is an empty buffer; a step pushes its element onto
    /// the rest's buffer, taking that buffer's claim, and counts one more.
    fn construct_sequence(
        &self,
        b: &mut super::Builder,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
    ) -> LoweredValue {
        let owner = self.barb.ctor(ctor).owner;
        let barb::TypeShape::Sequence {
            empty,
            push,
            recursive,
            ..
        } = barb::type_shape(self.barb, owner)
        else {
            unreachable!("a sequence's constructor belongs to a sequence");
        };
        let values = if ctor == empty {
            let shape = self.element_shape(b, push, usize::from(recursive == 0));
            let none = b.constant(Class::Word, 0);
            [b.buffer_empty(shape), none, none]
        } else {
            self.pushed(b, (ctor, recursive), args, locals)
        };
        LoweredValue::Flat {
            leaves: sequence_run(),
            values: values.as_slice().into(),
        }
    }

    /// A sequence of `ctor`, which pushes its element before its rest,
    /// field `recursive`: the rest's buffer, taking its claim, where the
    /// longer sequence starts, and one more than it counted.
    fn pushed(
        &self,
        b: &mut super::Builder,
        (ctor, recursive): (barb::CtorId, usize),
        args: barb::Range,
        locals: &Locals,
    ) -> [ValueId; 3] {
        let atoms = self.barb.atoms(args);
        let rest = locals[atoms[recursive].0.index()]
            .as_ref()
            .expect("a sequence's rest is carried");
        let &[buffer, first, len] = rest.values() else {
            unreachable!("a sequence is held as its buffer, start and length");
        };
        let element = usize::from(recursive == 0);
        let fields = self.element_leaves(b, (ctor, element), atoms[element], locals);
        let shape = self.element_shape(b, ctor, element);
        let [pushed, earlier] = b.buffer_push(BufferSlice::new(buffer, first, len), shape, &fields);
        let one = b.constant(Class::Word, 1);
        [
            pushed,
            earlier,
            b.binary_at(Class::Word, Binary::Add, len, one),
        ]
    }

    /// The leaves of `value`, an element of a sequence pushed by `ctor` as
    /// its field `element`, each at the class the element is laid out at:
    /// none where the element carries nothing.
    fn element_leaves(
        &self,
        b: &mut super::Builder,
        (ctor, element): (barb::CtorId, usize),
        value: barb::Atom,
        locals: &Locals,
    ) -> Vec<ValueId> {
        let Some(carried) = self.field_carried(ctor, element) else {
            return Vec::new();
        };
        let lowered = locals[value.0.index()]
            .as_ref()
            .expect("a carried element carries a value");
        lowered
            .values()
            .iter()
            .zip(self.classes(&carried))
            .map(|(&value, &class)| met(b, value, class))
            .collect()
    }

    /// A number built from constructors: nought, or one more than its field.
    fn count(
        &self,
        b: &mut super::Builder,
        class: Class,
        args: barb::Range,
        locals: &Locals,
    ) -> ValueId {
        let Some(&atom) = self.barb.atoms(args).first() else {
            return b.constant(class, 0);
        };
        let one = b.constant(class, 1);
        let lowered = Self::scalar(locals, atom);
        super::arithmetic::lower(b, barb::Operation::Add, class, lowered, one)
    }

    /// A constructor's fields, each as the values it is held in, at the
    /// classes its field type says.
    ///
    /// What a value was worked out as says how wide it needs to be, not
    /// where it is kept: storing a number where a projection expects an
    /// arbitrary-precision one and reading it back would read a count as
    /// though it were an address.
    fn field_values(
        &self,
        b: &mut super::Builder,
        ctor: barb::CtorId,
        args: barb::Range,
        locals: &Locals,
        out: &mut Vec<ValueId>,
    ) {
        for (atom, carried) in self.barb.atoms(args).iter().zip(self.fields_carried(ctor)) {
            let Some(carried) = carried else {
                continue;
            };
            let lowered = locals[atom.0.index()]
                .as_ref()
                .expect("a carried field to carry a value");
            for (&value, &class) in lowered.values().iter().zip(self.classes(&carried)) {
                out.push(met(b, value, class));
            }
        }
    }

    /// Matching a number asks whether it is nought; the other arm counts the
    /// scrutinee back down to what it wraps.
    #[expect(
        clippy::too_many_lines,
        reason = "shape dispatch keeps natural, scalar-tag, and cell matches visibly distinct"
    )]
    fn branch(
        &self,
        b: &mut super::Builder,
        scrutinee: Option<&LoweredValue>,
        arms: barb::Range,
        locals: &Locals,
        statics: &[Option<Fact>],
        bounds: barb::Bounds,
    ) -> ReturnValue<LoweredValue> {
        let mut arms = reachable(self.barb, arms, bounds);
        let Some(first) = arms.next() else {
            return ReturnValue::Never;
        };
        let Some(second) = arms.next() else {
            return self.only_arm(b, scrutinee, &first, locals, statics);
        };
        let owner = self.barb.ctor(first.ctor).owner;
        let scrutinee = scrutinee.expect("a tested value is carried");
        if self.carries[owner.index()] == Storage::Seq {
            return self.sequence_branch(b, scrutinee, [first, second], locals, statics);
        }
        let is_destructured = matches!(
            self.carries[owner.index()],
            Storage::Cell | Storage::Tagged(_)
        );
        if is_destructured {
            let planned = {
                let mut carried: Vec<_> = locals
                    .iter()
                    .map(|value| value.as_ref().map(|value| value.carried(b)))
                    .collect();
                let base = carried.len();
                let mut planned: Vec<_> = [first, second]
                    .into_iter()
                    .chain(arms)
                    .map(|arm| {
                        carried.extend(self.fields_carried(arm.ctor));
                        let suffix = self.body_result(arm.body, &mut carried);
                        carried.truncate(base);
                        TagArm { arm, suffix }
                    })
                    .collect();
                let mut suffix = ReturnValue::Never;
                for arm in planned.iter_mut().rev() {
                    suffix = widest(arm.suffix, suffix);
                    arm.suffix = suffix;
                }
                planned
            };
            // A cell says which it is where it lies; a tagged union says it
            // in its first leaf.
            let tag = match scrutinee {
                LoweredValue::One(cell) => b.cell_tag(*cell),
                LoweredValue::Flat { values, .. } => values[0],
            };
            return self.cell_tags(b, scrutinee, tag, &planned, locals, statics);
        }
        // More than one arm means the value says which, so it is held, and
        // held in one value: a product is held flat, and it has one arm.
        let scrutinee = scrutinee.one();
        // A number is the one thing left that is held as a scalar and still
        // has two arms: which constructor it is, is whether it is nought.
        // This asks the classifier representation selection asks, not the
        // one the constant codec asks, which answers about encodings.
        if let barb::TypeShape::Natural { empty: nil, .. } = barb::type_shape(self.barb, owner) {
            // A number has exactly these two arms, whatever their tags.
            let (empty, counted) = if first.ctor == nil {
                (first, second)
            } else {
                (second, first)
            };
            return self.natural_branch(b, scrutinee, &empty, &counted, locals, statics);
        }
        let arms = {
            let mut carried = locals
                .iter()
                .map(|value| value.as_ref().map(|value| value.carried(b)))
                .collect();
            tag_plan([first, second].into_iter().chain(arms), |body| {
                self.body_result(body, &mut carried)
            })
        };
        let class = b.class(scrutinee);
        self.tags(b, scrutinee, class, &arms, locals, statics)
    }

    /// Matching a sequence asks whether it is empty, which its length says;
    /// the other arm reads the first element where the buffer holds it.
    fn sequence_branch(
        &self,
        b: &mut super::Builder,
        scrutinee: &LoweredValue,
        arms: [barb::Arm; 2],
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        let result = {
            let mut carried: Vec<_> = locals
                .iter()
                .map(|value| value.as_ref().map(|value| value.carried(b)))
                .collect();
            let base = carried.len();
            let mut result = ReturnValue::Never;
            for arm in arms {
                carried.extend(self.fields_carried(arm.ctor));
                result = widest(result, self.body_result(arm.body, &mut carried));
                carried.truncate(base);
            }
            result
        };
        let owner = self.barb.ctor(arms[0].ctor).owner;
        let barb::TypeShape::Sequence { empty, .. } = barb::type_shape(self.barb, owner) else {
            unreachable!("a sequence's arms belong to a sequence");
        };
        let (nil, step) = if arms[0].ctor == empty {
            (arms[0], arms[1])
        } else {
            (arms[1], arms[0])
        };
        let join = self.join(result);
        let len = scrutinee.values()[2];
        let zero = b.constant(Class::Word, 0);
        let is_empty = b.compare(Relation::Equal, len, zero);
        let results = b.if_(
            is_empty,
            &join,
            |b| {
                let result = self.only_arm(b, Some(scrutinee), &nil, locals, statics);
                yielded(b, result, &join);
            },
            |b| {
                let result = self.only_arm(b, Some(scrutinee), &step, locals, statics);
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    fn natural_branch(
        &self,
        b: &mut super::Builder,
        scrutinee: ValueId,
        empty: &barb::Arm,
        counted: &barb::Arm,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        let class = b.class(scrutinee);
        // Both arms answer alike, so whichever of them comes back says what
        // the match holds. An arm that leaves says nothing about it.
        // The counting arm binds what the scrutinee wraps, which holds what
        // the scrutinee holds.
        let result = {
            let mut carried = locals
                .iter()
                .map(|value| value.as_ref().map(|value| value.carried(b)))
                .collect();
            let result = self.body_result(empty.body, &mut carried);
            carried.push(Some(Carried::One(class)));
            widest(result, self.body_result(counted.body, &mut carried))
        };
        let join = self.join(result);
        let zero = b.constant(class, 0);
        let is_zero = b.compare(Relation::Equal, scrutinee, zero);
        let results = b.if_(
            is_zero,
            &join,
            |b| {
                let mut inner = locals.to_vec();
                let mut inner_statics = statics.to_vec();
                let result = self.body(b, empty.body, &mut inner, &mut inner_statics);
                yielded(b, result, &join);
            },
            |b| {
                let mut inner = locals.to_vec();
                let mut inner_statics = statics.to_vec();
                let one = b.constant(class, 1);
                let predecessor = b.binary(Binary::Sub, scrutinee, one);
                inner.push(Some(LoweredValue::One(predecessor)));
                inner_statics.push(None);
                let result = self.body(b, counted.body, &mut inner, &mut inner_statics);
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    fn only_arm(
        &self,
        b: &mut super::Builder,
        scrutinee: Option<&LoweredValue>,
        arm: &barb::Arm,
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        let mut inner = locals.to_vec();
        let mut inner_statics = statics.to_vec();
        let owner = self.barb.ctor(arm.ctor).owner;
        // Only a step that binds something reads the value it steps into,
        // and a type carrying nothing has no such step.
        if let Some(scrutinee) = scrutinee {
            // Ask transparency first, the way construction does. A wrapper
            // around a product is held as that product, so its storage
            // class is the product's -- and taking one apart here would
            // take the product apart a step early.
            if barb::single_field(self.barb, owner).is_some() {
                inner.push(Some(scrutinee.clone()));
                inner_statics.push(None);
            } else if self.carries[owner.index()] == Storage::Seq {
                self.bind_sequence_fields(b, scrutinee, arm.ctor, &mut inner, &mut inner_statics);
            } else if let Storage::Flat(_) = self.carries[owner.index()] {
                self.bind_flat_fields(scrutinee.values(), arm.ctor, &mut inner, &mut inner_statics);
            } else if let Storage::Tagged(run) = self.carries[owner.index()] {
                let values = scrutinee.values();
                self.bind_tagged_fields(b, values, (arm.ctor, run), &mut inner, &mut inner_statics);
            } else if self.carries[owner.index()] == Storage::Cell {
                self.bind_cell_fields(b, scrutinee.one(), arm.ctor, &mut inner, &mut inner_statics);
            } else if let barb::TypeShape::Sequence { push, .. }
            | barb::TypeShape::Natural { push, .. }
            | barb::TypeShape::Spine { push, .. } = barb::type_shape(self.barb, owner)
                && arm.ctor == push
            {
                let scrutinee = scrutinee.one();
                let one = b.constant(b.class(scrutinee), 1);
                inner.push(Some(LoweredValue::One(b.binary(
                    Binary::Sub,
                    scrutinee,
                    one,
                ))));
                inner_statics.push(None);
            }
        } else {
            // The arm still binds what its constructor declares, and a
            // constructor of a type carrying nothing declares nothing that
            // is carried either.
            for carried in self.fields_carried(arm.ctor) {
                inner.push(None);
                inner_statics.push(None);
                let message = "a carried field belongs to a carried type";
                debug_assert!(carried.is_none(), "{message}");
            }
        }
        self.body(b, arm.body, &mut inner, &mut inner_statics)
    }

    /// A step of a sequence binds its element, read from the buffer, and its
    /// rest, which is the same buffer from one element on. An empty one binds
    /// nothing.
    fn bind_sequence_fields(
        &self,
        b: &mut super::Builder,
        scrutinee: &LoweredValue,
        ctor: barb::CtorId,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        let owner = self.barb.ctor(ctor).owner;
        let barb::TypeShape::Sequence { recursive, .. } = barb::type_shape(self.barb, owner) else {
            unreachable!("a sequence's constructor belongs to a sequence");
        };
        let &[buffer, first, len] = scrutinee.values() else {
            unreachable!("a sequence is held as its buffer, start and length");
        };
        for (at, carried) in self.fields_carried(ctor).enumerate() {
            let field = carried.map(|carried| {
                if at == recursive {
                    let one = b.constant(Class::Word, 1);
                    let later = b.binary(Binary::Add, first, one);
                    // A length is counted in a word, whatever its class
                    // says it can be: the host's count of its arguments
                    // says more.
                    let shorter = b.binary_at(Class::Word, Binary::Sub, len, one);
                    return LoweredValue::of(carried, &[buffer, later, shorter]);
                }
                let shape = self.element_shape(b, ctor, at);
                let values: Vec<_> = (0u32..)
                    .zip(self.classes(&carried))
                    .map(|(leaf, &class)| {
                        b.buffer_field(class, shape, BufferPosition::new(buffer, first), leaf)
                    })
                    .collect();
                LoweredValue::of(carried, &values)
            });
            locals.push(field);
            statics.push(None);
        }
    }

    /// Taking a flat product apart reads nothing: each field is the run of
    /// its leaves, where construction laid them.
    fn bind_flat_fields(
        &self,
        values: &[ValueId],
        ctor: barb::CtorId,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        let mut rest = values;
        for carried in self.fields_carried(ctor) {
            let field = carried.map(|carried| {
                let (field, after) = rest.split_at(self.classes(&carried).len());
                rest = after;
                LoweredValue::of(carried, field)
            });
            locals.push(field);
            statics.push(None);
        }
        debug_assert!(rest.is_empty(), "every leaf belongs to a field");
    }

    /// Taking a tagged union apart reads each field's leaves from the slots
    /// its constructor laid them in, at the classes the field says: a slot
    /// is as wide as the widest leaf any constructor puts in it.
    fn bind_tagged_fields(
        &self,
        b: &mut super::Builder,
        values: &[ValueId],
        (ctor, run): (barb::CtorId, barb::Range),
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        let slots = self.slots(ctor, run);
        let mut slots = slots.iter();
        for carried in self.fields_carried(ctor) {
            let field = carried.map(|carried| {
                let leaves: Vec<_> = self
                    .classes(&carried)
                    .iter()
                    .map(|&class| {
                        let slot = *slots.next().expect("a slot per leaf");
                        met(b, values[slot], class)
                    })
                    .collect();
                LoweredValue::of(carried, &leaves)
            });
            locals.push(field);
            statics.push(None);
        }
    }

    fn bind_cell_fields(
        &self,
        b: &mut super::Builder,
        scrutinee: ValueId,
        ctor: barb::CtorId,
        locals: &mut Vec<Option<LoweredValue>>,
        statics: &mut Vec<Option<Fact>>,
    ) {
        let mut index = 0;
        let shape = self.cell_shape(b, ctor);
        for carried in self.fields_carried(ctor) {
            let field = carried.map(|carried| {
                let values: Vec<_> = self
                    .classes(&carried)
                    .iter()
                    .map(|&class| {
                        let field = b.cell_field(class, shape, scrutinee, index);
                        index += 1;
                        field
                    })
                    .collect();
                LoweredValue::of(carried, &values)
            });
            locals.push(field);
            statics.push(None);
        }
    }

    /// Matching a tag asks which one it is, arm by arm. The last needs no
    /// asking: nothing else is left for the value to be.
    ///
    /// A run of tests is what a target has instructions for. Anything
    /// cleverer -- a jump table, a search -- wants more constructors than
    /// anything here has, and would be this tier deciding what a target is
    /// better placed to.
    fn tags(
        &self,
        b: &mut super::Builder,
        scrutinee: ValueId,
        class: Class,
        arms: &[TagArm],
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        let (
            TagArm {
                arm,
                suffix: result,
            },
            rest,
        ) = arms.split_first().expect("an arm to match");
        if rest.is_empty() {
            let mut inner = locals.to_vec();
            let mut inner_statics = statics.to_vec();
            return self.body(b, arm.body, &mut inner, &mut inner_statics);
        }
        let join = self.join(*result);
        let tag = b.constant(class, u64::from(self.barb.tag(arm.ctor)));
        let is_this_one = b.compare(Relation::Equal, scrutinee, tag);
        let results = b.if_(
            is_this_one,
            &join,
            |b| {
                let mut inner = locals.to_vec();
                let mut inner_statics = statics.to_vec();
                let result = self.body(b, arm.body, &mut inner, &mut inner_statics);
                yielded(b, result, &join);
            },
            |b| {
                let result = self.tags(b, scrutinee, class, rest, locals, statics);
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    /// Matching a cell or a tagged union asks which constructor its tag
    /// says, arm by arm, and each arm takes its fields apart.
    fn cell_tags(
        &self,
        b: &mut super::Builder,
        lowered: &LoweredValue,
        discriminator: ValueId,
        arms: &[TagArm],
        locals: &Locals,
        statics: &[Option<Fact>],
    ) -> ReturnValue<LoweredValue> {
        let (
            TagArm {
                arm,
                suffix: result,
            },
            rest,
        ) = arms.split_first().expect("an arm to match");
        if rest.is_empty() {
            return self.only_arm(b, Some(lowered), arm, locals, statics);
        }
        let join = self.join(*result);
        let class = b.class(discriminator);
        let tag = b.constant(class, u64::from(self.barb.tag(arm.ctor)));
        let is_this_one = b.compare(Relation::Equal, discriminator, tag);
        let results = b.if_(
            is_this_one,
            &join,
            |b| {
                let result = self.only_arm(b, Some(lowered), arm, locals, statics);
                yielded(b, result, &join);
            },
            |b| {
                let result = self.cell_tags(b, lowered, discriminator, rest, locals, statics);
                yielded(b, result, &join);
            },
        );
        result.map(|carried| LoweredValue::of(carried, &results))
    }

    /// What a body answers, read off its shape: an `if` has to be told what
    /// its arms leave with before either of them is lowered.
    ///
    /// Local presence is occurrence-specific, not an `ExprId` cache. Reuse the
    /// scratch stack across siblings, restoring it even when a binding exits.
    fn body_result(
        &self,
        body: barb::Body,
        carried: &mut Vec<Option<Carried>>,
    ) -> ReturnValue<Carried> {
        let base = carried.len();
        let result = 'body: {
            for &binding in self.barb.bindings(body.bindings) {
                let result = self.expression_result(binding, carried);
                if matches!(result, ReturnValue::Never) {
                    break 'body result;
                }
                carried.push(result.into_option());
            }
            self.expression_result(body.tail, carried)
        };
        carried.truncate(base);
        result
    }

    /// Whether a call of `function` at `expr`, not going round, does not
    /// come back where it is written: a held loop, its call of the function
    /// holding it, and a call never made.
    fn stays(&self, function: barb::FnId, expr: barb::ExprId) -> bool {
        self.enclosing_loop(function).is_some()
            || self.onward.borrow().contains(&expr)
            || matches!(
                self.callees.get(function.index()),
                Some(Callee::NeverCalled(_))
            )
    }

    fn expression_result(
        &self,
        expr: barb::ExprId,
        carried: &mut Vec<Option<Carried>>,
    ) -> ReturnValue<Carried> {
        match self.barb.expr(expr) {
            barb::Expr::Static(value) => {
                let ty = self.barb.constant(value).owner();
                self.return_kind(ty)
                    .map(|()| self.carried(ty, self.facts.expression_bounds(expr)))
            }
            barb::Expr::Con(ctor, _) => {
                let ty = self.barb.ctor(ctor).owner;
                self.return_kind(ty)
                    .map(|()| self.carried(ty, self.facts.expression_bounds(expr)))
            }
            // A call of itself in tail position goes round again rather
            // than answering here.
            barb::Expr::Call(..) if self.is_loop_back_edge(expr) => ReturnValue::Never,
            // So does a held loop, and its call of the function holding it;
            // and a call never made does not come back where it is written.
            barb::Expr::Call(function, _) if self.stays(function, expr) => ReturnValue::Never,
            barb::Expr::Call(function, _) => {
                let ty = self.barb.function(function).result;
                self.return_kind(ty)
                    .map(|()| self.carried(ty, self.facts.expression_bounds(expr)))
            }
            barb::Expr::Match(_, arms) => {
                let base = carried.len();
                let mut result = ReturnValue::Never;
                for arm in reachable(self.barb, arms, self.facts.scrutinee_bounds(expr)) {
                    carried.extend(self.fields_carried(arm.ctor));
                    result = widest(result, self.body_result(arm.body, carried));
                    carried.truncate(base);
                }
                result
            }
            barb::Expr::Atom(atom) => match carried[atom.0.index()] {
                Some(Carried::One(Class::Cell)) => ReturnValue::Value(Carried::One(Class::Cell)),
                Some(Carried::One(_)) => ReturnValue::Value(Carried::One(self.width(expr))),
                Some(flat @ Carried::Flat(_)) => ReturnValue::Value(flat),
                None => ReturnValue::Nothing,
            },
        }
    }

    /// Whether a type answers with a value, nothing where it carries
    /// nothing, and nothing ever where it has no values at all.
    fn return_kind(&self, id: barb::TypeId) -> ReturnValue<()> {
        if uninhabited(self.barb, id) {
            return ReturnValue::Never;
        }
        self.carries[id.index()].carried().then_some(()).into()
    }
}
