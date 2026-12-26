//! Infer ranges for the numbers in a program.
//!
//! A range describes a value and doesn't depend on the target's word size.
//! Lowering uses it to choose how the value is stored. See docs/ranges.md.

use super::ExternalValueBounds;
use super::model::{CtorId, FnId, TypeId};
use super::program::Program;
use super::solve::{Solution, solve, solve_fields};
use super::{Shape, shape};
use crate::Bounds;

pub(super) mod growth;
pub(super) mod sums;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Ranges {
    pub pieces: Vec<Vec<super::ReturnedPiece>>,
    pub builders: Vec<Option<(usize, usize)>>,
    pub terms: Vec<Bounds>,
    pub matched: Vec<Bounds>,
    pub arguments: Vec<Vec<Bounds>>,
    pub parameter_bounds: Vec<Vec<Bounds>>,
    /// Whether each definition is called. The parameters of the others can have
    /// any value.
    pub called: Vec<bool>,
    pub result_bounds: Vec<Bounds>,
    pub fields: Vec<Bounds>,
    pub omitted: Vec<Option<super::solve::Check>>,
    pub counts_down: Vec<bool>,
}

pub(super) fn analyze(
    program: &Program,
    recognised: &super::recognised::Recognised,
    assumed: &Assumed,
) -> Ranges {
    let mut numeric = numeric(program, recognised, assumed);
    if assumed.word.is_some_and(|bits| bits >= 32) {
        numeric.growth = growth::infer(program, &numeric);
        numeric.reductions = sums::recognize(program, &numeric);
    }
    let mut ranges = mapped(program, solve(&numeric));
    ranges.pieces = numeric.slices;
    ranges.builders = numeric
        .returned_lengths
        .iter()
        .map(super::returned_lengths::Lengths::builder)
        .collect();
    ranges
}

/// Infers the argument ranges that inlining uses to decide tests. This is a
/// cheaper analysis that doesn't relate values to each other. The full one only
/// runs on the final program.
pub(super) fn for_inlining(
    program: &Program,
    recognised: &super::recognised::Recognised,
    assumed: &Assumed,
    callers: &[usize],
) -> Vec<Vec<Bounds>> {
    let numeric = super::numeric::extract(program, recognised, assumed);
    super::solve::solve_calls(&numeric, callers)
}

pub(super) fn fields(
    program: &Program,
    recognised: &super::recognised::Recognised,
    assumed: &Assumed,
) -> Vec<Bounds> {
    let numeric = numeric(program, recognised, assumed);
    field_bounds(program, solve_fields(&numeric))
}

fn numeric(
    program: &Program,
    recognised: &super::recognised::Recognised,
    assumed: &Assumed,
) -> super::numeric::Numeric {
    let mut numeric = super::numeric::extract(program, recognised, assumed);
    numeric.limit_sequences(program);
    numeric.read_external_records(program, assumed);
    numeric.slices = super::pieces::analyze(program, &|id| recognised.sequence(id));
    // On a 16-bit target, these lengths led to more conversions, which cost
    // more cycles.
    numeric.text_lengths = assumed.word.is_none_or(|word| word >= 32);
    numeric.counts = assumed.word.is_some_and(|word| word >= 64);
    if numeric.text_lengths {
        numeric.returned_lengths =
            super::returned_lengths::infer(program, &numeric.slices, recognised);
        numeric.list_elements = super::list_elements::ListElements::new(program);
        numeric.all_below = super::ascii::all_below(program, recognised);
    }
    numeric
}

/// Converts the solver's result for lowering. A term that the solver never
/// visited gets unrestricted bounds.
fn mapped(program: &Program, solution: Solution) -> Ranges {
    let known = |bounds: Vec<Bounds>| {
        bounds
            .into_iter()
            .map(|bounds| anything(Some(bounds)))
            .collect()
    };
    let parameters = solution.parameter_bounds;
    // A call that is passed a value nothing builds is never made, though the
    // walk entered the arm it is in, which only the range of tags decides.
    let called = parameters
        .iter()
        .map(|bounds| {
            bounds
                .as_ref()
                .is_some_and(|bounds| !bounds.iter().any(|bounds| bounds.is_nothing()))
        })
        .collect();
    let parameter_bounds = parameters
        .into_iter()
        .enumerate()
        .map(|(at, bounds)| {
            let params = program.params(FnId::at(at)).len();
            bounds.map_or_else(|| vec![Bounds::ANY; params], known)
        })
        .collect();
    Ranges {
        builders: Vec::new(),
        pieces: Vec::new(),
        terms: known(solution.terms),
        matched: known(solution.matched),
        arguments: solution.arguments.into_iter().map(known).collect(),
        parameter_bounds,
        called,
        result_bounds: solution.result_bounds.into_iter().map(anything).collect(),
        fields: field_bounds(program, solution.slots),
        omitted: solution.omitted,
        counts_down: solution.counts_down,
    }
}

fn field_bounds(program: &Program, slots: Vec<Option<Bounds>>) -> Vec<Bounds> {
    let mut fields: Vec<_> = slots.into_iter().map(anything).collect();
    // The length of a spine's rest follows from its count, so the field needs
    // no bounds.
    for ty in 0..program.types().len() {
        if let Shape::Spine {
            cons, recursive, ..
        } = shape(program, TypeId::at(ty))
        {
            fields[slot(program, cons, recursive)] = Bounds::ANY;
        }
    }
    fields
}

/// Returns unrestricted bounds for a value that the solver never reached. The
/// solver itself represents it as no value at all.
const fn anything(bounds: Option<Bounds>) -> Bounds {
    match bounds {
        Some(bounds) if !bounds.is_nothing() => bounds.interval(),
        _ => Bounds::ANY,
    }
}

/// The facts about a target that one analysis uses. They are never stored in
/// the program.
#[derive(Clone, Debug, Default)]
pub(crate) struct Assumed {
    /// A routine is found by the name in its declaration.
    pub routines: Vec<super::RoutineBounds>,
    pub length: Option<Bounds>,
    /// The bounds of a length that is passed on as a number after its list was
    /// removed. They can be small enough that arithmetic on the length fits in
    /// a word.
    pub forwarded_length_bound: Option<Bounds>,
    pub word: Option<u16>,
}

pub(super) struct ExternalResult<'a> {
    pub(super) bounds: &'a ExternalValueBounds,
    pub(super) name: &'a str,
}

impl Assumed {
    pub(super) fn external_result<'a>(
        &'a self,
        program: &'a Program,
        id: FnId,
    ) -> ExternalResult<'a> {
        let name = program
            .function(id)
            .provider()
            .map_or("", |symbol| program.name(symbol));
        let bounds = self
            .routines
            .iter()
            .find(|routine| routine.name == name)
            .map_or(&ExternalValueBounds::Anything, |routine| &routine.result);
        ExternalResult { bounds, name }
    }
}

pub(super) fn field_slots(program: &Program) -> usize {
    (0..program.types().len())
        .flat_map(|ty| program.ctors(TypeId::at(ty)))
        .map(|ctor| ctor.fields.range().end)
        .max()
        .unwrap_or(0)
}

pub(super) fn slot(program: &Program, ctor: CtorId, at: usize) -> usize {
    program.ctor(ctor).fields.range().start + at
}
