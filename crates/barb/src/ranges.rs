//! Infer conservative numeric ranges for lowering.
//!
//! Ranges describe values independently of word size. Lowering uses them to
//! choose storage. See docs/compiler/ranges.md.

use super::ExternalValueBounds;
use super::model::{CtorId, FnId, TypeId};
use super::octagon::{Differences, Intervals, Octagon};
use super::program::Program;
use super::solve::{Solution, solve, solve_fields};
use super::{Shape, shape};
use crate::Bounds;

pub(super) mod growth;
pub(super) mod sums;

#[expect(
    dead_code,
    reason = "the alternative domains are selected at compile time"
)]
enum RelationalDomain {
    Octagons,
    Pentagons,
}

const RELATIONAL_DOMAIN: RelationalDomain = RelationalDomain::Pentagons;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Ranges {
    pub builders: Vec<Option<(usize, usize)>>,
    pub terms: Vec<Bounds>,
    pub matched: Vec<Bounds>,
    pub arguments: Vec<Vec<Bounds>>,
    pub parameter_bounds: Vec<Vec<Bounds>>,
    /// An uncalled definition receives unrestricted inputs.
    pub called: Vec<bool>,
    pub result_bounds: Vec<Bounds>,
    pub fields: Vec<Bounds>,
    pub forwarded: Vec<Option<u16>>,
    pub omitted: Vec<Option<super::solve::Check>>,
}

pub(super) fn analyze(
    program: &Program,
    recognised: &super::facts::Recognised,
    assumed: &Assumed,
) -> Ranges {
    let mut numeric = numeric(program, recognised, assumed, true);
    if assumed.word.is_some_and(|bits| bits >= 32) {
        numeric.growth = growth::infer(program, &numeric);
        numeric.reductions = sums::recognize(program, &numeric);
    }
    let mut ranges = mapped(program, numeric_ranges(&numeric));
    ranges.builders = numeric
        .returned_lengths
        .iter()
        .map(super::returned_lengths::Lengths::builder)
        .collect();
    ranges
}

fn numeric_ranges(numeric: &super::numeric::Numeric) -> Solution {
    match RELATIONAL_DOMAIN {
        RelationalDomain::Octagons => solve::<Octagon>(numeric),
        RelationalDomain::Pentagons => solve::<Differences<true, true>>(numeric),
    }
}

/// Decide guards using intervals alone. Only the final program needs
/// relational proofs and the rest of the lowering facts.
pub(super) fn for_inlining(
    program: &Program,
    recognised: &super::facts::Recognised,
    assumed: &Assumed,
    callers: &[usize],
) -> super::solve::CallBounds {
    let numeric = super::numeric::extract(program, recognised, assumed);
    super::solve::solve_calls::<Intervals<true, true>>(&numeric, callers)
}

pub(super) fn fields(
    program: &Program,
    recognised: &super::facts::Recognised,
    assumed: &Assumed,
) -> Vec<Bounds> {
    // Layout splitting can separate a list from the accumulator in its
    // append routine. Use numeric element bounds only after that choice.
    let numeric = numeric(program, recognised, assumed, false);
    let solved = match RELATIONAL_DOMAIN {
        RelationalDomain::Octagons => solve_fields::<Intervals>(&numeric),
        RelationalDomain::Pentagons => solve_fields::<Intervals<true, true>>(&numeric),
    };
    field_bounds(program, solved)
}

fn numeric(
    program: &Program,
    recognised: &super::facts::Recognised,
    assumed: &Assumed,
    numbers: bool,
) -> super::numeric::Numeric {
    let mut numeric = super::numeric::extract(program, recognised, assumed);
    if !matches!(RELATIONAL_DOMAIN, RelationalDomain::Octagons) {
        numeric.limit_sequences(program);
        numeric.read_external_records(program, assumed);
        numeric.slices = super::pieces::analyze(program, &|id| recognised.sequences[id.index()]);
        // The 16-bit emitter spent more cycles on the additional conversions.
        numeric.text_lengths = assumed.word.is_none_or(|word| word >= 32);
        if numeric.text_lengths {
            numeric.returned_lengths =
                super::returned_lengths::infer(program, &numeric.slices, recognised);
            numeric.list_elements = super::list_elements::ListElements::new(program, numbers);
            if numbers {
                numeric.all_below = super::ascii::all_below(program, &recognised.operations);
            }
        }
    }
    numeric
}

/// An unvisited term has unrestricted bounds when exported to lowering.
fn mapped(program: &Program, solution: Solution) -> Ranges {
    let known = |bounds: Vec<Bounds>| {
        bounds
            .into_iter()
            .map(|bounds| anything(Some(bounds)))
            .collect()
    };
    let parameters = solution.parameter_bounds;
    let called = parameters.iter().map(Option::is_some).collect();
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
        terms: known(solution.terms),
        matched: known(solution.matched),
        arguments: solution.arguments.into_iter().map(known).collect(),
        parameter_bounds,
        called,
        result_bounds: solution.result_bounds.into_iter().map(anything).collect(),
        fields: field_bounds(program, solution.slots),
        forwarded: solution.forwarded,
        omitted: solution.omitted,
    }
}

fn field_bounds(program: &Program, slots: Vec<Option<Bounds>>) -> Vec<Bounds> {
    let mut fields: Vec<_> = slots.into_iter().map(anything).collect();
    // The spine's remaining length comes from the count, so it needs no
    // separate field bound.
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

/// An unseen result is the solver's bottom value. Lowering needs an
/// unrestricted bound for an unvisited term.
const fn anything(bounds: Option<Bounds>) -> Bounds {
    match bounds {
        Some(bounds) if !bounds.is_nothing() => bounds,
        _ => Bounds::ANY,
    }
}

/// External bounds apply to one target analysis and never modify the program.
#[derive(Clone, Debug, Default)]
pub(crate) struct Assumed {
    /// Routine bounds are indexed by routine name through the declaration.
    pub routines: Vec<super::RoutineBounds>,
    pub length: Option<Bounds>,
    /// A target can bound forwarded lengths to retain headroom for arithmetic
    /// in a word.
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
