//! Infer conservative numeric ranges for lowering.
//!
//! Ranges describe values independently of word size. Lowering uses them to
//! choose storage. See notes/machine/ranges.md.

use super::ExternalValueBounds;
use super::model::{CtorId, FnId, TypeId};
use super::octagon::Octagon;
use super::program::Program;
use super::solve::{Solution, solve};
use super::{Shape, shape};
use crate::Bounds;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Ranges {
    pub terms: Vec<Bounds>,
    pub matched: Vec<Bounds>,
    pub arguments: Vec<Vec<Bounds>>,
    pub parameter_bounds: Vec<Vec<Bounds>>,
    /// An uncalled definition receives unrestricted inputs.
    pub called: Vec<bool>,
    pub result_bounds: Vec<Bounds>,
    pub fields: Vec<Bounds>,
}

pub(super) fn analyze(
    program: &Program,
    recognised: &super::facts::Recognised,
    assumed: &Assumed,
) -> Ranges {
    let numeric = super::numeric::extract(program, recognised, assumed);
    mapped(program, solve::<Octagon>(&numeric))
}

pub(super) fn fields(
    program: &Program,
    recognised: &super::facts::Recognised,
    assumed: &Assumed,
) -> Vec<Bounds> {
    let numeric = super::numeric::extract(program, recognised, assumed);
    let solved = solve::<super::octagon::Intervals>(&numeric);
    mapped(program, solved).fields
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
    let mut fields: Vec<_> = solution.slots.into_iter().map(anything).collect();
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
    Ranges {
        terms: known(solution.terms),
        matched: known(solution.matched),
        arguments: solution.arguments.into_iter().map(known).collect(),
        parameter_bounds,
        called,
        result_bounds: solution.result_bounds.into_iter().map(anything).collect(),
        fields,
    }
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
    pub entry: Vec<ExternalValueBounds>,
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

    pub(super) fn entry_parameter(&self, at: usize) -> &ExternalValueBounds {
        self.entry.get(at).unwrap_or(&ExternalValueBounds::Anything)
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
