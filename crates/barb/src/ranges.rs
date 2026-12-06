//! What a number can be, worked out from what a program does with it.
//!
//! A type says a value is a number and nothing about which numbers, so
//! deciding how wide to hold one is deciding what it could be. That is a
//! question about terms, not about storage: `Succ` is one more than what it
//! wraps, a match on `Zero` says which argument is nought in which arm, and
//! a call answers whatever the name it calls does. None of it needs a word
//! size, which is why it is worked out here and read below.
//!
//! It is worked out in three stages (`notes/machine/ranges.md`). Each
//! definition is read once into a numeric program ([`super::numeric`]),
//! which keeps only what bears on numbers, and each statement the Barb term
//! it came from. A solver ([`super::solve`]) works out every value of it,
//! with intervals and, where values are related, an octagon besides. And
//! what it found is mapped back here to the terms, definitions and fields
//! the tier below reads, as [`Ranges`].
//!
//! What comes out is per term, since that is what the tier deciding
//! representation walks: every term has an answer, so how wide to hold what
//! it answers is a question with one. A term walked more than once -- an
//! arm reached at two widths, a definition gone round again -- holds what
//! it held at any of them.
//!
//! A field is held the same way: every value built into one field of one
//! constructor, anywhere, is what reading that field back can answer. That
//! is what lets a number inside a product be held as narrowly as a number
//! outside one. A value no walk sees built -- handed in at the entry, or
//! answered by something outside -- could hold anything in any field it
//! reaches.
//!
//! Nothing here is exact. A bound too wide costs a wider number and never a
//! wrong one, so where the walk cannot say -- a definition that counts up
//! without a last step, an argument from outside -- it says so and the
//! tiers below hold what they must.

use super::ExternalValueBounds;
use super::model::{CtorId, FnId, TypeId};
use super::octagon::Octagon;
use super::program::Program;
use super::solve::{Solution, solve};
use super::{Shape, shape};
use crate::Bounds;

/// Final conservative ranges consumed by lowering.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Ranges {
    /// What each term answers, by the term.
    pub terms: Vec<Bounds>,
    pub matched: Vec<Bounds>,
    pub arguments: Vec<Vec<Bounds>>,
    /// What each definition is handed, by definition.
    pub parameter_bounds: Vec<Vec<Bounds>>,
    /// Whether anything calls each definition, by definition: one nothing
    /// calls is handed nothing, and what it reads is said to be anything.
    pub called: Vec<bool>,
    /// And what each answers.
    pub result_bounds: Vec<Bounds>,
    /// What each constructor field holds, by its place in the field pool.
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

/// What every constructor's fields can hold, worked out with intervals
/// alone: quicker than [`analyze`], and as much as a question about how
/// wide what a field holds needs.
pub(super) fn fields(
    program: &Program,
    recognised: &super::facts::Recognised,
    assumed: &Assumed,
) -> Vec<Bounds> {
    let numeric = super::numeric::extract(program, recognised, assumed);
    let solved = solve::<super::octagon::Intervals>(&numeric);
    mapped(program, solved).fields
}

/// What the solver found, as the tier below reads it. A term nothing
/// reached is a term nothing knows, and so is a parameter nothing was ever
/// handed.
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
    // A spine's rest is read as a step of its count, not as what was built
    // there, so nothing is said of that field.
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

/// What nothing known comes out as. The walk starts at nothing so that one
/// name's ignorance does not spread to every name that calls it; what comes
/// out is read by a tier that has to hold something, and nothing known
/// there means anything at all.
const fn anything(bounds: Option<Bounds>) -> Bounds {
    match bounds {
        Some(bounds) if !bounds.is_nothing() => bounds,
        _ => Bounds::ANY,
    }
}

/// What the tier lowering a program assumes of values that come from
/// outside it: what its routines answer and what its target hands the entry.
///
/// Barb works out what the program itself says and nothing about any
/// target; these are asked of an analysis by the tier that knows the target,
/// and what comes out belongs to that tier, never to the program.
#[derive(Clone, Debug, Default)]
pub(crate) struct Assumed {
    /// What each routine a declaration with no body reaches answers, by the
    /// routine's name.
    pub routines: Vec<super::RoutineBounds>,
    /// What the entry is handed, by parameter.
    pub entry: Vec<ExternalValueBounds>,
    /// What any sequence's length can be, where anything says.
    pub length: Option<Bounds>,
    /// What a number handed on as a list's length can be, where a target
    /// says: see [`super::split::AS_LENGTH`]. A target says it only where
    /// what is worked out of a length still fits a word with room to spare;
    /// where a length is nearly a word, a product of one is wider than a
    /// word, and worked out a word at a time rather than as a natural.
    pub forwarded_length_bound: Option<Bounds>,
    /// How many bits a target's word holds, where a target says: a list's
    /// number wider than a word is held as a natural would be, so a list
    /// of such numbers is held as one of naturals is.
    pub word: Option<u16>,
}

pub(super) struct ExternalResult<'a> {
    pub(super) bounds: &'a ExternalValueBounds,
    pub(super) name: &'a str,
}

impl Assumed {
    /// What a call of `id`, a declaration with no body, answers: what is
    /// said of the routine it reaches, and anything where nothing is.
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

    /// What the entry's parameter `at` is handed.
    pub(super) fn entry_parameter(&self, at: usize) -> &ExternalValueBounds {
        self.entry.get(at).unwrap_or(&ExternalValueBounds::Anything)
    }
}

/// How many field places the program declares, end to end.
pub(super) fn field_slots(program: &Program) -> usize {
    (0..program.types().len())
        .flat_map(|ty| program.ctors(TypeId::at(ty)))
        .map(|ctor| ctor.fields.range().end)
        .max()
        .unwrap_or(0)
}

/// The place one field of one constructor has in the field pool.
pub(super) fn slot(program: &Program, ctor: CtorId, at: usize) -> usize {
    program.ctor(ctor).fields.range().start + at
}
