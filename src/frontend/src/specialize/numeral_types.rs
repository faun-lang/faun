//! Finds the types of the numerals that only inferred bounds mention.
//!
//! In `f(x) -> x.map(|_| 1).sum()`, the type of `1` may come from `x`, from its
//! `map` or from the result, so checking leaves it generic. A numeral can only
//! have one of a few known types. If the bounds at a specialization allow only
//! one of them, the numeral has that type. Once nothing more can be determined,
//! it has its default.
//!
//! All defaults are chosen together, so the order of the bounds can't matter.
//! If a bound doesn't hold with the defaults, the numeral stays undetermined.

use super::members::{Undischarged, equate_implementation};
use super::{
    Equations, InferredBound, InferredScheme, NumeralOperation, SchemeInstance, Specializer,
    Symbol, Ty, View,
};
use rustc_hash::FxHashSet as HashSet;

/// A limit, because the bounds of implementations can require each other
/// without end.
const MAX_MET_BOUNDS: usize = 1000;

impl Specializer<'_> {
    /// Solves `bounds`. One of them, `undetermined`, can't be met until the
    /// type of a numeral is chosen, and is the one reported if that fails.
    pub(super) fn solve_numerals<'b>(
        &self,
        bounds: &'b [InferredBound],
        undetermined: &'b InferredBound,
        mut equations: Equations,
    ) -> Result<Equations, Undischarged<'b>> {
        if bounds.iter().all(|bound| bound.numeral.is_none()) {
            return Err(Undischarged::Undetermined(undetermined));
        }
        let unmet = bounds
            .iter()
            .map(|bound| Requirement {
                bound: InferredBound {
                    owner: equations.own(bound.owner),
                    ty: equations.own(bound.ty),
                    ..bound.clone()
                },
                source: RequirementSource::Definition(bound),
            })
            .collect();
        let solver = Solver {
            specializer: self,
            undetermined,
            equations,
            unmet,
            met: HashSet::default(),
        };
        solver.solve()
    }

    fn apply(&self, bound: &InferredBound, equations: &mut Equations) -> Applied {
        let owner = equations.resolve(bound.owner);
        let View::Function(_, result) = bound.ty.view() else {
            return Applied::Agrees(Vec::new());
        };
        let agrees = match self.known_member(owner, bound) {
            KnownMember::Undetermined => return Applied::Undetermined,
            KnownMember::Missing => false,
            KnownMember::Structural => {
                let structural = self.structural_type(bound.member, owner, result);
                equations.equate(bound.ty, structural)
            }
            KnownMember::Method(scheme) => {
                let mut instance = SchemeInstance::default();
                let implementation = equations.instantiate(&mut instance, scheme.ty);
                if equate_implementation(bound, implementation, equations) {
                    let required = scheme.bounds.iter().map(|bound| InferredBound {
                        owner: equations.instantiate(&mut instance, bound.owner),
                        ty: equations.instantiate(&mut instance, bound.ty),
                        ..bound.clone()
                    });
                    return Applied::Agrees(required.collect());
                }
                false
            }
        };
        if agrees {
            Applied::Agrees(Vec::new())
        } else {
            Applied::Contradicts
        }
    }

    /// Returns the member that `bound` requires of `owner`. The type arguments
    /// of `owner` may be unknown.
    fn known_member(&self, owner: Ty, bound: &InferredBound) -> KnownMember<'_> {
        let structural = |is_structural| {
            if is_structural {
                KnownMember::Structural
            } else {
                KnownMember::Missing
            }
        };
        match owner.view() {
            // An open record can have more fields, which the caller chooses.
            View::Var(_) | View::Rigid(_) | View::Record(_, Some(_)) => KnownMember::Undetermined,
            View::Function(..) => KnownMember::Missing,
            View::Tuple(_) | View::Record(_, None) => {
                structural(self.is_product_member(bound.member))
            }
            View::Variants(..) => structural(self.is_row_member(bound.member)),
            View::Named(name, _) => self
                .members
                .get(&(name, bound.member))
                .and_then(|target| self.definitions.get(target))
                .map_or(KnownMember::Missing, |method| {
                    KnownMember::Method(&method.scheme)
                }),
        }
    }

    /// Returns the types that the owner of `bound` can have if a numeral
    /// requires the bound. The default comes first.
    ///
    /// A negation returns `None`, because its numeral has another bound that
    /// gives the types.
    fn numeral_types(&self, bound: &InferredBound) -> Option<Vec<Ty>> {
        let named = |name| Ty::named(name, Vec::new());
        let prelude = self.prelude;
        match bound.numeral? {
            NumeralOperation::Negation => None,
            NumeralOperation::Decimal => {
                let floats = prelude.floats.iter();
                Some(floats.map(|float| named(float.ty)).collect())
            }
            NumeralOperation::Natural => {
                let words = prelude.words.iter().map(|word| word.ty);
                let integers = [prelude.nat, prelude.int].into_iter().chain(words);
                Some(integers.map(named).collect())
            }
        }
    }
}

enum Applied {
    /// The bounds that the implementation requires in turn.
    Agrees(Vec<InferredBound>),
    Contradicts,
    Undetermined,
}

enum KnownMember<'a> {
    Structural,
    Method(&'a InferredScheme),
    Missing,
    Undetermined,
}

struct Requirement<'b> {
    bound: InferredBound,
    source: RequirementSource<'b>,
}

#[derive(Clone, Copy)]
enum RequirementSource<'b> {
    Definition(&'b InferredBound),
    /// A bound that an implementation requires. The implementation's own
    /// specialization determines any types that are left.
    Implementation,
}

#[derive(PartialEq, Eq, Hash)]
struct MetBound {
    owner: Ty,
    member: Symbol,
    ty: Ty,
}

struct Choice {
    numeral: Ty,
    ty: Ty,
}

struct Solver<'s, 'a, 'b> {
    specializer: &'s Specializer<'a>,
    undetermined: &'b InferredBound,
    equations: Equations,
    unmet: Vec<Requirement<'b>>,
    met: HashSet<MetBound>,
}

impl<'b> Solver<'_, '_, 'b> {
    fn solve(mut self) -> Result<Equations, Undischarged<'b>> {
        loop {
            self.meet_known()?;
            let choices = self.choices();
            if choices.is_empty() {
                break;
            }
            for Choice { numeral, ty } in choices {
                self.equations.equate(numeral, ty);
            }
        }
        let undetermined = self.unmet.iter().find_map(|unmet| match unmet.source {
            RequirementSource::Definition(bound) => Some(bound),
            RequirementSource::Implementation => None,
        });
        match undetermined {
            Some(bound) => Err(Undischarged::Undetermined(bound)),
            None => Ok(self.equations),
        }
    }

    fn meet_known(&mut self) -> Result<(), Undischarged<'b>> {
        let mut progress = true;
        while progress {
            progress = false;
            for requirement in std::mem::take(&mut self.unmet) {
                if self.meet(&requirement.bound)? {
                    progress = true;
                } else {
                    self.unmet.push(requirement);
                }
            }
        }
        Ok(())
    }

    fn meet(&mut self, bound: &InferredBound) -> Result<bool, Undischarged<'b>> {
        let met = MetBound {
            owner: self.equations.resolve(bound.owner),
            member: bound.member,
            ty: self.equations.resolve(bound.ty),
        };
        if self.met.contains(&met) {
            return Ok(true);
        }
        let required = match self.specializer.apply(bound, &mut self.equations) {
            Applied::Undetermined => return Ok(false),
            Applied::Agrees(required) if self.met.len() < MAX_MET_BOUNDS => required,
            Applied::Agrees(_) | Applied::Contradicts => {
                return Err(Undischarged::Undetermined(self.undetermined));
            }
        };
        self.met.insert(met);
        self.unmet
            .extend(required.into_iter().map(|bound| Requirement {
                bound,
                source: RequirementSource::Implementation,
            }));
        Ok(true)
    }

    /// Returns the types that the bounds determine. If they determine none,
    /// returns the default of every numeral.
    fn choices(&mut self) -> Vec<Choice> {
        let mut determined = Vec::new();
        let mut defaults = Vec::new();
        for (numeral, types) in self.numerals() {
            let mut fitting = Vec::new();
            for &ty in &types {
                if self.fits(numeral, ty) {
                    fitting.push(ty);
                }
            }
            if let [ty] = *fitting {
                determined.push(Choice { numeral, ty });
            }
            defaults.extend(types.first().map(|&ty| Choice { numeral, ty }));
        }
        if determined.is_empty() {
            defaults
        } else {
            determined
        }
    }

    /// Returns each undetermined numeral with the types it can have.
    fn numerals(&self) -> Vec<(Ty, Vec<Ty>)> {
        let mut numerals: Vec<(Ty, Vec<Ty>)> = Vec::new();
        for Requirement { bound, .. } in &self.unmet {
            let owner = self.equations.resolve(bound.owner);
            if !matches!(owner.view(), View::Var(_))
                || numerals.iter().any(|(numeral, _)| *numeral == owner)
            {
                continue;
            }
            let types = self.specializer.numeral_types(bound);
            numerals.extend(types.map(|types| (owner, types)));
        }
        numerals
    }

    /// Returns whether every bound on `numeral` allows `ty`.
    fn fits(&mut self, numeral: Ty, ty: Ty) -> bool {
        let Self {
            specializer,
            equations,
            unmet,
            ..
        } = self;
        let bounds: Vec<_> = unmet
            .iter()
            .map(|requirement| &requirement.bound)
            .filter(|bound| equations.resolve(bound.owner) == numeral)
            .collect();
        equations.probe(|trial| {
            trial.equate(numeral, ty);
            bounds
                .into_iter()
                .all(|bound| !matches!(specializer.apply(bound, trial), Applied::Contradicts))
        })
    }
}
