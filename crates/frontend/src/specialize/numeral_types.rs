//! Find the types of the numerals that only inferred bounds mention.
//!
//! In `f(x) -> x.map(|_| 1).sum()` the numeral's type may come from `x`, from
//! its `map` or from the result, so checking leaves it generic. A numeral is
//! always one of a few known types. At a specialization it has the only one of
//! them that its bounds allow or, once nothing more can be determined, its
//! default.
//!
//! All defaults are taken at once, so the order of the bounds cannot matter.
//! If a bound does not hold then, the numeral stays undetermined.

use super::members::{Undischarged, equate_implementation};
use super::{
    Defect, Equations, InferredBound, InferredScheme, NumeralOperation, SchemeInstance,
    Specializer, Symbol, Ty, Type, View, h,
};
use crate::check::Reach;
use rustc_hash::FxHashSet as HashSet;

/// The bounds of implementations can require each other without end.
const MAX_MET_BOUNDS: usize = 1000;

impl Specializer<'_> {
    /// Solve `bounds`, of which `undetermined` cannot be met without choosing a
    /// numeral's type.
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

    fn apply(&self, bound: &InferredBound, equations: &mut Equations) -> Result<Applied, Defect> {
        let owner = equations.resolve(bound.owner);
        let View::Function(_, result) = bound.ty.view() else {
            return Ok(Applied::Agrees(Vec::new()));
        };
        let agrees = match self.known_member(owner, bound)? {
            KnownMember::Undetermined => return Ok(Applied::Undetermined),
            KnownMember::Missing => false,
            KnownMember::Field(field) => equations.equate(result, field),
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
                    return Ok(Applied::Agrees(required.collect()));
                }
                false
            }
        };
        Ok(if agrees {
            Applied::Agrees(Vec::new())
        } else {
            Applied::Contradicts
        })
    }

    /// The member `bound` requires of `owner`, whose arguments may be unknown.
    fn known_member(&self, owner: Ty, bound: &InferredBound) -> Result<KnownMember<'_>, Defect> {
        let structural = |is_structural| {
            if is_structural {
                KnownMember::Structural
            } else {
                KnownMember::Missing
            }
        };
        // A bare read is met by a field and never by a method.
        let structural = |is_structural| structural(is_structural && bound.reach != Reach::Bare);
        Ok(match owner.view() {
            View::Var(_) | View::Rigid(_) => KnownMember::Undetermined,
            View::Function(..) => KnownMember::Missing,
            View::Tuple(_) => structural(self.is_product_member(bound.member)),
            View::Variants(..) => structural(self.is_row_member(bound.member)),
            View::Record(fields, tail) => {
                let field = fields.iter().find(|(name, _)| *name == bound.member);
                match field.filter(|_| bound.reach == Reach::Bare) {
                    Some((_, field)) => KnownMember::Field(*field),
                    None if tail.is_some() => KnownMember::Undetermined,
                    None => structural(self.is_product_member(bound.member)),
                }
            }
            View::Named(name, arguments)
                if bound.reach == Reach::Bare
                    && let Some(field) = self.wrapped_field(name, bound.member) =>
            {
                let field = match field {
                    WrappedField::Parameter(index) => arguments.get(index).copied(),
                    WrappedField::Built => self
                        .concrete(owner)
                        .map(|owner| self.field_type(owner, bound.member))
                        .transpose()?
                        .flatten()
                        .map(Type::to_checked),
                };
                field.map_or(KnownMember::Undetermined, KnownMember::Field)
            }
            View::Named(..) if bound.reach == Reach::Bare => KnownMember::Missing,
            View::Named(name, _) => self
                .members
                .get(&(name, bound.member))
                .and_then(|target| self.definitions.get(target))
                .map_or(KnownMember::Missing, |method| {
                    KnownMember::Method(&method.scheme)
                }),
        })
    }

    fn wrapped_field(&self, owner: Symbol, field: Symbol) -> Option<WrappedField> {
        let data = self.data.get(&owner)?;
        let h::Type::Record(fields, _) = &data.wrapper.as_ref()?.field else {
            return None;
        };
        let (_, ty) = fields.iter().find(|(name, _)| *name == field)?;
        let parameter = data
            .parameters
            .iter()
            .position(|parameter| *ty == h::Type::Variable(*parameter));
        Some(parameter.map_or(WrappedField::Built, WrappedField::Parameter))
    }

    /// The types `bound`'s owner can have if a numeral requires it, the
    /// default first. A negation adds nothing to the bound it stands beside.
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
    /// The implementation has bounds of its own.
    Agrees(Vec<InferredBound>),
    Contradicts,
    Undetermined,
}

enum WrappedField {
    /// The type argument at this index.
    Parameter(usize),
    Built,
}

enum KnownMember<'a> {
    Field(Ty),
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
    /// The implementation's own specialization must determine its types.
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
            let choices = self.choices()?;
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
        let required = match self.specializer.apply(bound, &mut self.equations)? {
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

    /// The types that the bounds determine, or every default if they
    /// determine none.
    fn choices(&mut self) -> Result<Vec<Choice>, Defect> {
        let mut determined = Vec::new();
        let mut defaults = Vec::new();
        for (numeral, types) in self.numerals() {
            let mut fitting = Vec::new();
            for &ty in &types {
                if self.fits(numeral, ty)? {
                    fitting.push(ty);
                }
            }
            if let [ty] = *fitting {
                determined.push(Choice { numeral, ty });
            }
            defaults.extend(types.first().map(|&ty| Choice { numeral, ty }));
        }
        Ok(if determined.is_empty() {
            defaults
        } else {
            determined
        })
    }

    /// Each undetermined numeral with the types it can have.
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

    /// Whether every bound on `numeral` allows `ty`.
    fn fits(&mut self, numeral: Ty, ty: Ty) -> Result<bool, Defect> {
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
            for bound in bounds {
                if matches!(specializer.apply(bound, trial)?, Applied::Contradicts) {
                    return Ok(false);
                }
            }
            Ok(true)
        })
    }
}
