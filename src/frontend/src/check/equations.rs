//! Type equations solved after checking, for a specialization's bounds.

use rustc_hash::FxHashMap as HashMap;

use super::ty::{Ty, TypeVariable, View};
use super::unify::{Infer, replaced};

/// Equations among the variables of one definition's types.
///
/// Rows are joined as checking joins them, so a row spread over several
/// positions has the tags of all of them.
#[derive(Default)]
pub(crate) struct Equations {
    infer: Infer,
    variables: HashMap<TypeVariable, Ty>,
}

/// One use of another definition, whose variables are new each time.
#[derive(Default)]
pub(crate) struct Instance(HashMap<TypeVariable, Ty>);

impl Equations {
    /// Read a type of the definition, whose variables mean the same each time.
    pub(crate) fn own(&mut self, ty: Ty) -> Ty {
        open(&mut self.infer, &mut self.variables, ty)
    }

    /// Read a type of the definition that `instance` uses.
    pub(crate) fn instantiate(&mut self, instance: &mut Instance, ty: Ty) -> Ty {
        open(&mut self.infer, &mut instance.0, ty)
    }

    /// Run a trial and undo its equations.
    pub(crate) fn probe<T>(&mut self, trial: impl FnOnce(&mut Self) -> T) -> T {
        let variables = self.variables.clone();
        let mut infer = std::mem::take(&mut self.infer);
        let result = infer.probe(|probed| {
            std::mem::swap(probed, &mut self.infer);
            let result = trial(self);
            std::mem::swap(probed, &mut self.infer);
            result
        });
        self.infer = infer;
        self.variables = variables;
        result
    }

    /// Equate two types, or the parts of them that agree. A bound's row may be
    /// wider than its implementation's, which says nothing of their other
    /// parts.
    pub(crate) fn equate(&mut self, left: Ty, right: Ty) -> bool {
        let (left, right) = (self.infer.resolve(left), self.infer.resolve(right));
        match (left.view(), right.view()) {
            (View::Named(a, lefts), View::Named(b, rights))
                if a == b && lefts.len() == rights.len() =>
            {
                self.equate_all(lefts, rights)
            }
            (View::Tuple(lefts), View::Tuple(rights)) if lefts.len() == rights.len() => {
                self.equate_all(lefts, rights)
            }
            (View::Function(lefts, result), View::Function(rights, other))
                if lefts.len() == rights.len() =>
            {
                let parameters = self.equate_all(lefts, rights);
                self.equate(result, other) && parameters
            }
            // A failed unification may have bound some variables.
            _ => {
                self.infer.probe(|trial| trial.unify(left, right).is_ok())
                    && self.infer.unify(left, right).is_ok()
            }
        }
    }

    fn equate_all(&mut self, lefts: &[Ty], rights: &[Ty]) -> bool {
        lefts
            .iter()
            .zip(rights)
            .fold(true, |agreed, (&left, &right)| {
                self.equate(left, right) && agreed
            })
    }

    pub(crate) fn resolve(&self, ty: Ty) -> Ty {
        self.infer.resolve(ty)
    }

    /// The definition's variables read so far, with what each is.
    pub(crate) fn solutions(&self) -> impl Iterator<Item = (TypeVariable, Ty)> {
        self.variables
            .iter()
            .map(|(variable, ty)| (*variable, self.infer.resolve(*ty)))
    }
}

fn open(infer: &mut Infer, variables: &mut HashMap<TypeVariable, Ty>, ty: Ty) -> Ty {
    let mut found = Vec::new();
    collect(ty, &mut found);
    for variable in found {
        variables.entry(variable).or_insert_with(|| infer.fresh());
    }
    replaced(ty, &|leaf| variables.get(&leaf.as_variable()?).copied())
}

fn collect(ty: Ty, found: &mut Vec<TypeVariable>) {
    if !ty.has_variables() {
        return;
    }
    found.extend(ty.as_variable());
    for part in ty.parts() {
        collect(part, found);
    }
}
