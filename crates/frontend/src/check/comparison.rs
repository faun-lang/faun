//! Reject a comparison with a tag that the other side cannot have.
//!
//! `status(n) == Dnoe` is as certain as `status(n) is Dnoe`, so a tag written
//! on one side follows the rule for a pattern's. Two rows that only share no
//! tag may still be compared, as two results that are both `Ok` are equal
//! whatever their errors are.

use super::{Checker, ModuleId, PassError, Symbol, Ty, View, h};

#[derive(Clone, Copy)]
pub(super) struct Compared<'e> {
    pub(super) expression: &'e h::Expr,
    pub(super) ty: Ty,
}

struct WrittenWord<'e> {
    spelling: Symbol,
    constructors: &'e [Symbol],
    fields: &'e [h::Expr],
}

impl<'e> WrittenWord<'e> {
    fn of(expression: &'e h::Expr) -> Option<Self> {
        let (head, fields) = match &expression.kind {
            h::ExprKind::Call(head, fields) => (&head.kind, fields.as_slice()),
            kind => (kind, &[][..]),
        };
        let (spelling, constructors) = match head {
            h::ExprKind::Tag(label) => (*label, &[][..]),
            h::ExprKind::Dual(dual) => (dual.spelling, dual.candidates.as_slice()),
            h::ExprKind::Constructor(name) => (*name, std::slice::from_ref(name)),
            _ => return None,
        };
        Some(Self {
            spelling,
            constructors,
            fields,
        })
    }
}

impl Checker<'_> {
    pub(super) fn check_comparison(
        &mut self,
        module: ModuleId,
        left: Compared<'_>,
        right: Compared<'_>,
    ) -> Result<(), PassError> {
        self.check_written(module, left.expression, right.ty)?;
        self.check_written(module, right.expression, left.ty)
    }

    /// Check the tags written in `expression` against the other side's type.
    fn check_written(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        other: Ty,
    ) -> Result<(), PassError> {
        let other = self.env.infer.resolve(other);
        let parts = match (&expression.kind, other.view()) {
            (h::ExprKind::Tuple(members), View::Tuple(types)) => pair(members, types),
            (h::ExprKind::List(elements, _), View::Named(list, &[element]))
                if list == self.prelude.list =>
            {
                elements.iter().map(|written| (written, element)).collect()
            }
            (h::ExprKind::Record(fields), View::Record(types, _)) => fields
                .iter()
                .filter_map(|(name, written)| {
                    let (_, ty) = types.iter().find(|(found, _)| found == name)?;
                    Some((written, *ty))
                })
                .collect(),
            _ => match WrittenWord::of(expression) {
                Some(word) => self.fields_compared(module, expression, &word, other)?,
                None => return Ok(()),
            },
        };
        parts
            .into_iter()
            .try_for_each(|(written, ty)| self.check_written(module, written, ty))
    }

    fn fields_compared<'e>(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        word: &WrittenWord<'e>,
        other: Ty,
    ) -> Result<Vec<(&'e h::Expr, Ty)>, PassError> {
        match other.view() {
            View::Variants(tags, _) => {
                if let Some(reason) = self.impossible_tag(word.spelling, other) {
                    let span = expression.span;
                    return Err(self.mismatch(module, span, &other, &other, &reason));
                }
                let tag = tags.iter().find(|(label, _)| *label == word.spelling);
                Ok(tag.map_or_else(Vec::new, |(_, types)| pair(word.fields, types)))
            }
            View::Named(owner, _) => Ok(self
                .constructor_fields(owner, word.constructors, other)
                .map_or_else(Vec::new, |types| pair(word.fields, types))),
            _ => Ok(Vec::new()),
        }
    }

    /// The types of the fields in a value of `ty` that one of `constructors`
    /// builds.
    fn constructor_fields(
        &mut self,
        owner: Symbol,
        constructors: &[Symbol],
        ty: Ty,
    ) -> Option<&'static [Ty]> {
        let constructor = constructors
            .iter()
            .find(|constructor| self.constructor_owner(**constructor) == Some(owner))?;
        let scheme = self.env.constructors.get(constructor)?.clone();
        let View::Function(fields, built) = self.env.infer.instantiate(&scheme).view() else {
            return None;
        };
        self.env.infer.unify(built, ty).ok()?;
        Some(fields)
    }
}

fn pair<'e>(written: &'e [h::Expr], types: &[Ty]) -> Vec<(&'e h::Expr, Ty)> {
    written.iter().zip(types.iter().copied()).collect()
}
