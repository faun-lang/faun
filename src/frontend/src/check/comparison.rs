//! Rejects a comparison with a tag that the other side can't have.
//!
//! `status(n) == Dnoe` is as certain to be a mistake as `status(n) is Dnoe`, so
//! a tag written on one side follows the rule for a tag in a pattern.
//!
//! The rows of the two sides may have no tag in common. For example, two
//! results that are both `Ok` are equal whatever their errors are. Two written
//! tags may also be compared, as in `Bad == Worse(n)`. The row of a written tag
//! has only that tag, and doesn't show what the value can be.

use super::{Checker, ModuleId, PassError, Symbol, Ty, View, h};

#[derive(Clone, Copy)]
pub(super) struct Compared<'e> {
    pub(super) expression: &'e h::Expr,
    pub(super) ty: Ty,
}

struct WrittenWord<'e> {
    spelling: Symbol,
    constructor: Option<Symbol>,
    fields: &'e [h::Expr],
}

impl<'e> WrittenWord<'e> {
    fn of(expression: &'e h::Expr) -> Option<Self> {
        let (head, fields) = match &expression.kind {
            h::ExprKind::Call(head, fields) => (&head.kind, fields.as_slice()),
            kind => (kind, &[][..]),
        };
        let (spelling, constructor) = match head {
            h::ExprKind::Tag(label) => (*label, None),
            h::ExprKind::Constructor(name) => (*name, Some(*name)),
            _ => return None,
        };
        Some(Self {
            spelling,
            constructor,
            fields,
        })
    }
}

/// The other side of a comparison.
#[derive(Clone, Copy)]
struct Other<'e> {
    /// `None` inside a value that isn't written out.
    expression: Option<&'e h::Expr>,
    ty: Ty,
}

impl<'e> From<Compared<'e>> for Other<'e> {
    fn from(Compared { expression, ty }: Compared<'e>) -> Self {
        Self {
            expression: Some(expression),
            ty,
        }
    }
}

/// A written part and what it is compared with.
type Pair<'e> = (&'e h::Expr, Other<'e>);

impl Checker<'_> {
    pub(super) fn check_comparison(
        &mut self,
        module: ModuleId,
        left: Compared<'_>,
        right: Compared<'_>,
    ) -> Result<(), PassError> {
        self.check_written(module, left.expression, right.into())?;
        self.check_written(module, right.expression, left.into())
    }

    /// Checks the tags written in `expression` against the other side's type.
    fn check_written(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        other: Other<'_>,
    ) -> Result<(), PassError> {
        let ty = self.env.infer.resolve(other.ty);
        let other = Other { ty, ..other };
        let pairs = match (&expression.kind, ty.view()) {
            (h::ExprKind::Tuple(members), View::Tuple(types)) => {
                let others = match other.expression.map(|other| &other.kind) {
                    Some(h::ExprKind::Tuple(others)) => others.as_slice(),
                    _ => &[],
                };
                pair(members, others, types)
            }
            (h::ExprKind::List(elements, _), View::Named(list, &[element]))
                if list == self.prelude.list =>
            {
                elements_compared(elements, other, element)
            }
            (h::ExprKind::Record(fields), View::Record(types, _)) => fields
                .iter()
                .filter_map(|(name, written)| {
                    let (_, ty) = types.iter().find(|(found, _)| found == name)?;
                    let expression = match other.expression.map(|other| &other.kind) {
                        Some(h::ExprKind::Record(others)) => others
                            .iter()
                            .find(|(found, _)| found == name)
                            .map(|(_, other)| other),
                        _ => None,
                    };
                    Some((
                        written,
                        Other {
                            expression,
                            ty: *ty,
                        },
                    ))
                })
                .collect(),
            _ => match WrittenWord::of(expression) {
                Some(word) => self.fields_compared(module, expression, &word, other)?,
                None => return Ok(()),
            },
        };
        pairs
            .into_iter()
            .try_for_each(|(written, other)| self.check_written(module, written, other))
    }

    fn fields_compared<'e>(
        &mut self,
        module: ModuleId,
        expression: &h::Expr,
        word: &WrittenWord<'e>,
        other: Other<'e>,
    ) -> Result<Vec<Pair<'e>>, PassError> {
        let written = other.expression.and_then(WrittenWord::of);
        if written
            .as_ref()
            .is_some_and(|other| other.spelling != word.spelling)
        {
            return Ok(Vec::new());
        }
        let types = match other.ty.view() {
            View::Variants(tags, _) => {
                if let Some(reason) = self.impossible_tag(word.spelling, other.ty) {
                    let span = expression.span;
                    return Err(self.mismatch(module, span, &other.ty, &other.ty, &reason));
                }
                let tag = tags.iter().find(|(label, _)| *label == word.spelling);
                tag.map(|(_, types)| &**types)
            }
            View::Named(owner, _) => self.constructor_fields(owner, word.constructor, other.ty),
            _ => None,
        };
        let others = written.map_or(&[][..], |other| other.fields);
        Ok(pair(word.fields, others, types.unwrap_or_default()))
    }

    /// Returns the types of the fields that `constructor` has in a value of
    /// type `ty`, if it is a constructor of `owner`.
    fn constructor_fields(
        &mut self,
        owner: Symbol,
        constructor: Option<Symbol>,
        ty: Ty,
    ) -> Option<&'static [Ty]> {
        let constructor =
            constructor.filter(|found| self.constructor_owner(*found) == Some(owner))?;
        let scheme = self.env.constructors.get(&constructor)?.clone();
        let View::Function(fields, built) = self.env.infer.instantiate(&scheme).view() else {
            return None;
        };
        self.env.infer.unify(built, ty).ok()?;
        Some(fields)
    }
}

/// Pairs the elements of two lists by position. An element past the end of the
/// other list is paired with that list's last one, which most likely shows what
/// an element can be.
fn elements_compared<'e>(elements: &'e [h::Expr], other: Other<'e>, ty: Ty) -> Vec<Pair<'e>> {
    let (others, past_the_end) = match other.expression.map(|other| &other.kind) {
        Some(h::ExprKind::List(others, None)) => (others.as_slice(), others.last()),
        Some(h::ExprKind::List(others, Some(_))) => (others.as_slice(), None),
        _ => (&[][..], None),
    };
    let others = others
        .iter()
        .map(Some)
        .chain(std::iter::repeat(past_the_end));
    let others = others.map(|expression| Other { expression, ty });
    elements.iter().zip(others).collect()
}

/// Pairs each part written on one side with the same part of the other side.
/// `others` has the parts that are written out there too.
fn pair<'e>(written: &'e [h::Expr], others: &'e [h::Expr], types: &[Ty]) -> Vec<Pair<'e>> {
    let others = types.iter().enumerate().map(|(at, &ty)| Other {
        expression: others.get(at),
        ty,
    });
    written.iter().zip(others).collect()
}
