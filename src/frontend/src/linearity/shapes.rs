//! Decides whether a value can still hold a resource after a test.
//!
//! If the test succeeded, the value is one that the pattern matches. If it
//! failed, the value is one that no row matches. In both cases, the value can
//! hold a resource only if some value of that kind does.
//!
//! The check for a failed test is Maranget's usefulness ("Warnings for pattern
//! matching", 2007), which the coverage check uses too. Here the value that no
//! row matches must also hold a resource. The search follows this demand into
//! the fields of each constructor that can hold one.
//!
//! Callers leave out rows with a guard, because the guard may fail. A number, a
//! range or a string never covers every value, so a test of one can't show that
//! a value holds nothing.

use super::Facts;
use crate::Symbol;
use crate::first_order as d;
use crate::specialize::{Pattern, Split, Type, TypeKind};

struct Form {
    constructor: Option<Symbol>,
    fields: Vec<Type>,
}

/// A pattern in the form that this check needs. A list pattern becomes the
/// constructors of the list.
#[derive(Clone, Debug)]
enum Shape {
    /// Matches anything: a wildcard or a binding.
    Any,
    Constructor(Symbol, Vec<Self>),
    /// A record pattern with the fields it names. The other fields can have any
    /// value.
    Record(Vec<(Symbol, Self)>),
    Tuple(Vec<Self>),
    /// Matches some values of its type, but only running the program shows
    /// which. It stands for a number, a range, a string, or the end of a list
    /// whose parts are tested.
    Tested,
}

impl Facts<'_> {
    /// Returns whether some value of `ty` that `pattern` matches holds a
    /// resource.
    pub(super) fn matched_carries(&self, pattern: &Pattern, ty: Type) -> bool {
        self.shape_carries(&self.shape(pattern), ty)
    }

    /// Returns whether some value of `ty` that none of `rows` matches holds a
    /// resource.
    pub(super) fn unmatched_carries<'p>(
        &self,
        rows: impl IntoIterator<Item = &'p Pattern>,
        ty: Type,
    ) -> bool {
        let rows = rows
            .into_iter()
            .map(|pattern| vec![self.shape(pattern)])
            .collect();
        self.escapes(rows, std::slice::from_ref(&ty), Some(0))
    }

    /// Returns whether the argument at `parameter` can hold a resource when
    /// none of `clauses` matches the arguments.
    pub(super) fn passed_over_carries(
        &self,
        clauses: &[d::Clause],
        parameters: &[Type],
        parameter: usize,
    ) -> bool {
        let unguarded = clauses.iter().filter(|clause| clause.guard.is_none());
        let rows = unguarded
            .map(|clause| clause.patterns.iter().map(|each| self.shape(each)))
            .map(Iterator::collect)
            .collect();
        self.escapes(rows, parameters, Some(parameter))
    }

    fn shape(&self, pattern: &Pattern) -> Shape {
        match pattern {
            Pattern::Wild | Pattern::Bind(_) => Shape::Any,
            Pattern::As(_, pattern) => self.shape(pattern),
            Pattern::Constructor(name, fields) => Shape::Constructor(
                *name,
                fields.iter().map(|field| self.shape(field)).collect(),
            ),
            Pattern::Number { .. } | Pattern::Range | Pattern::String | Pattern::Ending => {
                Shape::Tested
            }
            Pattern::List(elements, rest) => self.listed(elements, rest.as_deref()),
            Pattern::Split(split) => self.ending(split),
            Pattern::Record(fields) => Shape::Record(
                fields
                    .iter()
                    .map(|(name, field)| (*name, self.shape(field)))
                    .collect(),
            ),
            Pattern::Product(members) => {
                Shape::Tuple(members.iter().map(|member| self.shape(member)).collect())
            }
        }
    }

    /// Builds the constructors that a list pattern stands for. `[a, b]` is a
    /// `Cons` in a `Cons`, ending in `Nil`.
    fn listed(&self, elements: &[Pattern], rest: Option<&Pattern>) -> Shape {
        let tail = rest.map_or_else(
            || Shape::Constructor(self.list_nil, Vec::new()),
            |rest| self.shape(rest),
        );
        elements.iter().rev().fold(tail, |tail, element| {
            Shape::Constructor(self.list_cons, vec![self.shape(element), tail])
        })
    }

    /// Converts a pattern for the end of a list, such as `[*front, last]`. If
    /// it tests none of its parts, it matches every list with at least as many
    /// elements as it names.
    fn ending(&self, split: &Split) -> Shape {
        let front = self.shape(&split.front);
        let last: Vec<Shape> = split.last.iter().map(|each| self.shape(each)).collect();
        if !matches!(front, Shape::Any) || !last.iter().all(|each| matches!(each, Shape::Any)) {
            return Shape::Tested;
        }
        last.iter().fold(Shape::Any, |tail, _| {
            Shape::Constructor(self.list_cons, vec![Shape::Any, tail])
        })
    }

    /// Returns whether some value of `ty` that `shape` matches holds a
    /// resource.
    fn shape_carries(&self, shape: &Shape, ty: Type) -> bool {
        match (shape, ty.kind()) {
            (Shape::Constructor(name, shapes), _) if !self.is_resource(ty) => {
                self.fields(*name, ty).map_or_else(
                    || self.carries(ty),
                    |fields| {
                        shapes
                            .iter()
                            .zip(&fields)
                            .any(|(shape, field)| self.shape_carries(shape, *field))
                    },
                )
            }
            (Shape::Tuple(shapes), TypeKind::Tuple(members)) => shapes
                .iter()
                .zip(members)
                .any(|(shape, member)| self.shape_carries(shape, *member)),
            (Shape::Record(named), TypeKind::Record(fields)) => {
                fields.iter().any(|(name, field)| {
                    named.iter().find(|(each, _)| each == name).map_or_else(
                        || self.carries(*field),
                        |(_, shape)| self.shape_carries(shape, *field),
                    )
                })
            }
            _ => self.carries(ty),
        }
    }

    /// Returns whether there are values, one for each of `columns`, that none
    /// of `rows` matches. If `need` is given, the value in that column must
    /// also hold a resource.
    fn escapes(&self, rows: Vec<Vec<Shape>>, columns: &[Type], need: Option<usize>) -> bool {
        let Some((ty, _)) = columns.split_first() else {
            return rows.is_empty();
        };
        if need == Some(0) && !self.carries(*ty) {
            return false;
        }
        let parts = self.forms(*ty, &rows);
        let Some(parts) = parts else {
            return self.escapes_whole(rows, columns, need);
        };
        parts.into_iter().any(
            |Form {
                 constructor,
                 fields,
             }| {
                let rows = rows
                    .iter()
                    .filter_map(|row| {
                        Some(
                            [
                                opened(&row[0], constructor, *ty, fields.len())?,
                                row[1..].to_vec(),
                            ]
                            .concat(),
                        )
                    })
                    .collect::<Vec<_>>();
                let columns = [fields.as_slice(), &columns[1..]].concat();
                match need {
                    Some(0) => {
                        (0..fields.len()).any(|at| self.escapes(rows.clone(), &columns, Some(at)))
                    }
                    need => self.escapes(rows, &columns, need.map(|at| at - 1 + fields.len())),
                }
            },
        )
    }

    /// Returns the ways to build a value of `ty`. A tuple or a record has one,
    /// and any other type has one for each constructor. Returns `None` if no
    /// row names a constructor.
    fn forms(&self, ty: Type, rows: &[Vec<Shape>]) -> Option<Vec<Form>> {
        match ty.kind() {
            TypeKind::Tuple(members) => Some(vec![Form {
                constructor: None,
                fields: members.clone(),
            }]),
            TypeKind::Record(fields) => Some(vec![Form {
                constructor: None,
                fields: fields.iter().map(|(_, field)| *field).collect(),
            }]),
            _ if rows
                .iter()
                .any(|row| matches!(row[0], Shape::Constructor(..))) =>
            {
                self.constructors_of(ty).and_then(|constructors| {
                    constructors
                        .into_iter()
                        .map(|each| {
                            Some(Form {
                                constructor: Some(each),
                                fields: self.fields(each, ty)?,
                            })
                        })
                        .collect()
                })
            }
            _ => None,
        }
    }

    /// Skips the first column, which no row takes apart. Only the rows that
    /// accept any value there can still match.
    ///
    /// If that column needed a resource, the need is met, because `escapes` has
    /// checked that its type can hold one.
    fn escapes_whole(&self, rows: Vec<Vec<Shape>>, columns: &[Type], need: Option<usize>) -> bool {
        let rows = rows
            .into_iter()
            .filter(|row| matches!(row[0], Shape::Any))
            .map(|row| row[1..].to_vec())
            .collect();
        self.escapes(rows, &columns[1..], need.and_then(|at| at.checked_sub(1)))
    }
}

/// Returns the patterns that `head` has for the fields of a value built by
/// `constructor`, which is `None` for a tuple or a record. Returns `None` if
/// `head` may not match the value.
fn opened(head: &Shape, constructor: Option<Symbol>, ty: Type, arity: usize) -> Option<Vec<Shape>> {
    match (head, constructor, ty.kind()) {
        (Shape::Any, _, _) => Some(vec![Shape::Any; arity]),
        (Shape::Constructor(name, fields), Some(each), _) => {
            (*name == each).then(|| fields.clone())
        }
        (Shape::Tuple(members), None, _) => Some(members.clone()),
        (Shape::Record(named), None, TypeKind::Record(fields)) => Some(
            fields
                .iter()
                .map(|(name, _)| {
                    named
                        .iter()
                        .find(|(each, _)| each == name)
                        .map_or(Shape::Any, |(_, shape)| shape.clone())
                })
                .collect(),
        ),
        _ => None,
    }
}
