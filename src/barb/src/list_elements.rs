//! Track the range of numbers or lengths stored in a list.

use crate::{Bounds, Constant, ConstantView, CtorId, Expr, ExprId, Program, TypeId, TypeShape};

#[cfg(test)]
mod tests;

#[derive(Debug, Default)]
pub(super) struct ListElements {
    pub(super) constructors: Vec<Option<usize>>,
    pub(super) constants: Vec<Option<Elements>>,
    pub(super) results: Vec<bool>,
}

#[derive(Clone, Debug)]
pub(super) enum Elements {
    List(Bounds),
    Fields(Vec<Option<Bounds>>),
}

impl ListElements {
    pub(super) fn new(program: &Program, numbers: bool) -> Self {
        let lists: Vec<_> = (0..program.types().len())
            .map(|at| tracked_list(program, TypeId::at(at), numbers))
            .collect();
        if lists.iter().all(Option::is_none) {
            return Self::default();
        }
        let mut result = Self {
            constructors: vec![None; program.ctors.len()],
            constants: vec![None; program.exprs_count()],
            results: program
                .function_ids()
                .map(|id| lists[program.function(id).result.index()].is_some())
                .collect(),
        };
        for (nil, push, item) in lists.iter().copied().flatten() {
            result.constructors[nil.index()] = Some(0);
            result.constructors[push.index()] = Some(item);
        }
        for (at, bounds) in result.constants.iter_mut().enumerate() {
            if let Expr::Static(id) = program.expr(ExprId::at(at)) {
                *bounds = known_elements(program, program.constant(id), |ty| {
                    lists[ty.index()].is_some()
                });
            }
        }
        result
    }
}

fn known_elements(
    program: &Program,
    value: Constant<'_>,
    tracked: impl Fn(TypeId) -> bool,
) -> Option<Elements> {
    if tracked(value.owner()) {
        return constant_elements(program, value).map(Elements::List);
    }
    let ConstantView::Constructor(ctor) = value.view() else {
        return None;
    };
    let fields = ctor.fields().into_iter().map(|field| {
        if tracked(field.owner()) {
            constant_elements(program, field)
        } else {
            None
        }
    });
    let elements: Vec<_> = fields.collect();
    elements
        .iter()
        .any(Option::is_some)
        .then_some(Elements::Fields(elements))
}

fn tracked_list(program: &Program, ty: TypeId, numbers: bool) -> Option<(CtorId, CtorId, usize)> {
    let TypeShape::Sequence {
        element,
        empty,
        push,
        recursive,
    } = bare(program, ty)?
    else {
        return None;
    };
    let item = bare(program, element)?;
    (matches!(item, TypeShape::Sequence { .. })
        || numbers && matches!(item, TypeShape::Natural { .. }))
    .then_some((empty, push, 1 - recursive))
}

fn bare(program: &Program, mut ty: TypeId) -> Option<TypeShape> {
    for _ in 0..program.types().len() {
        match crate::type_shape(program, ty) {
            TypeShape::Wrapper { field, .. } => ty = field,
            other => return Some(other),
        }
    }
    None
}

fn constant_elements(program: &Program, value: Constant<'_>) -> Option<Bounds> {
    let value = crate::single_field_constant(program, value);
    let ConstantView::Spine(spine) = value.view() else {
        return None;
    };
    if spine.length() > 64u32.into() {
        return None;
    }
    Some(
        spine
            .elements()
            .into_iter()
            .fold(Bounds::NOTHING, |bounds, element| {
                let next = element.first().map_or(Bounds::ANY, |&value| {
                    crate::numeric::constant_bounds(program, value)
                });
                bounds.or(next)
            }),
    )
}
