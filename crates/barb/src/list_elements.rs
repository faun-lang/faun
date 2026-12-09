//! Track the lengths of lists stored as elements of another list.

use crate::{Bounds, Constant, ConstantView, CtorId, Expr, ExprId, Program, TypeId, TypeShape};

#[cfg(test)]
mod tests;

#[derive(Debug, Default)]
pub(super) struct ListElements {
    pub(super) constructors: Vec<Option<usize>>,
    pub(super) constants: Vec<Option<Bounds>>,
    pub(super) results: Vec<bool>,
}

impl ListElements {
    pub(super) fn new(program: &Program) -> Self {
        let lists: Vec<_> = (0..program.types().len())
            .map(|at| list_of_lists(program, TypeId::at(at)))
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
                let value = program.constant(id);
                if lists[value.owner().index()].is_some() {
                    *bounds = constant_elements(program, value);
                }
            }
        }
        result
    }
}

fn list_of_lists(program: &Program, ty: TypeId) -> Option<(CtorId, CtorId, usize)> {
    let TypeShape::Sequence {
        element,
        empty,
        push,
        recursive,
    } = bare(program, ty)?
    else {
        return None;
    };
    matches!(bare(program, element), Some(TypeShape::Sequence { .. })).then_some((
        empty,
        push,
        1 - recursive,
    ))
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
