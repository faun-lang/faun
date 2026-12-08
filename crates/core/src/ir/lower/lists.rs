use super::super::list_layout::{ListChoice, ListLayout};
use super::super::packing::{SCALAR, kind};
use super::{Demand, Storage, classes, field_carried, peeled};

/// The layout each list the program carries would get, where its elements
/// are sequences whose own elements hold no counts.
pub(super) fn list_layouts(demand: &Demand<'_>) -> Vec<ListLayout> {
    let program = demand.program;
    program
        .type_ids()
        .filter(|&ty| holds_plain_sequences(demand, ty))
        .map(|ty| ListLayout {
            list: program.name(program.type_(ty).name).to_owned(),
            choice: choice(program, demand.facts.replaced(ty)),
        })
        .collect()
}

/// Whether `ty` is a sequence the program carries whose elements are
/// sequences of elements that hold no counts.
fn holds_plain_sequences(demand: &Demand<'_>, ty: barb::TypeId) -> bool {
    let program = demand.program;
    let carried = |ty: barb::TypeId| demand.carries[ty.index()];
    if carried(ty) != Storage::Seq {
        return false;
    }
    let Some((push, at)) = pushed(program, ty) else {
        return false;
    };
    let element = program.fields(push)[at];
    if carried(element) != Storage::Seq {
        return false;
    }
    let Some((push, at)) = peeled(program, element).and_then(|inner| pushed(program, inner)) else {
        return false;
    };
    if carried(program.fields(push)[at]) == Storage::Undemanded {
        return false;
    }
    field_carried(program, demand.facts, &demand.carries, push, at).is_none_or(|carried| {
        classes(&demand.leaves, &carried)
            .iter()
            .all(|&class| kind(class) == SCALAR)
    })
}

/// The constructor pushing an element onto the sequence `ty`, and which of
/// its fields is the element.
fn pushed(program: &barb::Program, ty: barb::TypeId) -> Option<(barb::CtorId, usize)> {
    let barb::TypeShape::Sequence {
        push, recursive, ..
    } = barb::type_shape(program, ty)
    else {
        return None;
    };
    Some((push, usize::from(recursive == 0)))
}

fn choice(program: &barb::Program, replaced: barb::Replaced) -> ListChoice {
    match replaced {
        barb::Replaced::Never => ListChoice::Dense,
        barb::Replaced::By { caller, through } => ListChoice::PerElement {
            caller: program.name(caller).to_owned(),
            through: program.name(through).to_owned(),
        },
        barb::Replaced::Unexamined => ListChoice::Unexamined,
    }
}
