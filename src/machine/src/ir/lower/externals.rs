use super::{
    Carried, Class, Demand, HostArgument, Parameter, Returns, Routine, Routines, Storage, classes,
    describe_classes, describe_host_arguments, describe_parameters, field_carried, peeled,
    uninhabited,
};

/// Checks that a call's arguments and result match the routine that the target
/// provides.
///
/// The number of arguments was already checked when they were lowered, in
/// `Demand::host_arguments`. A result can still be missing here, because a
/// value of a type that carries nothing isn't returned.
pub(super) fn provided(
    required: &Routine,
    arguments: &[HostArgument],
    returns: &[Class],
    word: crate::ir::WordWidth,
) -> Result<(), String> {
    let name = required.name.as_str();
    // A routine's signature doesn't prove that an argument fits. An argument
    // that may not fit is an error, and it must never be cut to the word by a
    // conversion.
    for (actual, &expected) in arguments.iter().zip(&required.parameters) {
        match (actual, expected) {
            (HostArgument::Bytes, Parameter::Bytes | Parameter::Onto)
            | (HostArgument::Pieces, Parameter::Pieces) => {}
            (HostArgument::Value(actual), Parameter::Scalar(expected))
                if actual.fits(expected, word) => {}
            (HostArgument::Value(actual), Parameter::Scalar(expected)) => {
                return Err(format!(
                    "`{name}` requires {expected:?}, but its argument needs {actual:?}; host arguments must be proven to fit"
                ));
            }
            (actual, expected) => {
                return Err(format!(
                    "`{name}` requires {}, but receives {}",
                    describe_parameters(std::slice::from_ref(&expected)),
                    describe_host_arguments(std::slice::from_ref(actual)),
                ));
            }
        }
    }
    let result_class: Vec<Class> = match required.returns {
        Returns::Filled(_) => {
            let bytes = crate::ir::ListForm::default().classes(crate::ir::TypeId::ERASED);
            [&*bytes, &[Class::Word]].concat()
        }
        _ => required.result_class().into_iter().collect(),
    };
    if returns.len() != result_class.len() {
        return Err(format!(
            "`{name}` returns {}, but the call expects {}",
            describe_classes(&result_class),
            describe_classes(returns),
        ));
    }
    Ok(())
}

/// Returns the contract of the routine that `id` declares. For a routine that
/// the compiler itself calls, it is the target's. For any other it comes from
/// the declaration's types.
pub(super) fn contract(
    program: &barb::Program,
    routines: &Routines,
    id: barb::FnId,
) -> Result<Routine, String> {
    let function = program.function(id);
    let symbol = function.provider().expect("a routine has no body");
    let name = program.name(symbol);
    if let Some(known) = routines.get(name) {
        return Ok(known.clone());
    }
    let mut parameters = program
        .params(id)
        .iter()
        .filter(|&&ty| !is_empty(program, ty))
        .map(|&ty| {
            parameter(program, routines, ty).ok_or_else(|| {
                let ty = program.name(program.type_(ty).name);
                format!("`{name}` takes a `{ty}`, and a routine takes numbers and byte strings")
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let returns = returned(program, routines, function.result).ok_or_else(|| {
        let ty = program.name(program.type_(function.result).name);
        format!("`{name}` returns a `{ty}`, and a routine returns a number, or bytes and a number")
    })?;
    if matches!(returns, Returns::Filled(_))
        && !matches!(parameters.last(), Some(Parameter::Scalar(_)))
    {
        return Err(format!(
            "`{name}` returns bytes, so its last parameter is how many there is room for"
        ));
    }
    if fills_onto(program, id) {
        let before = parameters.len() - 2;
        parameters[before] = Parameter::Onto;
    }
    Ok(Routine::new(name, &parameters, returns))
}

/// Returns whether the parameter before the routine's room has the type of list
/// that the routine returns. The routine then appends to that list.
fn fills_onto(program: &barb::Program, id: barb::FnId) -> bool {
    let barb::TypeShape::Product { constructor } =
        barb::type_shape(program, program.function(id).result)
    else {
        return false;
    };
    matches!(
        (program.params(id), program.fields(constructor)),
        ([.., before, _], [list, _]) if before == list && byte_shaped(program, *list)
    )
}

fn is_empty(program: &barb::Program, ty: barb::TypeId) -> bool {
    let shape = peeled(program, ty).map(|ty| barb::type_shape(program, ty));
    matches!(shape, Some(barb::TypeShape::Unit { .. }))
}

fn parameter(program: &barb::Program, routines: &Routines, ty: barb::TypeId) -> Option<Parameter> {
    if byte_shaped(program, ty) {
        return Some(Parameter::Bytes);
    }
    if pieces_shaped(program, ty) {
        return Some(Parameter::Pieces);
    }
    let bits = number(program, ty)?;
    Some(Parameter::Scalar(match bits {
        Some(bits) if bits > routines.word() => Class::fixed(bits),
        _ => Class::Word,
    }))
}

fn returned(program: &barb::Program, routines: &Routines, ty: barb::TypeId) -> Option<Returns> {
    if uninhabited(program, ty) {
        return Some(Returns::Never);
    }
    if is_empty(program, ty) {
        return Some(Returns::Unit);
    }
    if let Some(bits) = number(program, ty) {
        let bits = bits.unwrap_or_else(|| routines.word());
        return Some(Returns::Value(Class::fixed(bits)));
    }
    let barb::TypeShape::Product { constructor } = barb::type_shape(program, ty) else {
        return None;
    };
    let &[bytes, count] = program.fields(constructor) else {
        return None;
    };
    (byte_shaped(program, bytes) && number(program, count).is_some())
        .then_some(Returns::Filled(Class::fixed(routines.word())))
}

/// Returns the bounds that the type itself gives. The standard library's
/// fixed-width numbers are always below their modulus, whatever range analysis
/// finds.
pub(super) fn declared_bounds(program: &barb::Program, ty: barb::TypeId) -> barb::Bounds {
    match number(program, ty) {
        Some(Some(bits)) => barb::Bounds::new(0, Some(u64::MAX >> (u64::BITS - u32::from(bits)))),
        _ => barb::Bounds::ANY,
    }
}

/// Returns the width in bits of a number of type `ty`.
///
/// The result is `Some(None)` if the type is a number of any size, and `None`
/// if it isn't a number. The standard library's fixed-width numbers are
/// wrappers around a natural.
#[expect(
    clippy::option_option,
    reason = "a type may be no number, or a number of any size"
)]
pub(super) fn number(program: &barb::Program, mut ty: barb::TypeId) -> Option<Option<u16>> {
    for _ in 0..=program.types().len() {
        match program.name(program.type_(ty).name) {
            "U8" => return Some(Some(8)),
            "U16" => return Some(Some(16)),
            "U32" => return Some(Some(32)),
            "U64" => return Some(Some(64)),
            _ => {}
        }
        match barb::type_shape(program, ty) {
            barb::TypeShape::Wrapper { field, .. } => ty = field,
            barb::TypeShape::Natural { .. } => return Some(None),
            _ => return None,
        }
    }
    None
}

/// Returns the facts about a target that Barb uses: the bounds of each
/// routine's result, the width of a word and the maximum length of a list.
#[must_use]
pub fn barb_target(program: &barb::Program, routines: &Routines) -> barb::Target {
    let declared = program
        .function_ids()
        .filter(|&id| program.function(id).provider().is_some())
        .filter_map(|id| Some((id, contract(program, routines, id).ok()?)));
    barb::Target {
        word: routines.word(),
        longest: routines.length().high.unwrap_or(u64::MAX),
        floats: routines.floats(),
        routines: declared
            .filter_map(|(id, routine)| {
                let result = program.function(id).result;
                Some(barb::RoutineBounds {
                    result: external_result_bounds(program, &routine, result, routines)?,
                    name: routine.name,
                })
            })
            .collect(),
    }
}

/// Returns the bounds of a routine's result, from its contract.
///
/// A routine that fills a buffer returns a list of numbers and a word. Each
/// number can be anything its type allows. The word is a count or an error such
/// as `-errno`, which is close to the top of a word. It is therefore bounded by
/// the word. Bounding it by the maximum length of a list would cut off the
/// error's high bits, and it would look like a count.
fn external_result_bounds(
    program: &barb::Program,
    routine: &Routine,
    result: barb::TypeId,
    routines: &Routines,
) -> Option<barb::ExternalValueBounds> {
    match routine.returns {
        Returns::Filled(_) => Some(barb::ExternalValueBounds::Fields(vec![
            barb::ExternalValueBounds::Elements(Box::new(barb::ExternalValueBounds::Natural(
                filled_element(program, result)?,
            ))),
            barb::ExternalValueBounds::Natural(routines.word_bounds()),
        ])),
        _ => routine.bounds().map(barb::ExternalValueBounds::Natural),
    }
}

/// Returns the bounds of the list's elements in `filled`, which is a pair of a
/// list and a number.
fn filled_element(program: &barb::Program, filled: barb::TypeId) -> Option<barb::Bounds> {
    let barb::TypeShape::Product { constructor } = barb::type_shape(program, filled) else {
        return None;
    };
    let element = numbers_element(program, program.fields(constructor)[0])?;
    Some(declared_bounds(program, element))
}

/// Returns the type inside the wrappers around `ty`, and the name of the
/// innermost named field among them. If none has a name, the name is
/// `fallback`.
fn unwrapped(
    program: &barb::Program,
    mut ty: barb::TypeId,
    fallback: &str,
) -> (barb::TypeId, String) {
    let mut storage_name = fallback.to_owned();
    for _ in 0..=program.types().len() {
        let barb::TypeShape::Wrapper { constructor, field } = barb::type_shape(program, ty) else {
            break;
        };
        if let Some(name) = program.field_name(constructor, 0) {
            name.clone_into(&mut storage_name);
        }
        ty = field;
    }
    (ty, storage_name)
}

pub(super) fn leaf_names(
    demand: &Demand<'_>,
    ty: barb::TypeId,
    carried: Carried,
    fallback: &str,
) -> Vec<String> {
    let program = demand.program;
    let count = classes(&demand.leaves, &carried).len();
    let placed = |base: &str| (0..count).map(|at| format!("{base}.{at}")).collect();
    let (ty, storage_name) = unwrapped(program, ty, fallback);
    let (Carried::Flat(_), barb::TypeShape::Product { constructor }) =
        (carried, barb::type_shape(program, ty))
    else {
        return if count == 1 {
            vec![storage_name]
        } else {
            placed(&storage_name)
        };
    };
    let mut found = Vec::with_capacity(count);
    for at in 0..program.fields(constructor).len() {
        let Some(inner) = field_carried(program, demand.facts, &demand.carries, constructor, at)
        else {
            continue;
        };
        let field = program
            .field_name(constructor, at)
            .map_or_else(|| format!("{storage_name}.{at}"), str::to_owned);
        found.extend(leaf_names(
            demand,
            program.fields(constructor)[at],
            inner,
            &field,
        ));
    }
    if found.len() == count {
        found
    } else {
        placed(fallback)
    }
}

/// Returns the class of the bytes in a byte string of type `id`. It holds every
/// byte that the program stores in such a string.
pub(super) fn byte_element(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    id: barb::TypeId,
) -> Class {
    stored_number(program, facts, carries, id).unwrap_or(Class::fixed(8))
}

/// The non-recursive field of a sequence's push constructor.
pub(super) fn element_field(
    program: &barb::Program,
    id: barb::TypeId,
) -> Option<(barb::CtorId, usize)> {
    let barb::TypeShape::Sequence {
        push, recursive, ..
    } = barb::type_shape(program, id)
    else {
        return None;
    };
    Some((push, 1 - recursive))
}

fn stored_number(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    id: barb::TypeId,
) -> Option<Class> {
    let (push, at) = element_field(program, peeled(program, id)?)?;
    match field_carried(program, facts, carries, push, at)? {
        Carried::One(class) => Some(class),
        Carried::Flat(_) => None,
    }
}

/// Returns whether the type is a sequence of byte strings.
pub(super) fn pieces_shaped(program: &barb::Program, id: barb::TypeId) -> bool {
    peeled(program, id).is_some_and(|id| {
        matches!(
            barb::type_shape(program, id),
            barb::TypeShape::Sequence { element, .. } if byte_shaped(program, element)
        )
    })
}

pub(super) fn byte_shaped(program: &barb::Program, id: barb::TypeId) -> bool {
    numbers_element(program, id).is_some()
}

/// Returns the element type of a sequence of numbers.
pub(super) fn numbers_element(program: &barb::Program, id: barb::TypeId) -> Option<barb::TypeId> {
    let barb::TypeShape::Sequence { element, .. } = barb::type_shape(program, peeled(program, id)?)
    else {
        return None;
    };
    peeled(program, element)
        .is_some_and(|held| {
            matches!(
                barb::type_shape(program, held),
                barb::TypeShape::Natural { .. }
            )
        })
        .then_some(element)
}

pub(in crate::ir) fn byte_stored(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    id: barb::TypeId,
) -> bool {
    stored_number(program, facts, carries, id)
        .and_then(Class::width)
        .is_some_and(|bits| (1..=8).contains(&bits))
}
