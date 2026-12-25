use super::{
    Carried, Class, Demand, HostArgument, Parameter, Returns, Routine, Routines, Storage, classes,
    describe_classes, describe_host_arguments, describe_parameters, field_carried, peeled,
    uninhabited,
};

/// The routine answering for a name nothing defines, checked against what
/// that name means.
///
/// What a routine reads is what it is passed, and a value of a type that
/// carries nothing is not passed over at all. So a status that carries
/// nothing is no status, and saying so here beats three targets reading
/// past the end of their arguments.
pub(super) fn provided(
    required: &Routine,
    arguments: &[HostArgument],
    returns: &[Class],
    word: crate::ir::WordWidth,
) -> Result<(), String> {
    let name = required.name.as_str();
    // Unlike internal range-proven narrowing, a host signature is not a
    // proof that its argument fits. In particular runtime Natural support
    // must never turn an implicit effect argument into modulo-word Convert.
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

/// The contract of the routine that `id` declares: one that the compiler calls
/// itself, or what its signature says.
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

/// Whether the routine is passed the kind of list it returns just before its
/// room, which it then fills after that list.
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

/// A number is passed in a word, unless its type needs more than one.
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

/// What a value of type `ty` can be as its type says: a standard word is kept
/// below its modulus by its private wrapper, whatever the ranges prove.
pub(super) fn declared_bounds(program: &barb::Program, ty: barb::TypeId) -> barb::Bounds {
    match number(program, ty) {
        Some(Some(bits)) => barb::Bounds {
            low: 0,
            high: Some(u64::MAX >> (u64::BITS - u32::from(bits))),
        },
        _ => barb::Bounds::ANY,
    }
}

/// How many bits a number of type `ty` has, or `Some(None)` where its type does not
/// say. The standard library's words are types around a natural.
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

/// What Barb is told of the target `routines` describe: what each routine that
/// `program` declares answers, how wide its word is, and how long a list can be
/// there.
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

/// What a call of `routine` answers, as its contract says: a number of the
/// class it answers, or the numbers a primitive filled and what it answered
/// beside them. Each is any its type has; the word beside them is a count or an
/// error that far short of the top of a word, `-errno`, so it is bounded by
/// the word, never by how long a list can be, which would cut the error's
/// high bits off and leave it a count.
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

/// What an element of the list in `filled` can be, a pair of one and a number.
fn filled_element(program: &barb::Program, filled: barb::TypeId) -> Option<barb::Bounds> {
    let barb::TypeShape::Product { constructor } = barb::type_shape(program, filled) else {
        return None;
    };
    let element = numbers_element(program, program.fields(constructor)[0])?;
    Some(declared_bounds(program, element))
}

/// Each leaf's name, for a value of `ty` held as `carried`: the name of the
/// field it is held in, reading through wrappers and flat products, where a
/// definition named one, and `fallback` with its place where none did.
/// What a run of wrappers around `ty` holds, and the name the innermost
/// named field gives it, or `fallback` where none is named.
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

/// Whether a type's values are a run of bytes: a sequence whose element is
/// a number no wider than one. Wrappers are read through, since one adds
/// nothing to what a value is.
/// The class a byte string of type `id` holds each byte at, as the program
/// reads it back: whatever every byte stored in it fits.
pub(super) fn byte_element(
    program: &barb::Program,
    facts: &barb::Facts,
    carries: &[Storage],
    id: barb::TypeId,
) -> Class {
    peeled(program, id)
        .and_then(|id| match barb::type_shape(program, id) {
            barb::TypeShape::Sequence {
                push, recursive, ..
            } => field_carried(program, facts, carries, push, usize::from(recursive == 0)),
            _ => None,
        })
        .and_then(|carried| match carried {
            Carried::One(class) => Some(class),
            Carried::Flat(_) => None,
        })
        .unwrap_or(Class::fixed(8))
}

/// Whether a type's values are a sequence of runs of bytes.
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

/// The type of the elements of a sequence of numbers: what a routine reads
/// one element at a time.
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
    let Some(id) = peeled(program, id) else {
        return false;
    };
    let barb::TypeShape::Sequence {
        push, recursive, ..
    } = barb::type_shape(program, id)
    else {
        return false;
    };
    matches!(
        field_carried(program, facts, carries, push, 1 - recursive),
        Some(Carried::One(byte)) if byte.width().is_some_and(|bits| (1..=8).contains(&bits))
    )
}
