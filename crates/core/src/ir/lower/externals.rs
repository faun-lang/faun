use super::{
    Carried, Class, Demand, HostArgument, Parameter, Returns, Routine, Routines, SEQUENCE_LEAVES,
    Storage, classes, describe_classes, describe_host_arguments, describe_parameters,
    field_carried,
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
) -> Result<(), String> {
    let name = required.name.as_str();
    // Unlike internal range-proven narrowing, a host signature is not a
    // proof that its argument fits. In particular runtime Natural support
    // must never turn an implicit effect argument into modulo-word Convert.
    for (actual, &expected) in arguments.iter().zip(&required.parameters) {
        match (actual, expected) {
            (
                HostArgument::Bytes,
                Parameter::StaticBytes | Parameter::Bytes | Parameter::Address,
            ) => {}
            (HostArgument::Value(actual), Parameter::Scalar(expected)) if actual.fits(expected) => {
            }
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
        Returns::Filled => [SEQUENCE_LEAVES.as_slice(), &[Class::Word]].concat(),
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

/// How many of a declaration's first parameters a routine takes as the
/// authority it is asked with, rather than reads: one or none.
pub(super) const fn authority(routine: &Routine) -> usize {
    if routine.authority { 1 } else { 0 }
}

/// Whether a declaration with no body is answered by a routine asked with
/// authority.
pub(super) fn requires_authority(
    program: &barb::Program,
    routines: &Routines,
    function: &barb::Function,
) -> bool {
    function
        .provider()
        .and_then(|provider| routines.get(program.name(provider)))
        .is_some_and(|routine| routine.authority)
}

/// What Barb is told of the target `routines` describe, for `program`:
/// what each routine it answers for answers, what it hands the entry, how
/// wide its word is, and how long a list can be there.
#[must_use]
pub fn barb_target(program: &barb::Program, routines: &Routines) -> barb::Target {
    barb::Target {
        word: routines.word(),
        longest: routines.length().high.unwrap_or(u64::MAX),
        routines: routines
            .all()
            .filter_map(|routine| {
                Some(barb::RoutineBounds {
                    name: routine.name.clone(),
                    result: external_result_bounds(routine, routines)?,
                })
            })
            .collect(),
        entry: entry_parameter_bounds(program, routines, program.entry()),
    }
}

/// What a call of `routine` answers, as its contract says: a number of the
/// class it answers, or the bytes a primitive filled and what it answered
/// beside them. Every byte is one; the word beside them is a count or an
/// error that far short of the top of a word, `-errno`, so it is bounded by
/// the word, never by how long a list can be, which would cut the error's
/// high bits off and leave it a count.
fn external_result_bounds(
    routine: &Routine,
    routines: &Routines,
) -> Option<barb::ExternalValueBounds> {
    match routine.returns {
        Returns::Filled => Some(barb::ExternalValueBounds::Fields(vec![
            barb::ExternalValueBounds::Elements(Box::new(barb::ExternalValueBounds::Natural(BYTE))),
            barb::ExternalValueBounds::Natural(routines.word_bounds()),
        ])),
        _ => routine.bounds().map(barb::ExternalValueBounds::Natural),
    }
}

/// What a byte can be.
const BYTE: barb::Bounds = barb::Bounds {
    low: 0,
    high: Some(255),
};

/// What the entry is passed, by parameter. A startup value is named, as a
/// parameter of the entry or a field of a type the entry is passed, through
/// wrappers and products, and holds what the target's startup table says;
/// the arguments are strings of bytes the target passed over, so their
/// bytes are bytes.
fn entry_parameter_bounds(
    program: &barb::Program,
    routines: &Routines,
    entry: barb::FnId,
) -> Vec<barb::ExternalValueBounds> {
    let mut seen = vec![false; program.types().len()];
    program
        .parameter_names(entry)
        .zip(program.params(entry))
        .map(|(name, &ty)| startup_value_bounds(program, routines, Some(name), ty, &mut seen))
        .collect()
}

/// What a value of `ty` the target hands the entry holds, named `name`.
fn startup_value_bounds(
    program: &barb::Program,
    routines: &Routines,
    name: Option<&str>,
    ty: barb::TypeId,
    seen: &mut Vec<bool>,
) -> barb::ExternalValueBounds {
    if let Some(name) = name {
        if let Some(bounds) = startup(program, routines, name, ty) {
            return barb::ExternalValueBounds::Natural(bounds);
        }
        if name == "passed"
            && let barb::TypeShape::Sequence { element, .. } = barb::type_shape(program, ty)
            && byte_places(program, element).is_some()
        {
            let bytes = barb::ExternalValueBounds::Elements(Box::new(
                barb::ExternalValueBounds::Natural(BYTE),
            ));
            return barb::ExternalValueBounds::Elements(Box::new(bytes));
        }
    }
    // A wrapper whose field has no name is what the field around it is.
    let (constructor, around) = match barb::type_shape(program, ty) {
        barb::TypeShape::Wrapper { constructor, .. } => (constructor, name),
        barb::TypeShape::Product { constructor } => (constructor, None),
        _ => return barb::ExternalValueBounds::Anything,
    };
    // A record reaching itself through records alone holds nothing more
    // the second time round.
    if std::mem::replace(&mut seen[ty.index()], true) {
        return barb::ExternalValueBounds::Anything;
    }
    let fields = program
        .fields(constructor)
        .to_vec()
        .into_iter()
        .enumerate()
        .map(|(at, field)| {
            let name = program.field_name(constructor, at).or(around);
            startup_value_bounds(program, routines, name, field, seen)
        })
        .collect();
    seen[ty.index()] = false;
    barb::ExternalValueBounds::Fields(fields)
}

/// What the startup value named `name` holds, where the target produces one
/// and `ty` is a number.
fn startup(
    program: &barb::Program,
    routines: &Routines,
    name: &str,
    ty: barb::TypeId,
) -> Option<barb::Bounds> {
    let natural = matches!(
        barb::type_shape(program, ty),
        barb::TypeShape::Natural { .. }
    );
    routines
        .startup(name)
        .filter(|_| natural)
        .map(crate::platform::Startup::bounds)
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

/// The class each byte of the strings the entry is passed as `args` is held
/// at. They are the element of the sequence a field of that name holds,
/// read through wrappers and records as the entry's parameters are named: a
/// program may hold other sequences of numbers, so the strings are found by
/// where they are passed, not by their shape. A byte, where it holds none.
pub(super) fn argument_bytes(
    program: &barb::Program,
    facts: &barb::Facts,
    entry: barb::FnId,
    carries: &[Storage],
) -> Class {
    pub(super) fn within(
        program: &barb::Program,
        ty: barb::TypeId,
        name: &str,
    ) -> Option<barb::TypeId> {
        let (ty, name) = unwrapped(program, ty, name);
        match barb::type_shape(program, ty) {
            barb::TypeShape::Sequence { element, .. } if name == "passed" => Some(element),
            barb::TypeShape::Product { constructor } => (0..program.fields(constructor).len())
                .find_map(|at| {
                    let field = program.field_name(constructor, at)?;
                    within(program, program.fields(constructor)[at], field)
                }),
            _ => None,
        }
    }
    program
        .params(entry)
        .iter()
        .find_map(|&ty| within(program, ty, ""))
        .filter(|&strings| {
            peeled(program, strings).is_some_and(|lowered| carries[lowered.index()] == Storage::Seq)
        })
        .map_or(Class::fixed(8), |strings| {
            byte_element(program, facts, carries, strings)
        })
}

pub(super) fn byte_shaped(program: &barb::Program, id: barb::TypeId) -> bool {
    let Some(id) = peeled(program, id) else {
        return false;
    };
    let barb::TypeShape::Sequence { element, .. } = barb::type_shape(program, id) else {
        return false;
    };
    peeled(program, element).is_some_and(|element| {
        matches!(
            barb::type_shape(program, element),
            barb::TypeShape::Natural { .. }
        )
    })
}

/// Where a byte string's bytes are held, where its element is a type of its
/// own around a number: that type's field, and the sequence's element field.
/// A value of a byte type is a byte wherever it was built, so saying so of
/// every one is saying nothing false.
fn byte_places(program: &barb::Program, id: barb::TypeId) -> Option<[(barb::CtorId, usize); 2]> {
    let barb::TypeShape::Sequence {
        element,
        push,
        recursive,
        ..
    } = barb::type_shape(program, peeled(program, id)?)
    else {
        return None;
    };
    let barb::TypeShape::Wrapper { constructor, field } = barb::type_shape(program, element) else {
        return None;
    };
    matches!(
        barb::type_shape(program, peeled(program, field)?),
        barb::TypeShape::Natural { .. }
    )
    .then_some([(constructor, 0), (push, usize::from(recursive == 0))])
}

/// Read through one-field products. Bounded by the declared types, so a
/// cycle ends the walk rather than running forever.
pub(super) fn peeled(program: &barb::Program, mut id: barb::TypeId) -> Option<barb::TypeId> {
    for _ in 0..=program.types().len() {
        match barb::type_shape(program, id) {
            barb::TypeShape::Wrapper { field, .. } => id = field,
            _ => return Some(id),
        }
    }
    None
}
