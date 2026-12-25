//! List functions for tests, each of them the program's own or a new one.

use super::definition::{APPEND, DROP, Definition, PREPEND, REPLACE, REVERSE_ONTO, TAKE};
use super::{Types, write};
use crate::{FnId, Program, TypeId};

fn provide(program: &mut Program, definition: &Definition, params: &[TypeId]) -> FnId {
    let recognised = program.recognised();
    write::find_or_write(program, &recognised, definition, params)
}

fn element(program: &Program, list: TypeId) -> TypeId {
    Types::over(program, &[list]).expect("a list").element
}

pub(crate) fn reverse_onto(program: &mut Program, list: TypeId) -> FnId {
    provide(program, &REVERSE_ONTO, &[list, list])
}

pub(crate) fn prepend(program: &mut Program, list: TypeId) -> FnId {
    provide(program, &PREPEND, &[list, list])
}

pub(crate) fn append(program: &mut Program, list: TypeId) -> FnId {
    let element = element(program, list);
    provide(program, &APPEND, &[list, element])
}

pub(crate) fn drop(program: &mut Program, list: TypeId, count: TypeId) -> FnId {
    provide(program, &DROP, &[list, count])
}

pub(crate) fn take(program: &mut Program, list: TypeId, count: TypeId) -> FnId {
    provide(program, &TAKE, &[list, count])
}

pub(crate) fn replace(program: &mut Program, list: TypeId, count: TypeId) -> FnId {
    let element = element(program, list);
    provide(program, &REPLACE, &[list, count, element])
}

pub(crate) fn length(program: &mut Program, list: TypeId, count: TypeId) -> FnId {
    let recognised = program.recognised();
    write::find_or_write_length(program, &recognised, list, count)
}
