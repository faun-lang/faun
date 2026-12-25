//! What lists, results and strings have beyond the commonest calls.

use super::{
    Entry, Slot, Types, cut, element_of, entry, growing, list_of, pair_of, tested, text_counted,
    value, value_of,
};
use crate::program::{Container, Ty, Word};

const BYTE: Ty = Ty::Word(Word::U8);

fn is_bytes(ty: &Ty) -> bool {
    element_of(ty) == Some(&BYTE)
}

/// A list wanted of lists, and the list those are parts of.
fn parts(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let part = element_of(wanted)?;
    element_of(part)?;
    Some(vec![value(part), Slot::Index])
}

fn unzipped(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (left, right) = pair_of(wanted)?;
    let pair = Ty::Tuple(vec![element_of(left)?.clone(), element_of(right)?.clone()]);
    Some(vec![list_of(&pair)])
}

fn joined(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let is_joined = *wanted == Ty::Str || element_of(wanted).is_some();
    is_joined.then(|| vec![list_of(wanted), value(wanted)])
}

/// The element with the least or the most of what a lambda returns.
#[expect(clippy::unnecessary_wraps, reason = "every entry has this signature")]
fn on_key(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let key = types.key(Container::Sorted);
    let key = Slot::Lambda(vec![wanted.clone()], key);
    Some(vec![list_of(wanted), key, value(wanted)])
}

fn sorted_on(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let key = types.key(Container::Sorted);
    let key = Slot::Lambda(vec![element_of(wanted)?.clone()], key);
    Some(vec![value(wanted), key])
}

/// An element of a list as a `Result`, with an error of the program's own.
fn at_end(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![list_of(value_of(wanted)?), Slot::Value(Ty::Fault)])
}

fn at_index(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let held = value_of(wanted)?;
    Some(vec![list_of(held), Slot::Index, Slot::Value(Ty::Fault)])
}

fn searched(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let held = value_of(wanted)?;
    let test = Slot::Lambda(vec![held.clone()], Ty::Bool);
    Some(vec![list_of(held), test, Slot::Value(Ty::Fault)])
}

fn both(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let held = value_of(wanted)?.clone();
    let (left, right) = (types.element(), types.element());
    let change = Slot::Lambda(vec![left.clone(), right.clone()], held);
    let results = [left, right].map(|held| Slot::Value(Ty::result(held)));
    Some(results.into_iter().chain([change]).collect())
}

fn error_changed(wanted: &Ty, _: &mut Types<'_>, to: &Ty) -> Option<Vec<Slot>> {
    value_of(wanted)?;
    let change = Slot::Lambda(vec![Ty::Fault], to.clone());
    Some(vec![value(wanted), change])
}

fn error_set(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    value_of(wanted)?;
    Some(vec![value(wanted), Slot::Value(Ty::Fault)])
}

/// A piece of a string, or another where the string has none.
fn piece(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Str).then(|| vec![value(wanted), value(wanted), value(wanted)])
}

fn from_bytes(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Str).then(|| vec![list_of(&BYTE), value(wanted)])
}

fn of_bytes(wanted: &Ty, result: &Ty) -> Option<Vec<Slot>> {
    (wanted == result).then(|| vec![list_of(&BYTE)])
}

pub(super) const ENTRIES: &[Entry] = &[
    entry("{0}.blocks({1}).complete", parts),
    entry("{0}.blocks({1}).remainder", cut),
    growing("{0}.windows({1})", parts),
    entry("{0}.rotate_left({1})", cut),
    entry("{0}.rotate_right({1})", cut),
    entry("{0}.unzip()", unzipped),
    growing("{0}.join({1})", joined),
    entry("{0}.min_on({1}).ok_or({2})", on_key),
    entry("{0}.max_on({1}).ok_or({2})", on_key),
    entry("{0}.sort_on({1})", sorted_on),
    entry("{0}.bisect({1})", |wanted, types| {
        tested(wanted, types, &Ty::Nat)
    }),
    entry("{0}.first().set_error({1})", at_end),
    entry("{0}.last().set_error({1})", at_end),
    entry("{0}.get({1}).set_error({2})", at_index),
    entry("{0}.find({1}).set_error({2})", searched),
    entry("{0}.map2({1}, {2})", both),
    entry("{0}.map_error({1})", |wanted, types| {
        error_changed(wanted, types, &Ty::Fault)
    }),
    entry("{0}.or_else({1})", |wanted, types| {
        error_changed(wanted, types, wanted)
    }),
    entry("{0}.set_error({1})", error_set),
    entry("{0}.error_or({1})", |wanted, types| {
        let held = types.element();
        let is_fault = *wanted == Ty::Fault;
        is_fault.then(|| vec![Slot::Value(Ty::result(held)), value(wanted)])
    }),
    entry("{0}.is_error()", |wanted, types| {
        let held = types.element();
        (*wanted == Ty::Bool).then(|| vec![Slot::Value(Ty::result(held))])
    }),
    growing("{0}.pad_start({1})", text_counted),
    entry("{0}.split_once({1}).map(.before).ok_or({2})", piece),
    entry("{0}.split_once({1}).map(.after).ok_or({2})", piece),
    entry("{0}.words()", |wanted, _| {
        (*wanted == Ty::list(Ty::Str)).then(|| vec![Slot::Value(Ty::Str)])
    }),
    entry("{0}.to_utf8()", |wanted, _| {
        is_bytes(wanted).then(|| vec![Slot::Value(Ty::Str)])
    }),
    entry("Str.from_utf8({0}).ok_or({1})", from_bytes),
    entry("Str.from_ascii({0}).ok_or({1})", from_bytes),
    entry("Str.hex({0})", |wanted, _| of_bytes(wanted, &Ty::Str)),
    entry("Str.is_utf8({0})", |wanted, _| of_bytes(wanted, &Ty::Bool)),
    entry("Str.is_ascii({0})", |wanted, _| of_bytes(wanted, &Ty::Bool)),
];
