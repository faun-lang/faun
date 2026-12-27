//! What numbers have beyond their arithmetic: checked and signed steps,
//! conversions, texts, and orders used as values.

use super::{Entry, Slot, Types, entry, value};
use crate::program::{Container, Ty, Word};

const BYTE: Ty = Ty::Word(Word::U8);

fn either_integer(types: &mut Types<'_>) -> Ty {
    if types.rng.chance(25) {
        Ty::Int
    } else {
        types.number()
    }
}

fn is_integer(ty: &Ty) -> bool {
    ty.is_number() || *ty == Ty::Int
}

/// A number read from its text or its bytes.
fn read_from(wanted: &Ty, from: &Ty) -> Option<Vec<Slot>> {
    is_integer(wanted).then(|| vec![value(from), value(wanted)])
}

fn letter(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Bool).then(|| vec![value(&BYTE)])
}

fn letter_changed(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == BYTE).then(|| vec![value(wanted)])
}

fn ordered(wanted: &Ty, types: &mut Types<'_>, pairs: usize) -> Option<Vec<Slot>> {
    let slots = (0..pairs).flat_map(|_| {
        let key = types.key(Container::Sorted);
        [value(&key), value(&key)]
    });
    let slots = slots.collect();
    (*wanted == Ty::Bool).then_some(slots)
}

pub(super) const ENTRIES: &[Entry] = &[
    entry("{0}.checked_sub({1}).ok_or({2})", |wanted, _| {
        (*wanted == Ty::Nat).then(|| vec![value(wanted), value(wanted), value(wanted)])
    }),
    entry("{0}.checked_sub({1}).set_error({2})", |wanted, _| {
        let is_wanted = *wanted == Ty::result(Ty::Nat);
        is_wanted.then(|| {
            let fault = Slot::Value(Ty::Fault);
            vec![Slot::Value(Ty::Nat), Slot::Value(Ty::Nat), fault]
        })
    }),
    entry("{T}.from_str({0}).ok_or({1})", |wanted, _| {
        read_from(wanted, &Ty::Str)
    }),
    entry("{T}.from_utf8({0}).ok_or({1})", |wanted, _| {
        read_from(wanted, &Ty::list(BYTE))
    }),
    entry("Nat.from_int({0}).ok_or({1})", |wanted, _| {
        (*wanted == Ty::Nat).then(|| vec![Slot::Value(Ty::Int), value(wanted)])
    }),
    entry("{T}.wrap({0})", |wanted, _| {
        matches!(wanted, Ty::Word(_)).then(|| vec![Slot::Value(Ty::Int)])
    }),
    entry("{0}.to_int()", |wanted, types| {
        let from = either_integer(types);
        (*wanted == Ty::Int).then(|| vec![value(&from)])
    }),
    entry("{0}.distance({1})", |wanted, _| {
        (*wanted == Ty::Nat).then(|| vec![Slot::Value(Ty::Int), Slot::Value(Ty::Int)])
    }),
    entry("{0}.pow({1} % 70)", |wanted, _| {
        matches!(wanted, Ty::Word(_)).then(|| vec![value(wanted), Slot::Value(Ty::Nat)])
    }),
    entry("{T}.of_u32({0})", |wanted, _| {
        (*wanted == Ty::Word(Word::U64)).then(|| vec![Slot::Value(Ty::Word(Word::U32))])
    }),
    entry("{0}.is_ascii_digit()", letter),
    entry("{0}.is_ascii_letter()", letter),
    entry("{0}.is_ascii_lower()", letter),
    entry("{0}.is_ascii_upper()", letter),
    entry("{0}.to_ascii_lower()", letter_changed),
    entry("{0}.to_ascii_upper()", letter_changed),
    entry("({0}.compare({1}) is (Lt | Eq))", |wanted, types| {
        ordered(wanted, types, 1)
    }),
    entry(
        "{0}.compare({1}).or({2}.compare({3})).gt()",
        |wanted, types| ordered(wanted, types, 2),
    ),
];
