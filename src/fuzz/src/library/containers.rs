//! Maps and sets, in both orders. A program that has none never reads one.

use super::{Entry, Slot, Types, element_of, entry, growing, list_of, pair_of, value, value_of};
use crate::program::{Container, Ty};

const NAT: &Ty = &Ty::Nat;

/// A map with these values, where the program has maps.
fn map_to(held: &Ty, types: &mut Types<'_>) -> Option<(Ty, Ty)> {
    let container = types.palette.containers.then(|| types.container())?;
    let key = types.key(container);
    Some((Ty::map(container, key.clone(), held.clone()), key))
}

/// A map or a set, and its key, where the program has them.
fn keyed(types: &mut Types<'_>) -> Option<(Ty, Ty)> {
    let held = types.any(1);
    let (map, key) = map_to(&held, types)?;
    let Ty::Map(container, ..) = map else {
        return None;
    };
    if types.rng.chance(60) {
        return Some((map, key));
    }
    Some((Ty::set(container, key.clone()), key))
}

fn key_of(wanted: &Ty) -> Option<&Ty> {
    match wanted {
        Ty::Map(_, key, _) | Ty::Set(_, key) => Some(key),
        _ => None,
    }
}

fn parts_of(wanted: &Ty) -> Option<(&Ty, &Ty)> {
    match wanted {
        Ty::Map(_, key, held) => Some((key, held)),
        _ => None,
    }
}

fn is_in(wanted: &Ty, container: Container) -> bool {
    matches!(wanted, Ty::Map(found, ..) | Ty::Set(found, _) if *found == container)
}

/// What is read from a whole map or set: how many entries, or whether any.
fn asked(wanted: &Ty, types: &mut Types<'_>, result: &Ty) -> Option<Vec<Slot>> {
    let (keyed, _) = (wanted == result).then(|| keyed(types)).flatten()?;
    Some(vec![value(&keyed)])
}

fn contained(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (keyed, key) = (*wanted == Ty::Bool).then(|| keyed(types)).flatten()?;
    Some(vec![value(&keyed), value(&key)])
}

fn looked_up(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (map, key) = map_to(wanted, types)?;
    Some(vec![value(&map), value(&key), value(wanted)])
}

fn found(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (map, key) = map_to(value_of(wanted)?, types)?;
    Some(vec![value(&map), value(&key)])
}

fn inserted(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (key, held) = parts_of(wanted)?;
    Some(vec![value(wanted), value(key), value(held)])
}

/// The first entry of a new map, whose hash has a seed of its own.
fn seeded(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (key, held) = parts_of(wanted).filter(|_| is_in(wanted, Container::Inserted))?;
    let seed = Slot::Value(Ty::Word(crate::program::Word::U64));
    Some(vec![seed, value(key), value(held)])
}

fn updated(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (key, held) = parts_of(wanted)?;
    let change = Slot::Lambda(vec![held.clone()], held.clone());
    Some(vec![value(wanted), value(key), change])
}

fn updated_or(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (key, held) = parts_of(wanted)?;
    let change = Slot::Lambda(vec![held.clone()], held.clone());
    Some(vec![value(wanted), value(key), value(held), change])
}

fn removed(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![value(wanted), value(key_of(wanted)?)])
}

fn member(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let Ty::Set(_, key) = wanted else { return None };
    Some(vec![value(wanted), value(key)])
}

fn combined(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Set(..)).then(|| vec![value(wanted), value(wanted)])
}

fn mapped(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let Ty::Map(container, key, held) = wanted else {
        return None;
    };
    let from = types.element();
    let map = Ty::map(*container, (**key).clone(), from.clone());
    Some(vec![
        value(&map),
        Slot::Lambda(vec![from], (**held).clone()),
    ])
}

fn grouped(wanted: &Ty, container: Container) -> Option<Vec<Slot>> {
    let (key, held) = parts_of(wanted).filter(|_| is_in(wanted, container))?;
    let element = element_of(held)?;
    let key = Slot::Lambda(vec![element.clone()], key.clone());
    Some(vec![value(held), key])
}

fn counted(wanted: &Ty, container: Container) -> Option<Vec<Slot>> {
    let (key, held) = parts_of(wanted).filter(|_| is_in(wanted, container))?;
    (held == NAT).then(|| vec![list_of(key)])
}

/// A map whose keys, or a set whose members, are a list's elements.
fn keys(wanted: &Ty, types: &mut Types<'_>, of_map: bool) -> Option<Vec<Slot>> {
    let key = element_of(wanted)?;
    let container = types.palette.containers.then(|| types.container())?;
    if !key.is_key(container, types.declared) {
        return None;
    }
    let source = if of_map {
        Ty::map(container, key.clone(), types.any(1))
    } else {
        Ty::set(container, key.clone())
    };
    Some(vec![value(&source)])
}

/// A map whose entries are a list's pairs.
fn map_of(pairs: &Ty, types: &Types<'_>, container: Container) -> Option<(Ty, Ty)> {
    let (key, held) = pair_of(pairs)?;
    let is_key = types.palette.containers && key.is_key(container, types.declared);
    is_key.then(|| (Ty::map(container, key.clone(), held.clone()), key.clone()))
}

pub(super) const ENTRIES: &[Entry] = &[
    entry("{0}.size()", |wanted, types| asked(wanted, types, NAT)),
    entry("{0}.is_empty()", |wanted, types| {
        asked(wanted, types, &Ty::Bool)
    }),
    entry("{0}.contains({1})", contained),
    entry("{0}.get({1}).ok_or({2})", looked_up),
    entry("{0}.get({1}).set_error(Bad)", found),
    entry("{0}.insert({1}, {2})", inserted),
    entry("{0}.insert({1}, {2})", inserted),
    entry("Map.with_seed({0}).insert({1}, {2})", seeded),
    entry("{0}.update({1}, {2})", updated),
    entry("{0}.update_or({1}, {2}, {3})", updated_or),
    entry("{0}.remove({1})", removed),
    entry("{0}.insert({1})", member),
    growing("{0}.union({1})", combined),
    entry("{0}.intersection({1})", combined),
    entry("{0}.difference({1})", combined),
    entry("{0}.map_values({1})", mapped),
    entry("Map.grouped({0}, {1})", |wanted, _| {
        grouped(wanted, Container::Inserted)
    }),
    entry("SortedMap.grouped({0}, {1})", |wanted, _| {
        grouped(wanted, Container::Sorted)
    }),
    entry("Map.counted({0})", |wanted, _| {
        counted(wanted, Container::Inserted)
    }),
    entry("SortedMap.counted({0})", |wanted, _| {
        counted(wanted, Container::Sorted)
    }),
    entry("{0}.keys()", |wanted, types| keys(wanted, types, true)),
    entry("{0}.to_list()", |wanted, types| keys(wanted, types, false)),
    entry("{0}.values()", |wanted, types| {
        let (map, _) = map_to(element_of(wanted)?, types)?;
        Some(vec![value(&map)])
    }),
    entry("{0}.to_list()", |wanted, types| {
        let container = types.container();
        let (map, _) = map_of(element_of(wanted)?, types, container)?;
        Some(vec![value(&map)])
    }),
    entry("{0}.first().ok_or({1})", |wanted, types| {
        let (map, _) = map_of(wanted, types, Container::Sorted)?;
        Some(vec![value(&map), value(wanted)])
    }),
    entry("{0}.range_from({1})", |wanted, types| {
        let (map, key) = map_of(element_of(wanted)?, types, Container::Sorted)?;
        Some(vec![value(&map), value(&key)])
    }),
    entry("{0}.range({1}, {2})", |wanted, types| {
        let (map, key) = map_of(element_of(wanted)?, types, Container::Sorted)?;
        Some(vec![value(&map), value(&key), value(&key)])
    }),
    entry("{0}.range({1}, {2})", |wanted, types| {
        let key = element_of(wanted)?;
        let is_key = types.palette.containers && key.is_key(Container::Sorted, types.declared);
        let set = Ty::set(Container::Sorted, key.clone());
        is_key.then(|| vec![value(&set), value(key), value(key)])
    }),
];
