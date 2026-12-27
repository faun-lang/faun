//! The table of library functions and operators that the generator calls. To
//! add one, write an entry with its source text and a function that returns its
//! operands for a wanted type.

mod containers;
mod floats;
mod lists;
mod numbers;

use crate::program::{Container, Declared, Float, Ty, Word};
use crate::rng::Rng;

/// An operand of an entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Slot {
    Value(Ty),
    /// A lambda with these parameter types and this result type.
    Lambda(Vec<Ty>, Ty),
    /// A length to build: small enough that the program ends.
    Count,
    /// A position in a list, often at or past its end.
    Index,
    /// A number of bits to shift or rotate by.
    Amount,
}

/// How long a call's result can be, compared with its operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Growth {
    Same,
    /// The result can be longer than every operand together.
    Grows,
}

/// Whether a call returns its first operand, a list, with one element replaced.
/// A program may rule out such calls for some list types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Replaces {
    Nothing,
    Element,
}

pub(crate) struct Entry {
    /// The source of the call. `{0}` and `{1}` are its operands, and `{T}` is
    /// its type.
    pub(crate) template: &'static str,
    pub(crate) growth: Growth,
    pub(crate) replaces: Replaces,
    /// Returns the operands of a call that returns `wanted`, or `None` if the
    /// entry can't return that type.
    pub(crate) operands: fn(&Ty, &mut Types<'_>) -> Option<Vec<Slot>>,
}

/// Chooses the types an entry leaves open, such as a mapped list's elements.
pub(crate) struct Types<'a> {
    pub(crate) rng: &'a mut Rng,
    /// The types the program declares.
    pub(crate) declared: &'a [Declared],
    pub(crate) palette: Palette,
}

/// Which of the types that few programs need a program has.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Palette {
    pub(crate) containers: bool,
    pub(crate) floats: bool,
    /// Whether what is generated is for any type, [`Ty::Open`].
    pub(crate) open: bool,
}

impl Types<'_> {
    pub(crate) fn word(&mut self) -> Word {
        *self.rng.pick(&Word::ALL)
    }

    pub(crate) fn number(&mut self) -> Ty {
        if self.rng.chance(45) {
            Ty::Nat
        } else {
            Ty::Word(self.word())
        }
    }

    /// Any type, nested at most `depth` deep.
    pub(crate) fn any(&mut self, depth: usize) -> Ty {
        if self.palette.open && self.rng.chance(25) {
            return Ty::Open;
        }
        if self.palette.floats && self.rng.chance(14) {
            return Ty::Float(self.float());
        }
        if self.palette.containers && depth > 0 && self.rng.chance(12) {
            return self.held(depth - 1);
        }
        let named = 12 * usize::from(!self.declared.is_empty());
        let nested = usize::from(depth > 0);
        let weights = [
            30,
            26,
            8,
            named,
            14 * nested,
            7 * nested,
            5 * nested,
            6,
            8,
            6 * nested,
        ];
        match self.rng.weighted(&weights) {
            0 => Ty::Nat,
            1 => Ty::Word(self.word()),
            2 => Ty::Bool,
            3 => Ty::Named(self.rng.below(self.declared.len())),
            4 => Ty::list(self.any(depth - 1)),
            5 => self.tuple(depth - 1),
            6 => Ty::result(self.any(depth - 1)),
            7 => Ty::Int,
            8 => Ty::Str,
            _ => {
                let fields = 1 + self.rng.below(4);
                Ty::Record((0..fields).map(|_| self.any(depth - 1)).collect())
            }
        }
    }

    fn tuple(&mut self, depth: usize) -> Ty {
        let parts = 2 + self.rng.below(2);
        Ty::Tuple((0..parts).map(|_| self.any(depth)).collect())
    }

    /// A map, whose values nest at most `depth` deep, or a set.
    fn held(&mut self, depth: usize) -> Ty {
        let container = self.container();
        let key = self.key(container);
        if self.rng.chance(55) {
            Ty::map(container, key, self.any(depth))
        } else {
            Ty::set(container, key)
        }
    }

    pub(crate) fn element(&mut self) -> Ty {
        self.any(1)
    }

    pub(crate) fn float(&mut self) -> Float {
        *self.rng.pick(&[Float::F32, Float::F64])
    }

    pub(crate) fn container(&mut self) -> Container {
        *self.rng.pick(&[Container::Inserted, Container::Sorted])
    }

    /// A type that can be a key of `container`.
    pub(crate) fn key(&mut self, container: Container) -> Ty {
        for _ in 0..4 {
            let key = match self.rng.below(12) {
                0..=2 => self.number(),
                3..=5 => Ty::Str,
                6 => Ty::Int,
                7 => Ty::Tuple(vec![self.number(), Ty::Str]),
                _ => self.any(1),
            };
            if key.is_key(container, self.declared) {
                return key;
            }
        }
        Ty::Nat
    }
}

const fn entry(
    template: &'static str,
    operands: fn(&Ty, &mut Types<'_>) -> Option<Vec<Slot>>,
) -> Entry {
    Entry {
        template,
        growth: Growth::Same,
        replaces: Replaces::Nothing,
        operands,
    }
}

const fn replacing(
    template: &'static str,
    operands: fn(&Ty, &mut Types<'_>) -> Option<Vec<Slot>>,
) -> Entry {
    Entry {
        template,
        growth: Growth::Same,
        replaces: Replaces::Element,
        operands,
    }
}

const fn growing(
    template: &'static str,
    operands: fn(&Ty, &mut Types<'_>) -> Option<Vec<Slot>>,
) -> Entry {
    Entry {
        template,
        growth: Growth::Grows,
        replaces: Replaces::Nothing,
        operands,
    }
}

fn value(ty: &Ty) -> Slot {
    Slot::Value(ty.clone())
}

fn list_of(ty: &Ty) -> Slot {
    Slot::Value(Ty::list(ty.clone()))
}

fn arithmetic(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    wanted
        .is_number()
        .then(|| vec![value(wanted), value(wanted)])
}

fn natural(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Nat).then(|| vec![value(wanted), value(wanted)])
}

fn natural_shift(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Nat).then(|| vec![value(wanted), Slot::Amount])
}

fn word_shift(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Word(_)).then(|| vec![value(wanted), Slot::Amount])
}

fn word_unary(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Word(_)).then(|| vec![value(wanted)])
}

fn word_count(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Nat).then(|| vec![Slot::Value(Ty::Word(types.word()))])
}

fn wrapped(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Word(_)).then(|| vec![Slot::Value(Ty::Word(types.word()))])
}

fn narrowed(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Word(_)).then(|| vec![Slot::Value(Ty::Nat)])
}

fn widened_from(wanted: &Ty, narrow: Word) -> Option<Vec<Slot>> {
    let Ty::Word(wide) = wanted else { return None };
    (wide.bits() > narrow.bits()).then(|| vec![Slot::Value(Ty::Word(narrow))])
}

fn fitted(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Word(_)).then(|| vec![Slot::Value(Ty::Nat), value(wanted)])
}

fn compared(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let number = match types.rng.below(6) {
        0 => Ty::Int,
        1 => Ty::Str,
        2 => types.key(Container::Sorted),
        _ => types.number(),
    };
    (*wanted == Ty::Bool).then(|| vec![value(&number), value(&number)])
}

fn equated(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let any = types.any(2);
    (*wanted == Ty::Bool).then(|| vec![value(&any), value(&any)])
}

fn logical(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Bool).then(|| vec![value(wanted), value(wanted)])
}

fn negated(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Bool).then(|| vec![value(wanted)])
}

/// A list of any type, for a call that only counts elements.
fn of_any_list(wanted: &Ty, types: &mut Types<'_>, result: &Ty) -> Option<Vec<Slot>> {
    let element = types.element();
    (wanted == result).then(|| vec![list_of(&element)])
}

fn tested(wanted: &Ty, types: &mut Types<'_>, result: &Ty) -> Option<Vec<Slot>> {
    let element = types.element();
    let test = Slot::Lambda(vec![element.clone()], Ty::Bool);
    (wanted == result).then(|| vec![list_of(&element), test])
}

fn summed(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let is_added = wanted.is_number() || matches!(wanted, Ty::Int | Ty::Float(_));
    is_added.then(|| vec![list_of(wanted)])
}

fn smallest(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    wanted
        .is_key(Container::Sorted, types.declared)
        .then(|| vec![list_of(wanted), value(wanted)])
}

#[expect(clippy::unnecessary_wraps, reason = "every entry has this signature")]
fn element_at(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![list_of(wanted), Slot::Index, value(wanted)])
}

#[expect(clippy::unnecessary_wraps, reason = "every entry has this signature")]
fn end_of(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![list_of(wanted), value(wanted)])
}

#[expect(clippy::unnecessary_wraps, reason = "every entry has this signature")]
fn found(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let test = Slot::Lambda(vec![wanted.clone()], Ty::Bool);
    Some(vec![list_of(wanted), test, value(wanted)])
}

#[expect(clippy::unnecessary_wraps, reason = "every entry has this signature")]
fn unwrapped(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![Slot::Value(Ty::result(wanted.clone())), value(wanted)])
}

#[expect(clippy::unnecessary_wraps, reason = "every entry has this signature")]
fn selected(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![Slot::Value(Ty::Bool), value(wanted), value(wanted)])
}

fn element_of(wanted: &Ty) -> Option<&Ty> {
    match wanted {
        Ty::List(element) => Some(element),
        _ => None,
    }
}

fn ranged(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (element_of(wanted)? == &Ty::Nat).then(|| vec![Slot::Count])
}

fn repeated(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![value(element_of(wanted)?), Slot::Count])
}

fn mapped(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let from = types.element();
    let change = Slot::Lambda(vec![from.clone()], element_of(wanted)?.clone());
    Some(vec![list_of(&from), change])
}

fn mapped_pairs(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (left, right) = (types.element(), types.element());
    let change = Slot::Lambda(
        vec![left.clone(), right.clone()],
        element_of(wanted)?.clone(),
    );
    Some(vec![list_of(&left), list_of(&right), change])
}

fn flat_mapped(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    element_of(wanted)?;
    let from = types.element();
    let change = Slot::Lambda(vec![from.clone()], wanted.clone());
    Some(vec![list_of(&from), change])
}

fn flattened(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    element_of(wanted)?;
    Some(vec![list_of(wanted)])
}

fn kept(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let test = Slot::Lambda(vec![element_of(wanted)?.clone()], Ty::Bool);
    Some(vec![value(wanted), test])
}

fn with_element(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![value(wanted), value(element_of(wanted)?)])
}

fn joined(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    element_of(wanted)?;
    Some(vec![value(wanted), value(wanted)])
}

fn same_list(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    element_of(wanted)?;
    Some(vec![value(wanted)])
}

fn sorted(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let is_ordered = element_of(wanted)?.is_key(Container::Sorted, types.declared);
    is_ordered.then(|| vec![value(wanted)])
}

fn cut(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    element_of(wanted)?;
    Some(vec![value(wanted), Slot::Index])
}

fn sliced(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    element_of(wanted)?;
    Some(vec![value(wanted), Slot::Index, Slot::Index])
}

fn replaced(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![value(wanted), Slot::Index, value(element_of(wanted)?)])
}

fn updated(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let element = element_of(wanted)?;
    let change = Slot::Lambda(vec![element.clone()], element.clone());
    Some(vec![value(wanted), Slot::Index, change])
}

fn pair_of(wanted: &Ty) -> Option<(&Ty, &Ty)> {
    match wanted {
        Ty::Tuple(parts) if parts.len() == 2 => Some((&parts[0], &parts[1])),
        _ => None,
    }
}

fn zipped(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (left, right) = pair_of(element_of(wanted)?)?;
    Some(vec![list_of(left), list_of(right)])
}

fn enumerated(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (index, element) = pair_of(element_of(wanted)?)?;
    (*index == Ty::Nat).then(|| vec![list_of(element)])
}

fn halves(wanted: &Ty) -> Option<&Ty> {
    let (left, right) = pair_of(wanted)?;
    (left == right && element_of(left).is_some()).then_some(left)
}

fn split(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    Some(vec![value(halves(wanted)?), Slot::Index])
}

fn partitioned(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let list = halves(wanted)?;
    let test = Slot::Lambda(vec![element_of(list)?.clone()], Ty::Bool);
    Some(vec![value(list), test])
}

fn taken_out(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let (element, list) = pair_of(wanted)?;
    (element_of(list)? == element).then(|| vec![value(list), Slot::Index, value(element)])
}

fn swapped(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    element_of(wanted)?;
    Some(vec![value(wanted), Slot::Index, Slot::Index])
}

fn value_of(wanted: &Ty) -> Option<&Ty> {
    match wanted {
        Ty::Result(value) => Some(value),
        _ => None,
    }
}

fn mapped_ok(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let from = types.element();
    let change = Slot::Lambda(vec![from.clone()], value_of(wanted)?.clone());
    Some(vec![Slot::Value(Ty::result(from)), change])
}

fn chained(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    value_of(wanted)?;
    let from = types.element();
    let next = Slot::Lambda(vec![from.clone()], wanted.clone());
    Some(vec![Slot::Value(Ty::result(from)), next])
}

fn either(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    value_of(wanted)?;
    Some(vec![value(wanted), value(wanted)])
}

fn each_mapped(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let to = element_of(value_of(wanted)?)?;
    let from = types.element();
    let change = Slot::Lambda(vec![from.clone()], Ty::result(to.clone()));
    Some(vec![list_of(&from), change])
}

fn integer(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Int).then(|| vec![value(wanted), value(wanted)])
}

fn integer_unary(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Int).then(|| vec![value(wanted)])
}

fn of_integer(wanted: &Ty, _: &mut Types<'_>, result: &Ty) -> Option<Vec<Slot>> {
    (wanted == result).then(|| vec![Slot::Value(Ty::Int)])
}

fn text(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Str).then(|| vec![value(wanted), value(wanted)])
}

fn text_unary(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Str).then(|| vec![value(wanted)])
}

fn text_counted(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    (*wanted == Ty::Str).then(|| vec![value(wanted), Slot::Count])
}

fn of_text(wanted: &Ty, _: &mut Types<'_>, result: &Ty) -> Option<Vec<Slot>> {
    (wanted == result).then(|| vec![Slot::Value(Ty::Str)])
}

fn of_texts(wanted: &Ty, _: &mut Types<'_>, result: &Ty) -> Option<Vec<Slot>> {
    (wanted == result).then(|| vec![Slot::Value(Ty::Str), Slot::Value(Ty::Str)])
}

/// A record whose field `at` has the wanted type. The other fields have random
/// types.
fn field_read(wanted: &Ty, types: &mut Types<'_>, at: usize) -> Vec<Slot> {
    let fields = (0..=at + types.rng.below(2))
        .map(|field| {
            if field == at {
                wanted.clone()
            } else {
                types.any(1)
            }
        })
        .collect();
    vec![Slot::Value(Ty::Record(fields))]
}

/// The wanted record, and a new value for its field `at`.
fn field_update(wanted: &Ty, _: &mut Types<'_>, at: usize) -> Option<Vec<Slot>> {
    let Ty::Record(fields) = wanted else {
        return None;
    };
    Some(vec![value(wanted), value(fields.get(at)?)])
}

/// The wanted record, whose first field is also a record, and a new value for
/// the first field of that inner record.
fn path_update(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    let Ty::Record(fields) = wanted else {
        return None;
    };
    let Some(Ty::Record(inner)) = fields.first() else {
        return None;
    };
    Some(vec![value(wanted), value(inner.first()?)])
}

/// A value of any type, for a call that returns it as a string.
fn stringified(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let shown = types.any(1);
    (*wanted == Ty::Str).then(|| vec![value(&shown)])
}

/// One of the library's entries.
pub(crate) fn any_entry(rng: &mut Rng) -> &'static Entry {
    let mut at = rng.below(TABLES.iter().map(|table| table.len()).sum());
    for table in TABLES {
        match table.get(at) {
            Some(entry) => return entry,
            None => at -= table.len(),
        }
    }
    unreachable!("the number is below the number of entries")
}

pub(crate) const TABLES: [&[Entry]; 5] = [
    ENTRIES,
    containers::ENTRIES,
    floats::ENTRIES,
    lists::ENTRIES,
    numbers::ENTRIES,
];

const ENTRIES: &[Entry] = &[
    entry("({0} + {1})", arithmetic),
    entry("({0} - {1})", arithmetic),
    entry("({0} * {1})", arithmetic),
    entry("({0} / {1})", arithmetic),
    entry("({0} % {1})", arithmetic),
    entry("({0} & {1})", arithmetic),
    entry("({0} | {1})", arithmetic),
    entry("({0} ^ {1})", arithmetic),
    entry("{0}.min({1})", arithmetic),
    entry("{0}.max({1})", arithmetic),
    entry("{0}.distance({1})", arithmetic),
    entry("{0}.gcd({1})", natural),
    entry("{0}.shift_left({1})", natural_shift),
    entry("{0}.shift_right({1})", natural_shift),
    entry("{0}.pow({1} % 4)", natural),
    entry("({0} << {1})", word_shift),
    entry("({0} >> {1})", word_shift),
    entry("{0}.rotate_left({1})", word_shift),
    entry("{0}.rotate_right({1})", word_shift),
    entry("{0}.not()", word_unary),
    entry("{0}.count_ones()", word_count),
    entry("{0}.leading_zeros()", word_count),
    entry("{0}.trailing_zeros()", word_count),
    entry("{0}.to_nat()", word_count),
    entry("{0}.to_nat()", |wanted, _| {
        (*wanted == Ty::Nat).then(|| vec![Slot::Value(Ty::Bool)])
    }),
    entry("{T}.wrap({0})", wrapped),
    entry("{T}.wrap({0})", narrowed),
    entry("{T}.wrap({0})", narrowed),
    entry("{T}.of_u8({0})", |wanted, _| widened_from(wanted, Word::U8)),
    entry("{T}.of_u16({0})", |wanted, _| {
        widened_from(wanted, Word::U16)
    }),
    entry("{T}.from_nat({0}).ok_or({1})", fitted),
    entry("({0} == {1})", equated),
    entry("({0} != {1})", equated),
    entry("({0} < {1})", compared),
    entry("({0} <= {1})", compared),
    entry("({0} > {1})", compared),
    entry("({0} >= {1})", compared),
    entry("({0} & {1})", logical),
    entry("({0} | {1})", logical),
    entry("({0} ^ {1})", logical),
    entry("(!{0})", negated),
    entry("{0}.size()", |wanted, types| {
        of_any_list(wanted, types, &Ty::Nat)
    }),
    entry("{0}.is_empty()", |wanted, types| {
        of_any_list(wanted, types, &Ty::Bool)
    }),
    entry("{0}.count({1})", |wanted, types| {
        tested(wanted, types, &Ty::Nat)
    }),
    entry("{0}.any({1})", |wanted, types| {
        tested(wanted, types, &Ty::Bool)
    }),
    entry("{0}.all({1})", |wanted, types| {
        tested(wanted, types, &Ty::Bool)
    }),
    entry("{0}.find_index({1}).ok_or(0)", |wanted, types| {
        tested(wanted, types, &Ty::Nat)
    }),
    entry("{0}.is_ok()", |wanted, types| {
        let value = types.element();
        (*wanted == Ty::Bool).then(|| vec![Slot::Value(Ty::result(value))])
    }),
    entry("{0}.contains({1})", |wanted, types| {
        let element = types.element();
        (*wanted == Ty::Bool).then(|| vec![list_of(&element), value(&element)])
    }),
    entry("{0}.sum()", summed),
    entry("{0}.min().ok_or({1})", smallest),
    entry("{0}.max().ok_or({1})", smallest),
    entry("{0}.get({1}).ok_or({2})", element_at),
    entry("{0}.get({1}).ok_or({2})", element_at),
    entry("{0}.first().ok_or({1})", end_of),
    entry("{0}.last().ok_or({1})", end_of),
    entry("{0}.find({1}).ok_or({2})", found),
    entry("{0}.ok_or({1})", unwrapped),
    entry("{0}.select({1}, {2})", selected),
    entry("List.range({0})", ranged),
    entry("List.repeat({0}, {1})", repeated),
    entry("{0}.map({1})", mapped),
    entry("{0}.map({1})", mapped),
    entry("{0}.map2({1}, {2})", mapped_pairs),
    growing("{0}.flat_map({1})", flat_mapped),
    growing("{0}.flatten()", flattened),
    entry("{0}.keep_if({1})", kept),
    entry("{0}.drop_if({1})", kept),
    entry("{0}.keep_while({1})", kept),
    entry("{0}.drop_while({1})", kept),
    entry("{0}.append({1})", with_element),
    entry("{0}.prepend({1})", with_element),
    entry("[{1}, *{0}]", with_element),
    growing("{0}.concat({1})", joined),
    entry("{0}.reverse()", same_list),
    entry("{0}.sort()", sorted),
    entry("{0}.keep({1})", cut),
    entry("{0}.drop({1})", cut),
    entry("{0}.slice({1}, {2})", sliced),
    entry("{0}.step_by({1})", cut),
    // These cut a list, often past its end, and then add an element.
    entry("[{2}, *{0}.drop({1})]", replaced),
    entry("{0}.drop({1}).prepend({2})", replaced),
    entry("{0}.drop({1}).append({2})", replaced),
    entry("{0}.keep({1}).append({2})", replaced),
    replacing("{0}.set({1}, {2})", replaced),
    replacing("{0}.update({1}, {2})", updated),
    entry("{0}.zip({1})", zipped),
    entry("{0}.with_index()", enumerated),
    entry("{0}.split_at({1})", split),
    entry("{0}.partition({1})", partitioned),
    replacing("{0}.replace({1}, {2})", taken_out),
    replacing("{0}.swap({1}, {2})", swapped),
    entry("{0}.map({1})", mapped_ok),
    entry("{0}.try_map({1})", chained),
    entry("({0} | {1})", either),
    entry("{0}.try_map({1})", each_mapped),
    entry("({0} + {1})", integer),
    entry("({0} - {1})", integer),
    entry("({0} * {1})", integer),
    entry("({0} / {1})", integer),
    entry("({0} % {1})", integer),
    entry("{0}.min({1})", integer),
    entry("{0}.max({1})", integer),
    entry("{0}.neg()", integer_unary),
    entry("{0}.pow({1} % 4)", |wanted, _| {
        (*wanted == Ty::Int).then(|| vec![value(wanted), Slot::Value(Ty::Nat)])
    }),
    entry("Int.of_nat({0})", |wanted, _| {
        (*wanted == Ty::Int).then(|| vec![Slot::Value(Ty::Nat)])
    }),
    entry("{0}.abs()", |wanted, types| {
        of_integer(wanted, types, &Ty::Nat)
    }),
    entry("{0}.is_negative()", |wanted, types| {
        of_integer(wanted, types, &Ty::Bool)
    }),
    growing("{0}.concat({1})", text),
    growing("{0}.repeat({1})", text_counted),
    growing("{0}.pad_end({1})", text_counted),
    entry("{0}.trim()", text_unary),
    entry("{0}.drop_prefix({1})", text),
    entry("{0}.drop_suffix({1})", text),
    entry("{0}.inspect()", stringified),
    entry("{0}.size()", |wanted, types| {
        of_text(wanted, types, &Ty::Nat)
    }),
    entry("{0}.is_empty()", |wanted, types| {
        of_text(wanted, types, &Ty::Bool)
    }),
    entry("{0}.starts_with({1})", |wanted, types| {
        of_texts(wanted, types, &Ty::Bool)
    }),
    entry("{0}.ends_with({1})", |wanted, types| {
        of_texts(wanted, types, &Ty::Bool)
    }),
    entry("{0}.split({1})", |wanted, types| {
        of_texts(wanted, types, &Ty::list(Ty::Str))
    }),
    entry("{0}.lines()", |wanted, types| {
        of_text(wanted, types, &Ty::list(Ty::Str))
    }),
    entry("{0}.a", |wanted, types| Some(field_read(wanted, types, 0))),
    entry("{0}.b", |wanted, types| Some(field_read(wanted, types, 1))),
    entry("{a: {1}, *{0}}", |wanted, types| {
        field_update(wanted, types, 0)
    }),
    entry("{b: {1}, *{0}}", |wanted, types| {
        field_update(wanted, types, 1)
    }),
    entry("{a.a: {1}, *{0}}", path_update),
];
