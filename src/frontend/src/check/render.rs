//! Prints types in errors as Faun code.
//!
//! When two large types are printed together, the parts that agree are replaced
//! by `…`, so that the difference is easy to find.

use super::ty::{Ty, View};
use super::unify::{Tag, entries, tags};
use crate::{Symbol, Symbols};
use faun_diagnostics::diagnostic::{DifferingPart, Types};
use faun_diagnostics::types::Rest;
use rustc_hash::FxHashMap as HashMap;

/// Types with at most this many characters are easy to read whole.
const SMALL: usize = 30;

const ELIDED: &str = "…";

pub(super) struct TypeNames<'a> {
    pub(super) symbols: &'a Symbols,
    /// The type variables of the signature that is being checked.
    pub(super) variables: HashMap<Symbol, Ty>,
    /// The variables to print as `a`, `b` and so on, in this order. Any other
    /// variable without a name is printed as `_`.
    pub(super) letters: Vec<Ty>,
}

impl<'a> TypeNames<'a> {
    pub(super) fn new(symbols: &'a Symbols) -> Self {
        Self {
            symbols,
            variables: HashMap::default(),
            letters: Vec::new(),
        }
    }

    fn letter(&self, variable: Ty) -> Option<String> {
        let at = self.letters.iter().position(|letter| *letter == variable)?;
        let letter = u8::try_from(at).ok().filter(|at| *at < 26);
        Some(letter.map_or_else(|| format!("t{at}"), |at| char::from(b'a' + at).to_string()))
    }

    pub(super) fn variable(&self, variable: Ty) -> Option<&'a str> {
        let named = self.variables.iter().find(|(_, ty)| **ty == variable);
        named.map(|(name, _)| self.symbols.text(*name))
    }
}

pub(super) struct TypePair {
    pub(super) expected: String,
    pub(super) found: String,
}

impl TypePair {
    fn is_small(&self) -> bool {
        is_small(&self.expected) && is_small(&self.found)
    }
}

pub(super) fn show(ty: impl Into<Ty>, names: &TypeNames<'_>) -> String {
    Printer { names, rests: None }.whole(ty.into())
}

pub(super) fn is_small(shown: &str) -> bool {
    shown.chars().count() <= SMALL
}

pub(super) fn show_pair(
    expected: impl Into<Ty>,
    found: impl Into<Ty>,
    names: &TypeNames<'_>,
) -> TypePair {
    let (expected, found) = (expected.into(), found.into());
    let whole = numbered_if_alike(expected, found, names, |printer, ty, _| printer.whole(ty));
    if whole.is_small() || !differ(expected, found) {
        return whole;
    }
    numbered_if_alike(expected, found, names, |printer, ty, other| {
        printer.against(ty, Some(other))
    })
}

/// Returns both types as text. If they are large, this includes the part where
/// they differ.
pub(super) fn show_mismatch(
    expected: impl Into<Ty>,
    found: impl Into<Ty>,
    names: &TypeNames<'_>,
) -> Types {
    let (wanted, given) = (expected.into(), found.into());
    let whole = numbered_if_alike(wanted, given, names, |printer, ty, _| printer.whole(ty));
    let differing = (!whole.is_small())
        .then(|| differing_part(wanted, given))
        .flatten()
        .and_then(|part| part.shown(names));
    let TypePair { expected, found } = show_pair(wanted, given, names);
    Types {
        expected,
        found,
        differing,
    }
}

/// The innermost field in which two types differ.
struct DifferingField {
    name: Symbol,
    expected: Ty,
    found: Ty,
    is_whole_difference: bool,
}

impl DifferingField {
    fn shown(&self, names: &TypeNames<'_>) -> Option<DifferingPart> {
        let types = show_pair(self.expected, self.found, names);
        let name = names.symbols.text(self.name);
        (types.expected != types.found).then(|| DifferingPart {
            expected: format!("{name}: {}", types.expected),
            found: format!("{name}: {}", types.found),
            is_whole_difference: self.is_whole_difference,
        })
    }
}

fn differing_part(expected: Ty, found: Ty) -> Option<DifferingField> {
    if let (View::Record(xs, x), View::Record(ys, y)) = (expected.view(), found.view()) {
        let (wanted, given) = (Row::new(entries(xs), x), Row::new(entries(ys), y));
        let mut differing = xs.iter().filter_map(|&(name, expected)| {
            let (_, found) = ys.iter().find(|(other, _)| *other == name)?;
            differ(expected, *found).then_some((name, expected, *found))
        });
        let (name, expected, found) = differing.next()?;
        let is_only = differing.next().is_none()
            && !wanted.tail_differs(&given)
            && xs.iter().all(|(name, _)| given.has(*name))
            && ys.iter().all(|(name, _)| wanted.has(*name));
        let mut part = differing_part(expected, found).unwrap_or(DifferingField {
            name,
            expected,
            found,
            is_whole_difference: true,
        });
        part.is_whole_difference &= is_only;
        return Some(part);
    }
    let is_alike = match (expected.view(), found.view()) {
        (View::Named(a, xs), View::Named(b, ys)) => a == b && xs.len() == ys.len(),
        (View::Tuple(xs), View::Tuple(ys)) | (View::Function(xs, _), View::Function(ys, _)) => {
            xs.len() == ys.len()
        }
        _ => false,
    };
    if !is_alike {
        return None;
    }
    let pairs = expected.parts().into_iter().zip(found.parts());
    let differing: Vec<_> = pairs.filter(|(x, y)| differ(*x, *y)).collect();
    let mut part = differing.iter().find_map(|(x, y)| differing_part(*x, *y))?;
    part.is_whole_difference &= differing.len() == 1;
    Some(part)
}

/// Prints two types. If they look the same, prints them again with numbers on
/// their rigid tails, such as `*1` and `*2`.
fn numbered_if_alike(
    expected: Ty,
    found: Ty,
    names: &TypeNames<'_>,
    print: impl Fn(&Printer<'_>, Ty, Ty) -> String,
) -> TypePair {
    let pair = |rests: Option<&[u32]>| {
        let printer = Printer { names, rests };
        TypePair {
            expected: print(&printer, expected, found),
            found: print(&printer, found, expected),
        }
    };
    let plain = pair(None);
    if plain.expected != plain.found {
        return plain;
    }
    let mut rests = Vec::new();
    rigid_rests(expected, &mut rests);
    rigid_rests(found, &mut rests);
    pair(Some(&rests))
}

/// Returns the kind of thing that the first `*` in `ty` stands for: more tags
/// or more fields.
pub(super) fn rigid_rest(ty: Ty) -> Rest {
    fn first(ty: Ty) -> Option<Rest> {
        match ty.view() {
            View::Variants(_, Some(tail)) if matches!(tail.view(), View::Rigid(_)) => {
                Some(Rest::Tags)
            }
            View::Record(_, Some(tail)) if matches!(tail.view(), View::Rigid(_)) => {
                Some(Rest::Fields)
            }
            _ => ty.parts().into_iter().find_map(first),
        }
    }
    first(ty).unwrap_or(Rest::Fields)
}

fn rigid_rests(ty: Ty, rests: &mut Vec<u32>) {
    let tail = match ty.view() {
        View::Variants(_, tail) | View::Record(_, tail) => tail,
        _ => None,
    };
    if let Some(View::Rigid(rest)) = tail.map(Ty::view)
        && !rests.contains(&rest)
    {
        rests.push(rest);
    }
    for part in ty.parts() {
        rigid_rests(part, rests);
    }
}

/// Returns whether two types differ. An unknown type agrees with every other.
pub(super) fn differ(a: Ty, b: Ty) -> bool {
    match (a.view(), b.view()) {
        _ if a == b => false,
        (View::Var(_), _) | (_, View::Var(_)) => false,
        (View::Named(a, xs), View::Named(b, ys)) => a != b || any_differ(xs, ys),
        (View::Tuple(xs), View::Tuple(ys)) => any_differ(xs, ys),
        (View::Function(xs, x), View::Function(ys, y)) => any_differ(xs, ys) || differ(x, y),
        (View::Record(xs, x), View::Record(ys, y)) => {
            rows_differ(&Row::new(entries(xs), x), &Row::new(entries(ys), y))
        }
        (View::Variants(xs, x), View::Variants(ys, y)) => {
            rows_differ(&Row::new(tags(xs), x), &Row::new(tags(ys), y))
        }
        _ => true,
    }
}

fn any_differ(xs: &[Ty], ys: &[Ty]) -> bool {
    xs.len() != ys.len() || xs.iter().zip(ys).any(|(x, y)| differ(*x, *y))
}

struct Row {
    entries: Vec<Tag>,
    tail: Option<Ty>,
}

impl Row {
    const fn new(entries: Vec<Tag>, tail: Option<Ty>) -> Self {
        Self { entries, tail }
    }

    fn find(&self, name: Symbol) -> Option<&'static [Ty]> {
        self.entries
            .iter()
            .find(|(found, _)| *found == name)
            .map(|(_, fields)| *fields)
    }

    fn lacks(&self, (name, fields): Tag) -> bool {
        self.find(name)
            .map_or_else(|| !self.is_unfinished(), |found| any_differ(found, fields))
    }

    fn has(&self, name: Symbol) -> bool {
        self.is_unfinished() || self.find(name).is_some()
    }

    fn is_unfinished(&self) -> bool {
        matches!(self.tail.map(Ty::view), Some(View::Var(_)))
    }

    fn tail_differs(&self, other: &Self) -> bool {
        !self.is_unfinished() && !other.is_unfinished() && self.tail != other.tail
    }
}

fn rows_differ(a: &Row, b: &Row) -> bool {
    a.tail_differs(b)
        || a.entries.iter().any(|entry| b.lacks(*entry))
        || b.entries.iter().any(|entry| a.lacks(*entry))
}

struct Printer<'a> {
    names: &'a TypeNames<'a>,
    /// The rigid tails to number.
    rests: Option<&'a [u32]>,
}

impl Printer<'_> {
    fn whole(&self, ty: Ty) -> String {
        self.against(ty, None)
    }

    fn part(&self, ty: Ty, other: Option<Ty>) -> String {
        match other {
            Some(other) if !differ(ty, other) => ELIDED.to_owned(),
            _ => self.against(ty, other),
        }
    }

    fn parts(&self, types: &[Ty], others: Option<&[Ty]>) -> String {
        let others = others.filter(|others| others.len() == types.len());
        let shown: Vec<_> = types
            .iter()
            .enumerate()
            .map(|(at, ty)| self.part(*ty, others.map(|others| others[at])))
            .collect();
        shown.join(", ")
    }

    /// Prints `ty`, with `…` for each part that agrees with `other`.
    fn against(&self, ty: Ty, other: Option<Ty>) -> String {
        let other = other.map(Ty::view);
        match ty.view() {
            // An inference variable has no name in the source.
            View::Var(_) => self.names.letter(ty).unwrap_or_else(|| "_".to_owned()),
            View::Rigid(_) => self.names.variable(ty).map_or_else(
                || self.names.letter(ty).unwrap_or_else(|| "_".to_owned()),
                str::to_owned,
            ),
            View::Named(name, []) => self.names.symbols.spelling(name).to_owned(),
            View::Named(name, arguments) => {
                let others = match other {
                    Some(View::Named(other, others)) if other == name => Some(others),
                    _ => None,
                };
                let arguments = self.parts(arguments, others);
                format!("{}({arguments})", self.names.symbols.spelling(name))
            }
            View::Function(parameters, result) => {
                let (others, other_result) = match other {
                    Some(View::Function(others, result)) => (Some(others), Some(result)),
                    _ => (None, None),
                };
                let shown = self.parts(parameters, others);
                let result = self.part(result, other_result);
                let arrow = ty.arrow().text();
                match parameters {
                    // Keep parentheses around a lone tuple or function parameter
                    // to avoid changing how it parses.
                    [one] if !matches!(one.view(), View::Tuple(_) | View::Function(..)) => {
                        format!("{shown} {arrow} {result}")
                    }
                    _ => format!("({shown}) {arrow} {result}"),
                }
            }
            View::Variants(row, tail) => {
                let other = match other {
                    Some(View::Variants(others, tail)) => Some(Row::new(tags(others), tail)),
                    _ => None,
                };
                let row = self.row(Row::new(tags(row), tail), other.as_ref(), |name, fields| {
                    let name = self.names.symbols.spelling(name);
                    fields.map_or_else(|| name.to_owned(), |fields| format!("{name}({fields})"))
                });
                format!("[{row}]")
            }
            View::Record(row, tail) => {
                let other = match other {
                    Some(View::Record(others, tail)) => Some(Row::new(entries(others), tail)),
                    _ => None,
                };
                let row = Row::new(entries(row), tail);
                let row = self.row(row, other.as_ref(), |name, field| {
                    let field = field.expect("a record's field has a type");
                    format!("{}: {field}", self.names.symbols.text(name))
                });
                format!("{{{row}}}")
            }
            View::Tuple(members) => {
                let others = match other {
                    Some(View::Tuple(others)) => Some(others),
                    _ => None,
                };
                format!("({})", self.parts(members, others))
            }
        }
    }

    fn row(
        &self,
        mut row: Row,
        other: Option<&Row>,
        entry: impl Fn(Symbol, Option<String>) -> String,
    ) -> String {
        self.names.symbols.sort_named(&mut row.entries);
        let is_shown = |shown: &&Tag| other.is_none_or(|other| other.lacks(**shown));
        let mut shown: Vec<_> = row
            .entries
            .iter()
            .filter(is_shown)
            .map(|&(name, fields)| {
                let others = other.and_then(|other| other.find(name));
                let fields = (!fields.is_empty()).then(|| self.parts(fields, others));
                entry(name, fields)
            })
            .collect();
        let shows_tail = other.is_none_or(|other| row.tail_differs(other));
        if shown.len() < row.entries.len() || (!shows_tail && row.tail.is_some()) {
            shown.push(ELIDED.to_owned());
        }
        if shows_tail {
            shown.extend(self.tail(row.tail));
        }
        shown.join(", ")
    }

    fn tail(&self, tail: Option<Ty>) -> Option<String> {
        match (tail.map(Ty::view), self.rests) {
            (Some(View::Var(_)), _) | (Some(View::Rigid(_)), None) => Some("*".to_owned()),
            (Some(View::Rigid(rest)), Some(rests)) => {
                let at = rests.iter().position(|listed| *listed == rest)?;
                Some(if rests.len() == 1 {
                    "*".to_owned()
                } else {
                    format!("*{}", at + 1)
                })
            }
            _ => None,
        }
    }
}
