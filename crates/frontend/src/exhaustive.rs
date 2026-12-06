//! Whether each definition's clauses cover every value its parameters hold,
//! and each `is` with arms every value it tests.
//!
//! This runs on checked HIR, before specialization, so a generic definition
//! nothing calls is judged too: whether `[]` and `[x, *rest]` cover a list
//! does not depend on what the list holds. It is Maranget's usefulness
//! ("Warnings for pattern matching", 2007): the clauses cover everything
//! exactly when a row of wildcards after them would match nothing, and when
//! it would, what it matches are examples the diagnostic names: a few of
//! them, gathered by asking past the first, and how many more there are.
//!
//! A clause with a guard covers nothing here, since the guard may fail. A
//! place whose patterns take a list apart from its end, as a stack popped
//! from its end is, is judged as that list turned round, where every list
//! pattern there reads the same from either end.
//! Numerals match as the `Nat` and `Int` constructors they stand for, so
//! `0` and `Succ(n)` cover a `Nat`; numerals alone never do. A column whose
//! constructors belong to no declared type is not judged.
//!
//! Each column carries the type checking gave it, where it knows one, which
//! is what says which tags a tag row holds. A closed row is covered by its
//! tags. An open one kept a catch-all when checking closed the others, and
//! what a caller adds to it only the catch-all rows can match, so those
//! must cover the rest.

// Coverage reads patterns in cohesive exhaustive matches, which are kept
// whole so that a new kind of pattern shows where it is missed.
#![allow(clippy::too_many_lines)]

use crate::literal::{Notation, Sign};
use rustc_hash::FxHashMap as HashMap;

use num_bigint::BigUint;

use crate::ast::Span;
use crate::blessed::PreludeIds;
use crate::check::{Ty, View, failure};
use crate::context::Context;
use crate::diagnostic::Advised;
use crate::diagnostic::{Diagnostic, PassError};
use crate::hir as h;
use crate::typed as t;
use crate::{Symbol, Symbols};

/// A column's type, where checking knew one.
type Column = Option<Ty>;

/// How many missing cases are looked for: enough to count those a
/// diagnostic leaves unnamed, few enough to stay cheap however many there
/// are.
const ENUMERATED: usize = 64;

/// How many missing cases a diagnostic names before counting the rest.
const NAMED: usize = 3;

/// Refuse the first definition whose clauses leave some value unmatched,
/// and the first `is` whose arms do.
/// Only the functions from `from` on are looked at: those before are
/// already checked.
pub(crate) fn check(program: &t::Program, from: usize, cx: &Context) -> Result<(), Diagnostic> {
    covered(program, from, cx).map_err(|error| cx.to_diagnostic(error))
}

fn covered(program: &t::Program, from: usize, cx: &Context) -> Result<(), PassError> {
    let symbols = &cx.symbols;
    let checker = Coverage::new(program, &cx.prelude, symbols);
    for function in &program.functions[from..] {
        let t::Definition::Body(clauses) = &function.definition else {
            continue;
        };
        let first = &clauses[0];
        let columns: Vec<_> = first
            .signature
            .parameters
            .iter()
            .copied()
            .map(Some)
            .collect();
        let rows: Vec<Vec<t::Pattern>> = clauses
            .iter()
            .filter(|clause| clause.guard.is_none())
            .flat_map(|clause| t::Pattern::rows(&clause.patterns))
            .collect();
        let ends = from_the_end(&rows, columns.len());
        let rows = rows.iter().map(|row| checker.row(row, &ends)).collect();
        let missing = checker.missing(rows, &columns, ENUMERATED);
        if !missing.is_empty() {
            let text = cx.source(function.module).text();
            return Err(checker.uncovered_function(function, clauses, &missing, &ends, text));
        }
        let mut found = Vec::new();
        for expression in clauses.iter().flat_map(t::Clause::exprs) {
            expression.for_each_within(&mut |inner| {
                if let t::ExprKind::Match(value, arms) = &inner.kind {
                    found.push((&**value, arms.as_slice()));
                }
            });
        }
        for (value, arms) in found {
            let rows: Vec<Vec<t::Pattern>> = arms
                .iter()
                .filter(|arm| arm.guard.is_none())
                .flat_map(|arm| t::Pattern::rows(std::slice::from_ref(&arm.pattern)))
                .collect();
            let ends = from_the_end(&rows, 1);
            let rows = rows.iter().map(|row| checker.row(row, &ends)).collect();
            let column = [Some(value.ty)];
            let missing = checker.missing(rows, &column, ENUMERATED);
            if !missing.is_empty() {
                return Err(checker.uncovered_match(function.module, value, arms, &missing, &ends));
            }
        }
    }
    Ok(())
}

/// What is missing, as a diagnostic says it: one case named alone, a few
/// listed, or the rest, where every case missing is anything at all.
enum Missing {
    /// Anything at all: nothing narrower to name.
    Rest,
    One(String),
    /// The cases named, and how many more there are, where that was
    /// counted.
    Several(Vec<String>, Option<usize>),
}

impl Missing {
    /// The note listing the cases, where there is more than the rest.
    fn note(&self) -> Option<String> {
        match self {
            Self::Rest => None,
            Self::One(case) => Some(format!("not handled: {case}")),
            Self::Several(cases, more) => {
                let mut items = cases.clone();
                match more {
                    Some(0) => {}
                    Some(more) => items.push(format!("{more} more")),
                    None => items.push("more".to_owned()),
                }
                Some(format!("not handled: {}", listed(&items)))
            }
        }
    }

    /// What no clause or arm (`what`) matches, as a label says it.
    fn label(&self, what: &str) -> String {
        match self {
            Self::Rest => format!("no {what} catches the rest"),
            Self::One(case) => format!("no {what} matches {case}"),
            Self::Several(cases, Some(more)) => {
                format!("no {what} matches the {} cases below", cases.len() + more)
            }
            Self::Several(_, None) => format!("no {what} matches the cases below"),
        }
    }

    /// What to add, one `what` that catches the rest written `catch`.
    fn help(&self, what: &str, catch: &str) -> String {
        match self {
            Self::Rest => format!("add {} that catches the rest: {catch}", article(what)),
            Self::One(_) => format!(
                "add {} for it, or one that catches the rest: {catch}",
                article(what)
            ),
            Self::Several(..) => {
                format!("add {what}s for them, or one that catches the rest: {catch}")
            }
        }
    }
}

/// `a clause`, `an arm`.
fn article(noun: &str) -> String {
    if noun.starts_with(['a', 'e', 'i', 'o', 'u']) {
        format!("an {noun}")
    } else {
        format!("a {noun}")
    }
}

/// Items as a sentence lists them: `a`, `a and b`, `a, b, and c`.
fn listed(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [first, second] => format!("{first} and {second}"),
        [init @ .., last] => format!("{}, and {last}", init.join(", ")),
    }
}

/// A small count in words, as `lists of three or more` says it.
fn words(count: usize) -> String {
    const WORDS: [&str; 11] = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
    ];
    WORDS
        .get(count)
        .map_or_else(|| count.to_string(), |word| (*word).to_owned())
}

/// The span from the start of the first of `spans` to the end of the last.
fn spanning(spans: &[Span]) -> Option<Span> {
    let (first, last) = (spans.first()?, spans.last()?);
    Some(Span {
        start: first.start,
        end: last.end,
    })
}

/// Whether `clause`'s guard is only what its head compares: a name
/// written twice, or `==name`, asks its values equal as a guard would, and
/// that guard lies within the head.
fn compares_in_head(clause: &t::Clause) -> bool {
    match (&clause.guard, clause.pattern_spans.last()) {
        (Some(guard), Some(last)) => guard.span.end <= last.end,
        _ => false,
    }
}

/// A declared type's parameters, and each constructor's field types
/// written over them.
struct Declaration<'a> {
    parameters: &'a [Symbol],
    fields: HashMap<Symbol, &'a [h::Type]>,
}

struct ListEnd<'a> {
    prefix: &'a [t::Pattern],
    rest: &'a t::Pattern,
    suffix: &'a [t::Pattern],
}

/// Which columns of `rows` are lists read from their end: those where some
/// pattern takes the end of a list apart with one that can fail, as
/// `[*rest, Leave(node)]` does, and every list pattern can be read from the
/// end. Such a column is judged as the list turned round, its last element
/// first, which is Maranget's usefulness asked of the reversed list: a
/// pattern matches a list exactly when its reversal matches the reversal.
fn from_the_end(rows: &[Vec<t::Pattern>], columns: usize) -> Vec<bool> {
    (0..columns)
        .map(|at| {
            let column = || rows.iter().filter_map(|row| row.get(at));
            column().any(|pattern| {
                ending(unwrapped(pattern)).is_some_and(|end| !end.suffix.iter().all(is_irrefutable))
            }) && column().all(|pattern| reversible(unwrapped(pattern)))
        })
        .collect()
}

/// A pattern beneath any names it binds as a whole.
fn unwrapped(pattern: &t::Pattern) -> &t::Pattern {
    match pattern {
        t::Pattern::As(_, pattern) => unwrapped(pattern),
        pattern => pattern,
    }
}

/// A pattern taking a list's end apart: the elements before its rest, what
/// the rest's front must match, and the elements ending it. `[*front, a]`
/// is one, and so is `[x, *front, a]`, a list whose rest is an ending.
fn ending(pattern: &t::Pattern) -> Option<ListEnd<'_>> {
    match pattern {
        t::Pattern::Ending(front, last) => Some(ListEnd {
            prefix: &[],
            rest: front,
            suffix: last,
        }),
        t::Pattern::List(first, Some(rest)) => match unwrapped(rest) {
            t::Pattern::Ending(front, last) => Some(ListEnd {
                prefix: first,
                rest: front,
                suffix: last,
            }),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a list pattern says the same read from either end: anything,
/// a list of a fixed length, a front that cannot fail before any rest, or
/// an end after a middle that cannot fail.
fn reversible(pattern: &t::Pattern) -> bool {
    if let Some(ListEnd {
        prefix: first,
        rest: front,
        ..
    }) = ending(pattern)
    {
        return first.iter().all(is_irrefutable) && is_irrefutable(front);
    }
    match pattern {
        t::Pattern::Wild | t::Pattern::Bind(_) | t::Pattern::List(_, None) => true,
        t::Pattern::List(elements, Some(rest)) => {
            elements.iter().all(is_irrefutable) && is_irrefutable(rest)
        }
        _ => false,
    }
}

/// Whether `pattern` matches every value of its type.
fn is_irrefutable(pattern: &t::Pattern) -> bool {
    match pattern {
        t::Pattern::Wild | t::Pattern::Bind(_) => true,
        t::Pattern::As(_, pattern) => is_irrefutable(pattern),
        t::Pattern::Tuple(members) => members.iter().all(is_irrefutable),
        t::Pattern::Record(fields, _) => fields.iter().all(|(_, field)| is_irrefutable(field)),
        _ => false,
    }
}

/// A pattern as coverage reads it.
#[derive(Clone, Debug)]
enum Pattern {
    /// Matches anything: a wildcard or a binding.
    Wild,
    Constructor(Symbol, Vec<Self>),
    /// A structural tag, which belongs to its column's row.
    Tag(Symbol, Vec<Self>),
    /// A numeral, read as constructors once its column's type is known.
    Number(BigUint, Sign),
    /// A range, which covers no constructor wholly.
    Range,
    /// A record, its fields ordered by name; a field it does not name, it
    /// takes whatever of.
    Record(Vec<(Symbol, Self)>),
    /// A tuple, member by member.
    Tuple(Vec<Self>),
}

struct Coverage<'a> {
    prelude: &'a PreludeIds,
    /// What orders a record's fields and a row's tags, as the program
    /// would be told of them.
    symbols: &'a Symbols,
    /// Each constructor's declared type.
    owners: HashMap<Symbol, Symbol>,
    /// Each declared type's constructors, and how many fields each takes.
    constructors: HashMap<Symbol, Vec<(Symbol, usize)>>,
    /// Each declared type's parameters, and each constructor's field types
    /// written over them.
    declarations: HashMap<Symbol, Declaration<'a>>,
}

impl<'a> Coverage<'a> {
    fn new(program: &'a t::Program, prelude: &'a PreludeIds, symbols: &'a Symbols) -> Self {
        let mut owners = HashMap::default();
        let mut constructors = HashMap::default();
        let mut declared = HashMap::default();
        let declarations = program.data.values();
        for data in declarations {
            let mut variants: Vec<_> = data
                .constructors
                .iter()
                .map(|constructor| (constructor.name, constructor.fields.len()))
                .collect();
            if let Some(wrapper) = &data.wrapper {
                variants.push((wrapper.constructor, 1));
            }
            for (name, _) in &variants {
                owners.insert(*name, data.name);
            }
            constructors.insert(data.name, variants);
            let mut fields: HashMap<_, _> = data
                .constructors
                .iter()
                .map(|constructor| (constructor.name, constructor.fields.as_slice()))
                .collect();
            if let Some(wrapper) = &data.wrapper {
                fields.insert(wrapper.constructor, std::slice::from_ref(&wrapper.field));
            }
            declared.insert(
                data.name,
                Declaration {
                    parameters: data.parameters.as_slice(),
                    fields,
                },
            );
        }
        Self {
            prelude,
            symbols,
            owners,
            constructors,
            declarations: declared,
        }
    }

    /// The types of `constructor`'s fields in a column of type `owner`.
    fn field_types(&self, owner: &Column, constructor: Symbol, arity: usize) -> Vec<Column> {
        let found = owner.as_ref().and_then(|owner| {
            let View::Named(name, arguments) = owner.view() else {
                return None;
            };
            let Declaration { parameters, fields } = self.declarations.get(&name)?;
            let fields = fields.get(&constructor)?;
            let bound: HashMap<_, _> = parameters
                .iter()
                .copied()
                .zip(arguments.iter().copied())
                .collect();
            Some(fields.iter().map(|field| written(field, &bound)).collect())
        });
        found.unwrap_or_else(|| vec![None; arity])
    }

    fn pattern(&self, pattern: &t::Pattern) -> Pattern {
        match pattern {
            t::Pattern::Wild | t::Pattern::Bind(_) => Pattern::Wild,
            t::Pattern::As(_, pattern) => self.pattern(pattern),
            t::Pattern::Or(_) => unreachable!("clauses are read as rows, one per alternative"),
            t::Pattern::Constructor(name, fields) => Pattern::Constructor(
                *name,
                fields.iter().map(|field| self.pattern(field)).collect(),
            ),
            t::Pattern::Tag(label, fields) => Pattern::Tag(
                *label,
                fields.iter().map(|field| self.pattern(field)).collect(),
            ),
            t::Pattern::Dual(..) => unreachable!("typed patterns cannot be ambiguous"),
            t::Pattern::Number {
                magnitude, sign, ..
            } => Pattern::Number(magnitude.clone(), *sign),
            // A range, or a string, which is a test, covers nothing.
            t::Pattern::Range(_, _) | t::Pattern::String(_) => Pattern::Range,
            t::Pattern::List(elements, rest) => {
                let mut tail = rest.as_ref().map_or_else(
                    || Pattern::Constructor(self.prelude.list_nil, Vec::new()),
                    |rest| self.pattern(rest),
                );
                for element in elements.iter().rev() {
                    tail = Pattern::Constructor(
                        self.prelude.list_cons,
                        vec![self.pattern(element), tail],
                    );
                }
                tail
            }
            // Where nothing in it can fail, a list ending in `m` elements is
            // any list of `m` or more; otherwise it covers nothing whole.
            t::Pattern::Ending(front, last) => {
                if !is_irrefutable(front) || !last.iter().all(is_irrefutable) {
                    return Pattern::Range;
                }
                let mut tail = Pattern::Wild;
                for _ in last {
                    tail = Pattern::Constructor(self.prelude.list_cons, vec![Pattern::Wild, tail]);
                }
                tail
            }
            t::Pattern::Record(fields, _) => {
                let mut fields: Vec<_> = fields
                    .iter()
                    .map(|(name, field)| (*name, self.pattern(field)))
                    .collect();
                fields.sort_by_key(|(name, _)| *name);
                Pattern::Record(fields)
            }
            t::Pattern::Tuple(members) => {
                Pattern::Tuple(members.iter().map(|member| self.pattern(member)).collect())
            }
        }
    }

    /// Values of the columns no row matches, as example patterns, one per
    /// column, at most `budget` of them; none when the rows cover
    /// everything.
    fn missing(
        &self,
        rows: Vec<Vec<Pattern>>,
        columns: &[Column],
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        if budget == 0 {
            return Vec::new();
        }
        if columns.is_empty() {
            return if rows.is_empty() {
                vec![Vec::new()]
            } else {
                Vec::new()
            };
        }
        let heads = || rows.iter().map(|row| &row[0]);
        if heads().any(|head| matches!(head, Pattern::Record(_))) {
            return self.missing_record(rows, columns, budget);
        }
        if let Some(arity) = heads().find_map(|head| match head {
            Pattern::Tuple(members) => Some(members.len()),
            _ => None,
        }) {
            return self.missing_tuple(rows, columns, arity, budget);
        }
        if heads().any(|head| matches!(head, Pattern::Tag(..))) {
            return self.missing_tag(&rows, columns, budget);
        }
        let owner = heads().find_map(|head| match head {
            Pattern::Constructor(name, _) => Some(self.owners.get(name).copied()),
            _ => None,
        });
        match owner {
            // Constructors of no declared type: nothing to enumerate.
            Some(None) => Vec::new(),
            Some(Some(owner)) => self.missing_constructor(&rows, columns, owner, budget),
            None => self.missing_default(rows, columns, budget),
        }
    }

    /// What the rows taking anything in the first column leave unmatched.
    fn missing_default(
        &self,
        rows: Vec<Vec<Pattern>>,
        columns: &[Column],
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        let rest = rows
            .into_iter()
            .filter(|row| matches!(row[0], Pattern::Wild))
            .map(|row| row[1..].to_vec())
            .collect();
        let mut missing = self.missing(rest, &columns[1..], budget);
        for row in &mut missing {
            row.insert(0, Pattern::Wild);
        }
        missing
    }

    /// The cases missing under one constructor or tag: those the rows
    /// specialized to it leave, its fields, the first `arity` columns,
    /// gathered back under it by `whole`.
    fn missing_under(
        &self,
        specialized: Vec<Vec<Pattern>>,
        nested: &[Column],
        arity: usize,
        budget: usize,
        whole: impl Fn(Vec<Pattern>) -> Pattern,
    ) -> Vec<Vec<Pattern>> {
        self.missing(specialized, nested, budget)
            .into_iter()
            .map(|mut fields| {
                let rest = fields.split_off(arity);
                let mut row = vec![whole(fields)];
                row.extend(rest);
                row
            })
            .collect()
    }

    /// A tag row is covered by its tags, each with its fields covered. What
    /// an open row may yet hold, only the rows taking anything can match.
    fn missing_tag(
        &self,
        rows: &[Vec<Pattern>],
        columns: &[Column],
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        let Some(View::Variants(tags, tail)) = columns[0].map(Ty::view) else {
            // A row checking did not settle: nothing to enumerate.
            return Vec::new();
        };
        // Tried in the order of their names, so the cases missing are named
        // in the same order whatever order checking holds them in.
        let mut tags: Vec<_> = tags
            .iter()
            .map(|(label, fields)| (*label, fields))
            .collect();
        self.symbols.sort_named(&mut tags);
        let mut found = Vec::new();
        for (label, field_types) in &tags {
            let arity = field_types.len();
            let specialized = rows
                .iter()
                .filter_map(|row| {
                    let mut fields = match &row[0] {
                        Pattern::Tag(found, fields) if found == label => fields.clone(),
                        Pattern::Tag(..) => return None,
                        _ => vec![Pattern::Wild; arity],
                    };
                    fields.extend(row[1..].iter().cloned());
                    Some(fields)
                })
                .collect();
            let mut nested: Vec<Column> = field_types.iter().copied().map(Some).collect();
            nested.extend(columns[1..].iter().copied());
            let left = budget - found.len();
            found.extend(
                self.missing_under(specialized, &nested, arity, left, |fields| {
                    Pattern::Tag(*label, fields)
                }),
            );
        }
        if tail.is_some() {
            let left = budget - found.len();
            found.extend(self.missing_default(rows.to_vec(), columns, left));
        }
        found
    }

    /// A record is one shape, whose fields are its columns: every field its
    /// type has, or where that is not known, every field a pattern names.
    fn missing_record(
        &self,
        rows: Vec<Vec<Pattern>>,
        columns: &[Column],
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        let (names, field_types): (Vec<Symbol>, Vec<Column>) =
            if let Some(View::Record(fields, _)) = columns[0].map(Ty::view) {
                let mut fields: Vec<_> =
                    fields.iter().map(|(name, ty)| (*name, Some(*ty))).collect();
                self.symbols.sort_named(&mut fields);
                fields.into_iter().unzip()
            } else {
                let mut names: Vec<Symbol> = rows
                    .iter()
                    .filter_map(|row| match &row[0] {
                        Pattern::Record(fields) => Some(fields.iter().map(|(name, _)| *name)),
                        _ => None,
                    })
                    .flatten()
                    .collect();
                names.sort_by(|a, b| self.symbols.order(*a, *b));
                names.dedup();
                let unknown = vec![None; names.len()];
                (names, unknown)
            };
        let arity = names.len();
        let rows = rows
            .into_iter()
            .map(|mut row| {
                let rest = row.split_off(1);
                let mut fields = match row.pop() {
                    Some(Pattern::Record(fields)) => names
                        .iter()
                        .map(|name| {
                            fields
                                .iter()
                                .find(|(found, _)| found == name)
                                .map_or(Pattern::Wild, |(_, field)| field.clone())
                        })
                        .collect(),
                    _ => vec![Pattern::Wild; arity],
                };
                fields.extend(rest);
                fields
            })
            .collect();
        let mut nested = field_types;
        nested.extend(columns[1..].iter().copied());
        self.missing_under(rows, &nested, arity, budget, |fields| {
            Pattern::Record(names.iter().copied().zip(fields).collect())
        })
    }

    /// A tuple is one shape, whose members are its columns.
    fn missing_tuple(
        &self,
        rows: Vec<Vec<Pattern>>,
        columns: &[Column],
        arity: usize,
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        let rows = rows
            .into_iter()
            .map(|mut row| {
                let rest = row.split_off(1);
                let mut members = match row.pop() {
                    Some(Pattern::Tuple(members)) => members,
                    _ => vec![Pattern::Wild; arity],
                };
                members.extend(rest);
                members
            })
            .collect();
        let mut nested: Vec<Column> = match columns[0].map(Ty::view) {
            Some(View::Tuple(members)) if members.len() == arity => {
                members.iter().copied().map(Some).collect()
            }
            _ => vec![None; arity],
        };
        nested.extend(columns[1..].iter().copied());
        self.missing_under(rows, &nested, arity, budget, Pattern::Tuple)
    }

    fn missing_constructor(
        &self,
        rows: &[Vec<Pattern>],
        columns: &[Column],
        owner: Symbol,
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        let mut found = Vec::new();
        for &(constructor, arity) in &self.constructors[&owner] {
            let specialized = rows
                .iter()
                .filter_map(|row| {
                    let mut fields = match self.as_constructor(&row[0], owner)? {
                        Pattern::Wild => vec![Pattern::Wild; arity],
                        Pattern::Constructor(found, fields) if found == constructor => fields,
                        _ => return None,
                    };
                    fields.extend(row[1..].iter().cloned());
                    Some(fields)
                })
                .collect();
            let mut nested = self.field_types(&columns[0], constructor, arity);
            nested.extend(columns[1..].iter().copied());
            let left = budget - found.len();
            found.extend(
                self.missing_under(specialized, &nested, arity, left, |fields| {
                    Pattern::Constructor(constructor, fields)
                }),
            );
        }
        found
    }

    /// A column head of `owner`'s type as a wildcard or one constructor, or
    /// `None` for a range, which covers no constructor wholly.
    fn as_constructor(&self, head: &Pattern, owner: Symbol) -> Option<Pattern> {
        match head {
            Pattern::Number(magnitude, sign) => self.numeral(magnitude, *sign, owner),
            Pattern::Range => None,
            other => Some(other.clone()),
        }
    }

    /// The outermost constructor a numeral of `owner`'s type is.
    fn numeral(&self, magnitude: &BigUint, sign: Sign, owner: Symbol) -> Option<Pattern> {
        let constructors = &self.constructors[&owner];
        let [(first, _), (second, _)] = constructors.as_slice() else {
            return None;
        };
        if owner == self.prelude.nat {
            if *magnitude == BigUint::ZERO {
                return Some(Pattern::Constructor(*first, Vec::new()));
            }
            let smaller = Pattern::Number(magnitude - 1u8, Sign::Nonnegative);
            return Some(Pattern::Constructor(*second, vec![smaller]));
        }
        if owner == self.prelude.int {
            if sign.is_negative() && *magnitude != BigUint::ZERO {
                let smaller = Pattern::Number(magnitude - 1u8, Sign::Nonnegative);
                return Some(Pattern::Constructor(*second, vec![smaller]));
            }
            let natural = Pattern::Number(magnitude.clone(), Sign::Nonnegative);
            return Some(Pattern::Constructor(*first, vec![natural]));
        }
        None
    }

    /// A row of patterns as coverage reads them, each column marked in
    /// `ends` read from the end of its list.
    fn row(&self, row: &[t::Pattern], ends: &[bool]) -> Vec<Pattern> {
        row.iter()
            .zip(ends)
            .map(|(pattern, &end)| {
                if end {
                    self.turned(unwrapped(pattern))
                } else {
                    self.pattern(pattern)
                }
            })
            .collect()
    }

    /// A list pattern as one of the list turned round would be written: its
    /// last element first. Only a [`reversible`] pattern is asked.
    fn turned(&self, pattern: &t::Pattern) -> Pattern {
        let cons = |head, tail| Pattern::Constructor(self.prelude.list_cons, vec![head, tail]);
        if let Some(ListEnd {
            prefix: first,
            suffix: last,
            ..
        }) = ending(pattern)
        {
            // At least as many elements as stand before the rest, after the
            // last ones turned round.
            let longer = first
                .iter()
                .fold(Pattern::Wild, |tail, _| cons(Pattern::Wild, tail));
            return last
                .iter()
                .fold(longer, |tail, element| cons(self.pattern(element), tail));
        }
        match pattern {
            t::Pattern::List(elements, None) => elements.iter().fold(
                Pattern::Constructor(self.prelude.list_nil, Vec::new()),
                |tail, element| cons(self.pattern(element), tail),
            ),
            t::Pattern::List(elements, Some(_)) => elements
                .iter()
                .fold(Pattern::Wild, |tail, _| cons(Pattern::Wild, tail)),
            _ => Pattern::Wild,
        }
    }

    /// Example patterns side by side, each column marked in `ends` turned
    /// back round.
    fn render_row(&self, patterns: &[Pattern], ends: &[bool], symbols: &Symbols) -> String {
        patterns
            .iter()
            .zip(ends)
            .map(|(pattern, &end)| {
                if end {
                    self.render_turned(pattern, symbols)
                } else {
                    self.render(pattern, symbols)
                }
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// A turned list's example as the program would write it: `[a, b]` where
    /// it is that long, and `[*_, a, b]` where anything may come before.
    fn render_turned(&self, mut pattern: &Pattern, symbols: &Symbols) -> String {
        let mut elements = Vec::new();
        let open = loop {
            match pattern {
                Pattern::Constructor(name, fields) if *name == self.prelude.list_cons => {
                    let [head, tail] = fields.as_slice() else {
                        unreachable!("a list's cons takes a head and a tail")
                    };
                    elements.push(self.render(head, symbols));
                    pattern = tail;
                }
                Pattern::Constructor(name, _) if *name == self.prelude.list_nil => break false,
                _ => break true,
            }
        };
        elements.reverse();
        if open {
            elements.insert(0, "*_".to_owned());
        }
        format!("[{}]", elements.join(", "))
    }

    /// Example patterns side by side, as arguments are written.
    fn render_all(&self, patterns: &[Pattern], symbols: &Symbols) -> String {
        patterns
            .iter()
            .map(|pattern| self.render(pattern, symbols))
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// A list's elements as a list pattern writes them: `[a, b]` where it
    /// ends, and `[a, b, *_]` where anything may follow.
    fn render_list(&self, mut pattern: &Pattern, symbols: &Symbols) -> String {
        let mut elements = Vec::new();
        let rest = loop {
            match pattern {
                Pattern::Constructor(name, fields) if *name == self.prelude.list_cons => {
                    let [head, tail] = fields.as_slice() else {
                        unreachable!("a list's cons takes a head and a tail")
                    };
                    elements.push(self.render(head, symbols));
                    pattern = tail;
                }
                Pattern::Constructor(name, _) if *name == self.prelude.list_nil => break None,
                rest => break Some(self.render(rest, symbols)),
            }
        };
        if let Some(rest) = rest {
            elements.push(format!("*{rest}"));
        }
        format!("[{}]", elements.join(", "))
    }

    /// An example pattern as the program would write it.
    fn render(&self, pattern: &Pattern, symbols: &Symbols) -> String {
        match pattern {
            Pattern::Wild | Pattern::Range | Pattern::Number(..) => "_".to_owned(),
            Pattern::Constructor(name, fields) if *name == self.prelude.list_nil => {
                debug_assert!(fields.is_empty());
                "[]".to_owned()
            }
            Pattern::Constructor(name, _) if *name == self.prelude.list_cons => {
                self.render_list(pattern, symbols)
            }
            Pattern::Constructor(name, fields) | Pattern::Tag(name, fields)
                if fields.is_empty() =>
            {
                symbols.spelling(*name).to_owned()
            }
            Pattern::Constructor(name, fields) | Pattern::Tag(name, fields) => format!(
                "{}({})",
                symbols.spelling(*name),
                self.render_all(fields, symbols)
            ),
            Pattern::Tuple(members) => format!("({})", self.render_all(members, symbols)),
            Pattern::Record(fields) => format!(
                "{{{}}}",
                fields
                    .iter()
                    .map(|(name, field)| format!(
                        "{}: {}",
                        symbols.spelling(*name),
                        self.render(field, symbols)
                    ))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

/// What a refusal of patterns left uncovered says.
impl Coverage<'_> {
    /// The refusal of `function`, whose `clauses` leave `missing`
    /// unmatched; `text` is its module's source.
    fn uncovered_function(
        &self,
        function: &t::Function,
        clauses: &[t::Clause],
        missing: &[Vec<Pattern>],
        ends: &[bool],
        text: &str,
    ) -> PassError {
        let first = &clauses[0];
        let spelled = self.symbols.spelling(function.name);
        let parameters = first.patterns.len();
        let columns = &first.signature.parameters;
        let headline = match columns.as_slice() {
            [only] => self.every(*only),
            _ => "every case".to_owned(),
        };
        let message = format!("`{spelled}` does not handle {headline}");
        let cases = self.cases(missing, ends, parameters);
        let catch = format!("`{spelled}({}) -> …`", vec!["_"; parameters].join(", "));
        let spans = (first.pattern_spans.len() == parameters).then_some(&first.pattern_spans);
        let (span, label, named) = if let ([only], Some(spans)) = (clauses, spans) {
            let (span, label) = Self::narrowest(only, spans);
            (span.unwrap_or(first.span), label, false)
        } else {
            let name = spans
                .and_then(|spans| name_span(first.span, spans, text))
                .unwrap_or(first.span);
            (name, cases.label("clause"), true)
        };
        let mut error = failure(function.module, span, message).label(label);
        if (!named || matches!(cases, Missing::Several(..)))
            && let Some(note) = cases.note()
        {
            error = error.note(note);
        }
        if clauses.len() > 1
            && let Some(guarded) = clauses.iter().find(|clause| clause.guard.is_some())
        {
            error = error.note(if compares_in_head(guarded) {
                "a clause whose head compares values covers nothing here, since they may differ"
            } else {
                "a clause with a guard covers nothing here, since the guard may fail"
            });
        }
        error.help(cases.help("clause", &catch))
    }

    /// The refusal of an `is` testing `value`, whose `arms` leave `missing`
    /// unmatched.
    fn uncovered_match(
        &self,
        module: crate::ModuleId,
        value: &t::Expr,
        arms: &[t::Arm],
        missing: &[Vec<Pattern>],
        ends: &[bool],
    ) -> PassError {
        let message = format!("this `is` does not handle {}", self.every(value.ty));
        let cases = self.cases(missing, ends, 1);
        let mut error = failure(module, value.span, message).label(cases.label("arm"));
        if matches!(cases, Missing::Several(..))
            && let Some(note) = cases.note()
        {
            error = error.note(note);
        }
        if arms.iter().any(|arm| arm.guard.is_some()) {
            error = error.note("an arm with a guard covers nothing here, since the guard may fail");
        }
        error.help(cases.help("arm", "`_ then …`"))
    }

    /// What a headline says the patterns do not handle every one of, by the
    /// type they take apart.
    fn every(&self, ty: Ty) -> String {
        match ty.view() {
            View::Named(name, _) if name == self.prelude.list => "every list".to_owned(),
            View::Named(name, _) if name == self.prelude.nat || name == self.prelude.int => {
                "every number".to_owned()
            }
            View::Named(name, _) if name == self.prelude.str_ => "every string".to_owned(),
            View::Named(name, _)
                if self.declarations.contains_key(&name)
                    && self
                        .constructors
                        .get(&name)
                        .is_some_and(|variants| variants.len() > 1) =>
            {
                format!("every tag of `{}`", self.symbols.spelling(name))
            }
            View::Variants(..) => "every tag".to_owned(),
            _ => "every case".to_owned(),
        }
    }

    /// The cases `missing` as a diagnostic names them, each row of
    /// `parameters` columns written as a tuple where there are several.
    fn cases(&self, missing: &[Vec<Pattern>], ends: &[bool], parameters: usize) -> Missing {
        if let [only] = missing
            && only.iter().all(|pattern| matches!(pattern, Pattern::Wild))
        {
            return Missing::Rest;
        }
        let case = |row: &Vec<Pattern>| {
            let written = self.render_row(row, ends, self.symbols);
            match row.as_slice() {
                [pattern] => open_length(pattern, self.prelude.list_cons).map_or_else(
                    || format!("`{written}`"),
                    |count| format!("lists of {} or more, `{written}`", words(count)),
                ),
                _ if parameters > 1 => format!("`({written})`"),
                _ => format!("`{written}`"),
            }
        };
        if let [only] = missing {
            return Missing::One(case(only));
        }
        // Four are named rather than three and `1 more`.
        let shown = if missing.len() == NAMED + 1 {
            missing.len()
        } else {
            NAMED.min(missing.len())
        };
        let more = (missing.len() < ENUMERATED).then(|| missing.len() - shown);
        Missing::Several(missing[..shown].iter().map(case).collect(), more)
    }

    /// Where the one clause `clause` is too narrow, and what it matches:
    /// the one parameter that can fail, those that can, or where it has a
    /// guard, all of them. `spans` is where each of its patterns is.
    fn narrowest(clause: &t::Clause, spans: &[Span]) -> (Option<Span>, String) {
        if clause.guard.is_some() {
            let label = if compares_in_head(clause) {
                "only equal values match"
            } else {
                "matches only when its guard evaluates to `True`"
            };
            return (spanning(spans), label.to_owned());
        }
        let narrow: Vec<_> = clause
            .patterns
            .iter()
            .zip(spans)
            .filter(|(pattern, _)| !is_irrefutable(pattern))
            .collect();
        match narrow.as_slice() {
            [(pattern, span)] => (Some(**span), Self::matched(pattern)),
            [] => (
                spanning(spans),
                "only arguments like these match".to_owned(),
            ),
            [(_, first), .., (_, last)] => (
                spanning(&[**first, **last]),
                "only arguments like these match".to_owned(),
            ),
        }
    }

    /// What a parameter's pattern matches, as a label under it says it.
    fn matched(pattern: &t::Pattern) -> String {
        let pattern = unwrapped(pattern);
        if let Some(ListEnd {
            prefix: first,
            rest: front,
            suffix: last,
        }) = ending(pattern)
        {
            if first.iter().chain(last).all(is_irrefutable) && is_irrefutable(front) {
                return format!(
                    "only lists of {} or more match",
                    words(first.len() + last.len())
                );
            }
            return "only some lists match".to_owned();
        }
        match pattern {
            t::Pattern::List(elements, rest) if elements.iter().all(is_irrefutable) => match rest {
                None if elements.is_empty() => "only the empty list matches".to_owned(),
                None => format!("only lists of exactly {} match", words(elements.len())),
                Some(rest) if is_irrefutable(rest) => {
                    format!("only lists of {} or more match", words(elements.len()))
                }
                Some(_) => "only some lists match".to_owned(),
            },
            t::Pattern::List(..) | t::Pattern::Ending(..) => "only some lists match".to_owned(),
            t::Pattern::Number {
                magnitude,
                sign,
                notation,
            } => {
                let written = match u32::try_from(magnitude).ok().and_then(char::from_u32) {
                    Some(written) if *notation == Notation::Character => format!("{written:?}"),
                    _ if sign.is_negative() => format!("-{magnitude}"),
                    _ => magnitude.to_string(),
                };
                format!("only `{written}` matches")
            }
            t::Pattern::Range(..) => "only the numbers in this range match".to_owned(),
            t::Pattern::String(bytes) => {
                format!("only `{:?}` matches", String::from_utf8_lossy(bytes))
            }
            t::Pattern::Tuple(_) => "only some tuples match".to_owned(),
            t::Pattern::Record(..) => "only some records match".to_owned(),
            t::Pattern::Or(_) => "only these alternatives match".to_owned(),
            _ => "only this pattern matches".to_owned(),
        }
    }
}

/// How many elements an example list holds before a rest that may be
/// anything, as `[_, _, *_]` does: lists of that many or more. `None` for
/// a list of a fixed length, one whose elements are narrower, or no list.
fn open_length(mut pattern: &Pattern, cons: Symbol) -> Option<usize> {
    let mut count = 0;
    loop {
        match pattern {
            Pattern::Constructor(name, fields) if *name == cons => {
                let [Pattern::Wild, tail] = fields.as_slice() else {
                    return None;
                };
                count += 1;
                pattern = tail;
            }
            Pattern::Wild if count > 0 => return Some(count),
            _ => return None,
        }
    }
}

/// Where a clause starting at `clause` names its function: up to the `(`
/// before its first parameter, at `spans[0]`.
fn name_span(clause: Span, spans: &[Span], text: &str) -> Option<Span> {
    let start = usize::try_from(clause.start).ok()?;
    let first = usize::try_from(spans.first()?.start).ok()?;
    let head = text.get(start..first)?;
    let name = head
        .strip_suffix('(')
        .or_else(|| head.trim_end().strip_suffix('('))?;
    let name = name.trim_end();
    (!name.is_empty()).then(|| Span::new(start, start + name.len()))
}

/// A type written in a declaration, over its parameters' bindings.
fn written(ty: &h::Type, bound: &HashMap<Symbol, Ty>) -> Column {
    let all = |types: &[h::Type]| -> Option<Vec<Ty>> {
        types.iter().map(|ty| written(ty, bound)).collect()
    };
    Some(match ty {
        h::Type::Named(name, arguments) => Ty::named(*name, all(arguments)?),
        h::Type::Variable(variable) => *bound.get(variable)?,
        h::Type::Hole => return None,
        h::Type::Function(parameters, result) => {
            Ty::function(all(parameters)?, written(result, bound)?)
        }
        h::Type::Variants(tags, _) => Ty::variants(
            tags.iter()
                .map(|tag| Some((tag.name, all(&tag.fields)?)))
                .collect::<Option<_>>()?,
            None,
        ),
        h::Type::Record(fields, _) => Ty::record(
            fields
                .iter()
                .map(|(name, field)| Some((*name, written(field, bound)?)))
                .collect::<Option<_>>()?,
            None,
        ),
        h::Type::Tuple(members) => Ty::tuple(all(members)?),
    })
}
