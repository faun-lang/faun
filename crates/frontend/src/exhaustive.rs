//! Check pattern coverage on typed HIR.
//!
//! Coverage runs before specialization so unused generic definitions are
//! checked. It uses Maranget's usefulness algorithm. A guard or scalar test
//! cannot cover a constructor completely.
//!
//! The same algorithm finds a clause or arm that earlier ones leave nothing
//! to match.

// Keeping exhaustive matches together exposes omitted pattern variants.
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

type Column = Option<Ty>;

/// Cap example enumeration to bound diagnostic cost.
const ENUMERATED: usize = 64;

const NAMED: usize = 3;

/// Check newly added definitions, starting at `from`.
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
        let heads: Vec<_> = clauses.iter().map(Head::of_clause).collect();
        if let Some(found) = checker.unreachable(&heads, &columns) {
            return Err(unreachable_head(function.module, "clause", &found));
        }
        let mut found = Vec::new();
        let mut alone = Vec::new();
        for clause in clauses {
            alone.extend(clause.body.bindings.iter().map(Alone::Binding));
        }
        for expression in clauses.iter().flat_map(t::Clause::exprs) {
            expression.for_each_within(&mut |inner| match &inner.kind {
                t::ExprKind::Match(value, arms) => found.push((&**value, arms.as_slice())),
                t::ExprKind::Block(body) => {
                    alone.extend(body.bindings.iter().map(Alone::Binding));
                }
                t::ExprKind::Lambda(patterns, body) => alone.push(Alone::Lambda {
                    expression: inner,
                    patterns,
                    body,
                }),
                _ => {}
            });
        }
        for written in &alone {
            checker.covered_alone(function.module, written, cx.source(function.module).text())?;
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
            let heads: Vec<_> = arms.iter().map(Head::of_arm).collect();
            if let Some(found) = checker.unreachable(&heads, &column) {
                return Err(unreachable_head(function.module, "arm", &found));
            }
        }
    }
    Ok(())
}

/// What a clause or an arm matches.
struct Head<'a> {
    patterns: &'a [t::Pattern],
    guarded: bool,
    span: Span,
}

impl<'a> Head<'a> {
    fn of_clause(clause: &'a t::Clause) -> Self {
        Self {
            patterns: &clause.patterns,
            guarded: clause.guard.is_some(),
            span: spanning(&clause.pattern_spans).unwrap_or(clause.span),
        }
    }

    const fn of_arm(arm: &'a t::Arm) -> Self {
        Self {
            patterns: std::slice::from_ref(&arm.pattern),
            guarded: arm.guard.is_some(),
            span: arm.pattern_span,
        }
    }
}

/// Patterns with no other clause or arm to match what they leave out.
enum Alone<'a> {
    Binding(&'a t::Binding),
    Lambda {
        expression: &'a t::Expr,
        patterns: &'a [t::Pattern],
        body: &'a t::Expr,
    },
}

impl Alone<'_> {
    const fn patterns(&self) -> &[t::Pattern] {
        match self {
            Self::Binding(binding) => std::slice::from_ref(&binding.pattern),
            Self::Lambda { patterns, .. } => patterns,
        }
    }

    fn columns(&self) -> Vec<Column> {
        match self {
            Self::Binding(binding) => vec![Some(binding.value.ty)],
            Self::Lambda { expression, .. } => match expression.ty.view() {
                View::Function(parameters, _) => parameters.iter().copied().map(Some).collect(),
                _ => unreachable!("a lambda has a function type"),
            },
        }
    }

    fn span(&self, text: &str) -> Span {
        match self {
            Self::Binding(binding) => binding.pattern_span,
            Self::Lambda {
                expression, body, ..
            } => {
                let whole = expression.span.text(text);
                let before_body = body.span.start.saturating_sub(expression.span.start);
                let parameters = usize::try_from(before_body)
                    .ok()
                    .and_then(|before_body| whole.get(..before_body)?.rfind('|'));
                parameters.map_or(expression.span, |end| {
                    let start = usize::try_from(expression.span.start).expect("u32 fits usize");
                    Span::new(start, start + end + 1)
                })
            }
        }
    }

    const fn noun(&self) -> &'static str {
        match self {
            Self::Binding(_) => "binding",
            Self::Lambda { .. } => "lambda",
        }
    }

    const fn help(&self) -> &'static str {
        match self {
            Self::Binding(_) => "test the value: `value is … else return …`",
            Self::Lambda { .. } => "name the argument and match it: `|value| value is (… then …)`",
        }
    }
}

struct Unreachable {
    span: Span,
    /// The one earlier clause or arm that matches all it does.
    covered_by: Option<Span>,
}

enum Missing {
    Rest,
    One(String),
    Several(Vec<String>, Option<usize>),
}

impl Missing {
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

fn article(noun: &str) -> String {
    if noun.starts_with(['a', 'e', 'i', 'o', 'u']) {
        format!("an {noun}")
    } else {
        format!("a {noun}")
    }
}

fn listed(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [first, second] => format!("{first} and {second}"),
        [init @ .., last] => format!("{}, and {last}", init.join(", ")),
    }
}

fn words(count: usize) -> String {
    const WORDS: [&str; 11] = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
    ];
    WORDS
        .get(count)
        .map_or_else(|| count.to_string(), |word| (*word).to_owned())
}

fn spanning(spans: &[Span]) -> Option<Span> {
    let (first, last) = (spans.first()?, spans.last()?);
    Some(Span {
        start: first.start,
        end: last.end,
    })
}

/// A guard within the last parameter span is an equality test from the clause
/// head.
fn compares_in_head(clause: &t::Clause) -> bool {
    match (&clause.guard, clause.pattern_spans.last()) {
        (Some(guard), Some(last)) => guard.span.end <= last.end,
        _ => false,
    }
}

struct Declaration<'a> {
    parameters: &'a [Symbol],
    fields: HashMap<Symbol, &'a [h::Type]>,
}

struct ListEnd<'a> {
    prefix: &'a [t::Pattern],
    rest: &'a t::Pattern,
    suffix: &'a [t::Pattern],
}

/// Inspect a list column from the end only when every pattern can be reversed
/// without changing coverage.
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

fn unwrapped(pattern: &t::Pattern) -> &t::Pattern {
    match pattern {
        t::Pattern::As(_, pattern) => unwrapped(pattern),
        pattern => pattern,
    }
}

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

fn is_irrefutable(pattern: &t::Pattern) -> bool {
    match pattern {
        t::Pattern::Wild | t::Pattern::Bind(_) => true,
        t::Pattern::As(_, pattern) => is_irrefutable(pattern),
        t::Pattern::Tuple(members) => members.iter().all(is_irrefutable),
        t::Pattern::Record(fields, _) => fields.iter().all(|(_, field)| is_irrefutable(field)),
        _ => false,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Pattern {
    Wild,
    Constructor(Symbol, Vec<Self>),
    /// A structural tag belongs to its column's row.
    Tag(Symbol, Vec<Self>),
    /// Constructor coverage needs the column's type before interpreting a
    /// numeral.
    Number(BigUint, Sign),
    /// A range covers no constructor wholly.
    Range,
    /// A string covers only itself.
    Text(Vec<u8>),
    /// The fields are ordered by name. Omitted fields match any value.
    Record(Vec<(Symbol, Self)>),
    Tuple(Vec<Self>),
}

struct Coverage<'a> {
    prelude: &'a PreludeIds,
    symbols: &'a Symbols,
    owners: HashMap<Symbol, Symbol>,
    constructors: HashMap<Symbol, Vec<(Symbol, usize)>>,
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
            t::Pattern::Range(_, _) => Pattern::Range,
            t::Pattern::String(bytes) => Pattern::Text(bytes.clone()),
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
            // A suffix with only irrefutable patterns matches any list long
            // enough.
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
            Some(None) => Vec::new(),
            Some(Some(owner)) => self.missing_constructor(&rows, columns, owner, budget),
            None => self.missing_default(rows, columns, budget),
        }
    }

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

    /// Only a wildcard can cover tags from an open row tail.
    fn missing_tag(
        &self,
        rows: &[Vec<Pattern>],
        columns: &[Column],
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        let Some(View::Variants(tags, tail)) = columns[0].map(Ty::view) else {
            return Vec::new();
        };
        // Sort tags by name to make missing-case diagnostics deterministic.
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

    /// Use the type's fields when known, because an omitted field matches any
    /// value.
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

    fn as_constructor(&self, head: &Pattern, owner: Symbol) -> Option<Pattern> {
        match head {
            Pattern::Number(magnitude, sign) => self.numeral(magnitude, *sign, owner),
            Pattern::Range | Pattern::Text(_) => None,
            other => Some(other.clone()),
        }
    }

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

    /// The caller must confirm that the pattern is reversible.
    fn turned(&self, pattern: &t::Pattern) -> Pattern {
        let cons = |head, tail| Pattern::Constructor(self.prelude.list_cons, vec![head, tail]);
        if let Some(ListEnd {
            prefix: first,
            suffix: last,
            ..
        }) = ending(pattern)
        {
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

    fn render_all(&self, patterns: &[Pattern], symbols: &Symbols) -> String {
        patterns
            .iter()
            .map(|pattern| self.render(pattern, symbols))
            .collect::<Vec<_>>()
            .join(", ")
    }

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

    fn render(&self, pattern: &Pattern, symbols: &Symbols) -> String {
        match pattern {
            Pattern::Wild | Pattern::Range | Pattern::Text(_) | Pattern::Number(..) => {
                "_".to_owned()
            }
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

impl Coverage<'_> {
    /// The first head that earlier unguarded ones leave nothing to match.
    fn unreachable(&self, heads: &[Head<'_>], columns: &[Column]) -> Option<Unreachable> {
        let written: Vec<_> = heads
            .iter()
            .flat_map(|head| t::Pattern::rows(head.patterns))
            .collect();
        let ends = from_the_end(&written, columns.len());
        let mut covering: Vec<Span> = Vec::new();
        let mut earlier: Vec<Vec<Pattern>> = Vec::new();
        for head in heads {
            let rows: Vec<_> = t::Pattern::rows(head.patterns)
                .iter()
                .map(|row| self.row(row, &ends))
                .collect();
            let is_covered = |before: &[Vec<Pattern>]| {
                !rows.iter().any(|row| self.is_useful(before, row, columns))
            };
            if is_covered(&earlier) {
                let covered_by = earlier
                    .iter()
                    .zip(&covering)
                    .find(|(row, _)| is_covered(std::slice::from_ref(*row)))
                    .map(|(_, span)| *span);
                return Some(Unreachable {
                    span: head.span,
                    covered_by,
                });
            }
            if !head.guarded {
                covering.extend(rows.iter().map(|_| head.span));
                earlier.extend(rows);
            }
        }
        None
    }

    /// Whether `row` matches a value that no row of `earlier` does. A range is
    /// read as matching anything, so it is never wrongly called unreachable.
    fn is_useful(&self, earlier: &[Vec<Pattern>], row: &[Pattern], columns: &[Column]) -> bool {
        let Some(head) = row.first() else {
            return earlier.is_empty();
        };
        if *head == Pattern::Range {
            let mut widened = row.to_vec();
            widened[0] = Pattern::Wild;
            return self.is_useful(earlier, &widened, columns);
        }
        let shapes = match head {
            Pattern::Range => unreachable!("a range was widened"),
            Pattern::Wild => {
                let shapes = self.shapes(earlier, &columns[0]);
                if shapes.is_empty() || is_open(&columns[0]) {
                    let rest = after(earlier, |found| matches!(found, Pattern::Wild));
                    if self.is_useful(&rest, &row[1..], &columns[1..]) {
                        return true;
                    }
                }
                shapes
            }
            Pattern::Number(..) | Pattern::Text(_) => {
                let rest = after(earlier, |found| {
                    matches!(found, Pattern::Wild) || found == head
                });
                return self.is_useful(&rest, &row[1..], &columns[1..]);
            }
            Pattern::Constructor(name, fields) => vec![Shape::Constructor(*name, fields.len())],
            Pattern::Tag(label, fields) => vec![Shape::Tag(*label, fields.len())],
            Pattern::Tuple(members) => vec![Shape::Tuple(members.len())],
            Pattern::Record(_) => {
                let written = earlier.iter().map(|row| &row[0]).chain([head]);
                vec![Shape::Record(field_names(written))]
            }
        };
        shapes.iter().any(|shape| {
            let Some(row) = self.opened(row, shape) else {
                return false;
            };
            let earlier: Vec<_> = earlier
                .iter()
                .filter_map(|row| self.opened(row, shape))
                .collect();
            let mut nested = self.shape_columns(&columns[0], shape);
            nested.extend(columns[1..].iter().copied());
            self.is_useful(&earlier, &row, &nested)
        })
    }

    /// The shapes a value of the column can have, where `rows` look inside it.
    fn shapes(&self, rows: &[Vec<Pattern>], column: &Column) -> Vec<Shape> {
        let heads = || rows.iter().map(|row| &row[0]);
        heads()
            .find_map(|head| match head {
                Pattern::Constructor(name, _) => {
                    let owner = self.owners.get(name)?;
                    let constructors = self.constructors[owner].iter();
                    Some(
                        constructors
                            .map(|&(name, arity)| Shape::Constructor(name, arity))
                            .collect(),
                    )
                }
                Pattern::Tag(..) => match column.map(Ty::view) {
                    Some(View::Variants(tags, _)) => Some(
                        tags.iter()
                            .map(|(label, fields)| Shape::Tag(*label, fields.len()))
                            .collect(),
                    ),
                    _ => None,
                },
                Pattern::Tuple(members) => Some(vec![Shape::Tuple(members.len())]),
                Pattern::Record(_) => Some(vec![Shape::Record(field_names(heads()))]),
                Pattern::Wild | Pattern::Number(..) | Pattern::Range | Pattern::Text(_) => None,
            })
            .unwrap_or_default()
    }

    /// Replace a row's first pattern by the ones inside it, where it can match
    /// a value of this shape.
    fn opened(&self, row: &[Pattern], shape: &Shape) -> Option<Vec<Pattern>> {
        let head = match shape {
            Shape::Constructor(name, _) => {
                let owner = self.owners.get(name)?;
                self.as_constructor(&row[0], *owner)?
            }
            _ => row[0].clone(),
        };
        let mut fields = match (head, shape) {
            (Pattern::Constructor(found, fields), Shape::Constructor(name, _))
            | (Pattern::Tag(found, fields), Shape::Tag(name, _)) => {
                (found == *name).then_some(fields)?
            }
            (Pattern::Tuple(members), Shape::Tuple(_)) => members,
            (Pattern::Record(fields), Shape::Record(names)) => names
                .iter()
                .map(|name| {
                    let written = fields.iter().find(|(found, _)| found == name);
                    written.map_or(Pattern::Wild, |(_, field)| field.clone())
                })
                .collect(),
            (Pattern::Wild, shape) => vec![Pattern::Wild; shape.arity()],
            _ => return None,
        };
        fields.extend(row[1..].iter().cloned());
        Some(fields)
    }

    fn shape_columns(&self, column: &Column, shape: &Shape) -> Vec<Column> {
        let known = match (shape, column.map(Ty::view)) {
            (Shape::Constructor(name, arity), _) => {
                return self.field_types(column, *name, *arity);
            }
            (Shape::Tag(label, _), Some(View::Variants(tags, _))) => tags
                .iter()
                .find(|(found, _)| found == label)
                .map(|(_, fields)| fields.iter().copied().map(Some).collect()),
            (Shape::Tuple(_), Some(View::Tuple(members))) => {
                Some(members.iter().copied().map(Some).collect())
            }
            (Shape::Record(names), Some(View::Record(fields, _))) => Some(
                names
                    .iter()
                    .map(|name| {
                        let field = fields.iter().find(|(found, _)| found == name);
                        field.map(|(_, ty)| *ty)
                    })
                    .collect(),
            ),
            _ => None,
        };
        known
            .filter(|columns: &Vec<Column>| columns.len() == shape.arity())
            .unwrap_or_else(|| vec![None; shape.arity()])
    }
}

enum Shape {
    Constructor(Symbol, usize),
    Tag(Symbol, usize),
    Tuple(usize),
    Record(Vec<Symbol>),
}

impl Shape {
    const fn arity(&self) -> usize {
        match self {
            Self::Constructor(_, arity) | Self::Tag(_, arity) | Self::Tuple(arity) => *arity,
            Self::Record(names) => names.len(),
        }
    }
}

fn after(rows: &[Vec<Pattern>], keep: impl Fn(&Pattern) -> bool) -> Vec<Vec<Pattern>> {
    rows.iter()
        .filter(|row| keep(&row[0]))
        .map(|row| row[1..].to_vec())
        .collect()
}

fn is_open(column: &Column) -> bool {
    matches!(column.map(Ty::view), Some(View::Variants(_, Some(_))))
}

fn field_names<'p>(patterns: impl Iterator<Item = &'p Pattern>) -> Vec<Symbol> {
    let mut names: Vec<_> = patterns
        .filter_map(|pattern| match pattern {
            Pattern::Record(fields) => Some(fields.iter().map(|(name, _)| *name)),
            _ => None,
        })
        .flatten()
        .collect();
    names.sort_unstable();
    names.dedup();
    names
}

fn unreachable_head(module: crate::ModuleId, what: &str, found: &Unreachable) -> PassError {
    let error = failure(module, found.span, format!("this {what} cannot run"))
        .label(format!("earlier {what}s match all of these values"));
    let error = match found.covered_by {
        Some(span) => error.also(module, span, "this matches them"),
        None => error,
    };
    error.help(format!("remove this {what}, or move it up"))
}

/// Rejects a pattern that always matches but that lowering cannot unpack.
fn destructured(module: crate::ModuleId, binding: &t::Binding) -> Result<(), PassError> {
    let Some(part) = unsupported_part(&binding.pattern) else {
        return Ok(());
    };
    let message = format!("this binding cannot destructure a {part}");
    Err(failure(module, binding.pattern_span, message)
        .note("a binding destructures only records, tuples and a type's one constructor")
        .help(Alone::Binding(binding).help()))
}

fn unsupported_part(pattern: &t::Pattern) -> Option<&'static str> {
    match pattern {
        t::Pattern::Tag(..) => Some("tag"),
        t::Pattern::List(..) | t::Pattern::Ending(..) => Some("list"),
        t::Pattern::Constructor(_, parts) | t::Pattern::Tuple(parts) => {
            parts.iter().find_map(unsupported_part)
        }
        t::Pattern::Record(fields, _) => {
            fields.iter().find_map(|(_, field)| unsupported_part(field))
        }
        _ => None,
    }
}

impl Coverage<'_> {
    fn covered_alone(
        &self,
        module: crate::ModuleId,
        written: &Alone<'_>,
        text: &str,
    ) -> Result<(), PassError> {
        let patterns = written.patterns();
        if patterns.iter().all(is_irrefutable) {
            return Ok(());
        }
        let columns = written.columns();
        let rows = [patterns.to_vec()];
        let ends = from_the_end(&rows, columns.len());
        let rows = rows.iter().map(|row| self.row(row, &ends)).collect();
        let missing = self.missing(rows, &columns, ENUMERATED);
        if missing.is_empty() {
            return match written {
                Alone::Binding(binding) => destructured(module, binding),
                Alone::Lambda { .. } => Ok(()),
            };
        }
        let headline = match columns.as_slice() {
            [Some(only)] => self.every(*only),
            _ => "every case".to_owned(),
        };
        let noun = written.noun();
        let error = failure(
            module,
            written.span(text),
            format!("this {noun} does not handle {headline}"),
        );
        let error = match patterns {
            [pattern] => error.label(Self::matched(pattern)),
            _ => error.label("only arguments like these match"),
        };
        let error = match self.cases(&missing, &ends, patterns.len()).note() {
            Some(note) => error.note(note),
            None => error,
        };
        Err(error.help(written.help()))
    }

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
        // Name the fourth case instead of listing it as a count of one.
        let shown = if missing.len() == NAMED + 1 {
            missing.len()
        } else {
            NAMED.min(missing.len())
        };
        let more = (missing.len() < ENUMERATED).then(|| missing.len() - shown);
        Missing::Several(missing[..shown].iter().map(case).collect(), more)
    }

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
