//! Check pattern coverage on typed HIR.
//!
//! Coverage runs before specialization so unused generic definitions are
//! checked. It uses Maranget's usefulness algorithm. A guard or scalar test
//! cannot cover a constructor completely.
//!
//! A list is split by its length, so that its first and last elements are
//! separate columns. Lists too long for an exact pattern to match, and long
//! enough that no pattern's ends meet, are all covered alike.
//!
//! The same algorithm finds a clause or arm that earlier ones leave nothing
//! to match.

// Keeping exhaustive matches together exposes omitted pattern variants.
#![allow(
    clippy::too_many_lines,
    reason = "functions here predate the 40-line limit and are still to split"
)]

use crate::literal::Sign;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use num_bigint::{BigInt, BigUint};

use crate::ast::Span;
use crate::blessed::PreludeIds;
use crate::check::{Ty, View};
use crate::context::Context;
use crate::diagnostic::PassError;
use crate::hir as h;
use crate::typed as t;
use crate::{ModuleId, Symbol, Symbols};
use faun_diagnostics::warnings::Warning;
use faun_syntax::ungrouped;

mod certain_tests;
mod gaps;
mod numbers;

use certain_tests::CertainTest;
use faun_diagnostics::coverage::{Branch, Overlap};
use gaps::unreachable_head;

type Column = Option<Ty>;

/// Cap example enumeration to bound diagnostic cost.
const ENUMERATED: usize = 64;

const NAMED: usize = 3;

/// Check newly added definitions, starting at `from`.
pub(crate) fn check(
    program: &t::Program,
    from: usize,
    visible_constructors: &VisibleConstructors,
    cx: &mut Context,
) -> Result<(), PassError> {
    let checker = Coverage::new(program, visible_constructors, cx);
    let functions = &program.functions[from..];
    covered(functions, &checker, cx)?;
    let mut certain = Vec::new();
    for function in functions {
        let source = cx.source(function.module).text();
        certain.extend(certain_tests::find(function, &checker, source));
    }
    for CertainTest { at, instead } in certain {
        cx.warnings.add(at, Warning::CertainTest { instead });
    }
    Ok(())
}

type VisibleConstructors = HashMap<ModuleId, HashSet<Symbol>>;

fn covered(
    functions: &[t::Function],
    checker: &Coverage<'_>,
    cx: &Context,
) -> Result<(), PassError> {
    for function in functions {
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
        let rows: Vec<_> = rows.iter().map(|row| checker.row(row)).collect();
        let missing = checker.missing(&rows, &columns, ENUMERATED);
        if !missing.is_empty() {
            let text = cx.source(function.module).text();
            return Err(checker.uncovered_function(function, clauses, &missing, text));
        }
        let heads: Vec<_> = clauses.iter().map(Head::of_clause).collect();
        // The compiler writes a derived member's clauses, so none is a mistake.
        let is_written = first.pattern_spans.len() == first.patterns.len();
        if is_written && let Some(found) = checker.unreachable(&heads, &columns) {
            let text = cx.source(function.module).text();
            return Err(unreachable_head(
                function.module,
                Branch::Clause,
                &found,
                text,
            ));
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
            let rows: Vec<_> = rows.iter().map(|row| checker.row(row)).collect();
            let column = [Some(value.ty)];
            let missing = checker.missing(&rows, &column, ENUMERATED);
            if !missing.is_empty() {
                return Err(checker.uncovered_match(function.module, value, arms, &missing));
            }
            let heads: Vec<_> = arms.iter().map(Head::of_arm).collect();
            if let Some(found) = checker.unreachable(&heads, &column) {
                let text = cx.source(function.module).text();
                return Err(unreachable_head(function.module, Branch::Arm, &found, text));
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
            span: clause.parameters_span(),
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
}

/// Finding such a row first keeps the search from splitting every other column.
fn matches_everything(row: &[Pattern]) -> bool {
    row.iter().all(|pattern| *pattern == Pattern::Wild)
}

struct Unreachable {
    span: Span,
    /// The one earlier clause or arm that matches all it does.
    covered_by: Option<Span>,
    overlap: Overlap,
}

fn spanning(spans: &[Span]) -> Option<Span> {
    let (first, last) = (spans.first()?, spans.last()?);
    Some(first.through(*last))
}

struct Declaration<'a> {
    parameters: &'a [Symbol],
    fields: HashMap<Symbol, &'a [h::Type]>,
}

fn unwrapped(pattern: &t::Pattern) -> &t::Pattern {
    match pattern {
        t::Pattern::As(_, pattern) => unwrapped(pattern),
        pattern => pattern,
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
    /// A range covers no constructor wholly. An end left out is open.
    Range(Option<BigInt>, Option<BigInt>),
    /// A string covers only itself.
    Text(Vec<u8>),
    /// The fields are ordered by name. Omitted fields match any value.
    Record(Vec<(Symbol, Self)>),
    Tuple(Vec<Self>),
    /// A list of exactly these elements.
    List(Vec<Self>),
    /// A list that begins with the first elements and ends with the others.
    Open(Vec<Self>, Vec<Self>),
    /// Some values, not known which.
    Partial,
}

impl Pattern {
    /// The list pattern `[first, *middle, last]`.
    fn around(mut first: Vec<Self>, middle: Self, mut last: Vec<Self>) -> Self {
        match middle {
            Self::Wild if first.is_empty() && last.is_empty() => Self::Wild,
            Self::Wild => Self::Open(first, last),
            Self::List(elements) => {
                first.extend(elements);
                first.append(&mut last);
                Self::List(first)
            }
            Self::Open(more, mut end) => {
                first.extend(more);
                end.append(&mut last);
                Self::Open(first, end)
            }
            _ => Self::Partial,
        }
    }

    /// Whether this matches all that a number, a range or a string does.
    fn includes(&self, scalar: &Self) -> bool {
        let Self::Range(start, end) = self else {
            return *self == Self::Wild || self == scalar;
        };
        let (first, last) = match scalar {
            Self::Number(magnitude, sign) => {
                let number = Some(signed(magnitude, *sign));
                (number.clone(), number)
            }
            Self::Range(first, last) => (first.clone(), last.clone()),
            _ => return false,
        };
        (start.is_none() || (first.is_some() && *start <= first))
            && end
                .as_ref()
                .is_none_or(|end| last.is_some_and(|last| last <= *end))
    }
}

fn signed(magnitude: &BigUint, sign: Sign) -> BigInt {
    let number = BigInt::from(magnitude.clone());
    if sign.is_negative() { -number } else { number }
}

struct Coverage<'a> {
    prelude: &'a PreludeIds,
    symbols: &'a Symbols,
    visible_constructors: &'a VisibleConstructors,
    owners: HashMap<Symbol, Symbol>,
    constructors: HashMap<Symbol, Vec<(Symbol, usize)>>,
    declarations: HashMap<Symbol, Declaration<'a>>,
}

impl<'a> Coverage<'a> {
    fn new(
        program: &'a t::Program,
        visible_constructors: &'a VisibleConstructors,
        cx: &'a Context,
    ) -> Self {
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
            prelude: &cx.prelude,
            symbols: &cx.symbols,
            visible_constructors,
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
            t::Pattern::Number {
                magnitude, sign, ..
            } => Pattern::Number(magnitude.clone(), *sign),
            t::Pattern::Range(start, end) => {
                let [start, end] = [start, end].map(|end| {
                    end.as_ref()
                        .map(|bound| signed(&bound.magnitude, bound.sign))
                });
                Pattern::Range(start, end)
            }
            t::Pattern::String(bytes) => Pattern::Text(bytes.clone()),
            t::Pattern::List(first, rest) => {
                let rest = rest
                    .as_ref()
                    .map_or_else(|| Pattern::List(Vec::new()), |rest| self.pattern(rest));
                Pattern::around(self.row(first), rest, Vec::new())
            }
            t::Pattern::Ending(front, last) => {
                Pattern::around(Vec::new(), self.pattern(front), self.row(last))
            }
            t::Pattern::Record(fields, _) => {
                let mut fields: Vec<_> = fields
                    .iter()
                    .map(|(name, field)| (*name, self.pattern(field)))
                    .collect();
                if fields.iter().all(|(_, field)| *field == Pattern::Wild) {
                    return Pattern::Wild;
                }
                fields.sort_by_key(|(name, _)| *name);
                Pattern::Record(fields)
            }
            t::Pattern::Tuple(members) => {
                let members = self.row(members);
                if matches_everything(&members) {
                    return Pattern::Wild;
                }
                Pattern::Tuple(members)
            }
        }
    }

    fn missing(
        &self,
        rows: &[Vec<Pattern>],
        columns: &[Column],
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        if budget == 0 || rows.iter().any(|row| matches_everything(row)) {
            return Vec::new();
        }
        if columns.is_empty() {
            return vec![Vec::new()];
        }
        let column = &columns[0];
        if is_empty_row(column) {
            return Vec::new();
        }
        let heads: Vec<_> = rows.iter().map(|row| &row[0]).collect();
        let shapes = self.shapes(&heads, column);
        if shapes.is_empty() {
            let is_of_unknown_type = rows
                .iter()
                .any(|row| matches!(row[0], Pattern::Constructor(..) | Pattern::Tag(..)));
            if is_of_unknown_type {
                return Vec::new();
            }
            return self.missing_default(rows, columns, budget);
        }
        let mut found = Vec::new();
        for shape in &shapes {
            let opened = self.all_opened(rows, shape);
            let nested = self.nested(columns, shape);
            let missing = self.missing(&opened, &nested, budget - found.len());
            found.extend(missing.into_iter().map(|mut fields| {
                let rest = fields.split_off(shape.arity());
                let mut row = vec![shape.of(fields)];
                row.extend(rest);
                row
            }));
        }
        if matches!(shapes.last(), Some(Shape::Open { .. })) && found.len() < budget {
            join_lengths(&mut found);
        }
        // Only a wildcard can cover tags from an open row tail.
        if is_open(column) {
            found.extend(self.missing_default(rows, columns, budget - found.len()));
        }
        found
    }

    fn missing_default(
        &self,
        rows: &[Vec<Pattern>],
        columns: &[Column],
        budget: usize,
    ) -> Vec<Vec<Pattern>> {
        let rest = after(rows, |found| matches!(found, Pattern::Wild));
        let mut missing = self.missing(&rest, &columns[1..], budget);
        for row in &mut missing {
            row.insert(0, Pattern::Wild);
        }
        missing
    }

    fn as_constructor(&self, head: &Pattern, owner: Symbol) -> Option<Pattern> {
        match head {
            Pattern::Number(magnitude, sign) => self.numeral(magnitude, *sign, owner),
            Pattern::Range(..) | Pattern::Partial | Pattern::Text(_) => None,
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

    fn row(&self, row: &[t::Pattern]) -> Vec<Pattern> {
        row.iter().map(|pattern| self.pattern(pattern)).collect()
    }
}

impl Coverage<'_> {
    /// The first head that earlier unguarded ones leave nothing to match.
    fn unreachable(&self, heads: &[Head<'_>], columns: &[Column]) -> Option<Unreachable> {
        let mut covering: Vec<Span> = Vec::new();
        let mut earlier: Vec<Vec<Pattern>> = Vec::new();
        for head in heads {
            let rows: Vec<_> = t::Pattern::rows(head.patterns)
                .iter()
                .map(|row| self.row(row))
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
                let covers =
                    |other: &Vec<Pattern>| !head.guarded && !self.is_useful(&rows, other, columns);
                let covers_clause = |span: Span| {
                    let clause = earlier.iter().zip(&covering);
                    clause
                        .filter(|(_, of)| **of == span)
                        .all(|(row, _)| covers(row))
                };
                let overlap = match covered_by {
                    Some(earlier) if covers_clause(earlier) => Overlap::Same,
                    Some(_) => Overlap::Narrower,
                    None if covering.iter().any(|span| covers_clause(*span)) => Overlap::Wider,
                    None => Overlap::Partial,
                };
                return Some(Unreachable {
                    span: head.span,
                    covered_by,
                    overlap,
                });
            }
            if !head.guarded {
                covering.extend(rows.iter().map(|_| head.span));
                earlier.extend(rows);
            }
        }
        None
    }

    /// Whether `row` matches a value that no row of `earlier` does. A number, a
    /// range or a string is held against each earlier one apart, so a range
    /// that only several of them cover together is taken for useful.
    fn is_useful(&self, earlier: &[Vec<Pattern>], row: &[Pattern], columns: &[Column]) -> bool {
        if earlier.iter().any(|row| matches_everything(row)) {
            return false;
        }
        let Some(head) = row.first() else {
            return true;
        };
        if matches!(
            head,
            Pattern::Number(..) | Pattern::Range(..) | Pattern::Text(_)
        ) {
            let rest = after(earlier, |found| found.includes(head));
            if !self.is_useful(&rest, &row[1..], &columns[1..]) {
                return false;
            }
        }
        match head {
            Pattern::Number(..) | Pattern::Text(_) => return true,
            // Constructors may cover it together, as `0` and `Succ(_)` do.
            Pattern::Range(..) | Pattern::Partial => {
                let mut widened = row.to_vec();
                widened[0] = Pattern::Wild;
                return self.is_useful(earlier, &widened, columns);
            }
            _ => {}
        }
        let heads: Vec<_> = earlier.iter().map(|row| &row[0]).chain([head]).collect();
        let shapes = self.shapes(&heads, &columns[0]);
        if shapes.is_empty() || (*head == Pattern::Wild && is_open(&columns[0])) {
            let rest = after(earlier, |found| matches!(found, Pattern::Wild));
            if self.is_useful(&rest, &row[1..], &columns[1..]) {
                return true;
            }
        }
        shapes.iter().any(|shape| {
            self.opened(row, shape).is_some_and(|row| {
                let earlier = self.all_opened(earlier, shape);
                self.is_useful(&earlier, &row, &self.nested(columns, shape))
            })
        })
    }

    /// The shapes a value of the column can have, where `heads` look inside it.
    fn shapes(&self, heads: &[&Pattern], column: &Column) -> Vec<Shape> {
        heads
            .iter()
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
                    Some(View::Variants(tags, _)) => {
                        // Sort tags by name to make missing-case diagnostics
                        // deterministic.
                        let mut tags: Vec<_> = tags
                            .iter()
                            .map(|(label, fields)| (*label, fields.len()))
                            .collect();
                        self.symbols.sort_named(&mut tags);
                        Some(
                            tags.into_iter()
                                .map(|(label, arity)| Shape::Tag(label, arity))
                                .collect(),
                        )
                    }
                    _ => None,
                },
                Pattern::Tuple(members) => Some(vec![Shape::Tuple(members.len())]),
                Pattern::Record(_) => Some(vec![Shape::Record(self.field_names(heads, column))]),
                Pattern::List(_) | Pattern::Open(..) => Some(list_shapes(heads)),
                Pattern::Wild
                | Pattern::Number(..)
                | Pattern::Range(..)
                | Pattern::Partial
                | Pattern::Text(_) => None,
            })
            .unwrap_or_default()
    }

    /// Use the type's fields when known, because an omitted field matches any
    /// value.
    fn field_names(&self, heads: &[&Pattern], column: &Column) -> Vec<Symbol> {
        let mut names: Vec<_> = match column.map(Ty::view) {
            Some(View::Record(fields, _)) => fields.iter().map(|(name, _)| *name).collect(),
            _ => heads
                .iter()
                .filter_map(|head| match head {
                    Pattern::Record(fields) => Some(fields.iter().map(|(name, _)| *name)),
                    _ => None,
                })
                .flatten()
                .collect(),
        };
        names.sort_by(|a, b| self.symbols.order(*a, *b));
        names.dedup();
        names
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
            (Pattern::List(elements), Shape::List(length)) => {
                (elements.len() == *length).then_some(elements)?
            }
            (Pattern::Open(mut first, last), Shape::List(_) | Shape::Open { .. }) => {
                let between = shape.arity().checked_sub(first.len() + last.len())?;
                first.extend(vec![Pattern::Wild; between]);
                first.extend(last);
                first
            }
            (Pattern::Wild, shape) => vec![Pattern::Wild; shape.arity()],
            _ => return None,
        };
        fields.extend(row[1..].iter().cloned());
        Some(fields)
    }

    fn all_opened(&self, rows: &[Vec<Pattern>], shape: &Shape) -> Vec<Vec<Pattern>> {
        rows.iter()
            .filter_map(|row| self.opened(row, shape))
            .collect()
    }

    /// The columns of [`Self::opened`] rows.
    fn nested(&self, columns: &[Column], shape: &Shape) -> Vec<Column> {
        let mut nested = self.shape_columns(&columns[0], shape);
        nested.extend(columns[1..].iter().copied());
        nested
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
            (Shape::List(_) | Shape::Open { .. }, Some(View::Named(_, elements))) => elements
                .first()
                .map(|element| vec![Some(*element); shape.arity()]),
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
    /// A list of this length.
    List(usize),
    /// A list of at least `first + last` elements.
    Open {
        first: usize,
        last: usize,
    },
}

impl Shape {
    const fn arity(&self) -> usize {
        match self {
            Self::Constructor(_, arity)
            | Self::Tag(_, arity)
            | Self::Tuple(arity)
            | Self::List(arity) => *arity,
            Self::Open { first, last } => *first + *last,
            Self::Record(names) => names.len(),
        }
    }

    /// The pattern of this shape with `fields` inside it.
    fn of(&self, mut fields: Vec<Pattern>) -> Pattern {
        match self {
            Self::Constructor(name, _) => Pattern::Constructor(*name, fields),
            Self::Tag(label, _) => Pattern::Tag(*label, fields),
            Self::Tuple(_) => Pattern::Tuple(fields),
            Self::Record(names) => Pattern::Record(names.iter().copied().zip(fields).collect()),
            Self::List(_) => Pattern::List(fields),
            Self::Open { first, .. } => {
                let last = if matches_everything(&fields[*first..]) {
                    Vec::new()
                } else {
                    fields.split_off(*first)
                };
                Pattern::Open(fields, last)
            }
        }
    }
}

fn list_shapes(heads: &[&Pattern]) -> Vec<Shape> {
    let (mut exact, mut first, mut last) = (0, 0, 0);
    for head in heads {
        match head {
            Pattern::List(elements) => exact = exact.max(elements.len() + 1),
            Pattern::Open(start, end) => {
                first = first.max(start.len());
                last = last.max(end.len());
            }
            _ => {}
        }
    }
    let length = exact.max(first + last);
    let open = Shape::Open {
        first: length - last,
        last,
    };
    (0..length).map(Shape::List).chain([open]).collect()
}

/// Joins a missing list onto the longer ones it differs from by one element
/// that can be anything: `[_]` and `[_, _, *_]` are `[_, *_]`. The empty list
/// stays apart.
fn join_lengths(missing: &mut Vec<Vec<Pattern>>) {
    let mut at = 0;
    while at < missing.len() {
        let joined = shortened(&missing[at][0])
            .into_iter()
            .find_map(|(list, open)| {
                let shorter = missing
                    .iter()
                    .position(|row| row[0] == list && row[1..] == missing[at][1..])?;
                Some((shorter, open))
            });
        match joined {
            Some((shorter, open)) => {
                missing[at][0] = open;
                missing.remove(shorter);
                at -= usize::from(shorter < at);
            }
            None => at += 1,
        }
    }
}

/// The list one shorter than an open one matches, and the open list that
/// matches both, for each element beside the gap that can be anything.
fn shortened(pattern: &Pattern) -> Vec<(Pattern, Pattern)> {
    let Pattern::Open(first, last) = pattern else {
        return Vec::new();
    };
    if first.len() + last.len() < 2 {
        return Vec::new();
    }
    let without = |first: &[Pattern], last: &[Pattern]| {
        let shorter = Pattern::List([first, last].concat());
        (shorter, Pattern::Open(first.to_vec(), last.to_vec()))
    };
    let from_last = match last.as_slice() {
        [Pattern::Wild, last @ ..] => Some(without(first, last)),
        _ => None,
    };
    let from_first = match first.as_slice() {
        [first @ .., Pattern::Wild] => Some(without(first, last)),
        _ => None,
    };
    from_last.into_iter().chain(from_first).collect()
}

fn after(rows: &[Vec<Pattern>], keep: impl Fn(&Pattern) -> bool) -> Vec<Vec<Pattern>> {
    rows.iter()
        .filter(|row| keep(&row[0]))
        .map(|row| row[1..].to_vec())
        .collect()
}

/// A closed row with no tags has no values, so no case of it can be missing.
fn is_empty_row(column: &Column) -> bool {
    matches!(column.map(Ty::view), Some(View::Variants(tags, None)) if tags.is_empty())
}

fn is_open(column: &Column) -> bool {
    matches!(column.map(Ty::view), Some(View::Variants(_, Some(_))))
}

impl Coverage<'_> {
    fn covered_alone(
        &self,
        module: ModuleId,
        written: &Alone<'_>,
        text: &str,
    ) -> Result<(), PassError> {
        let patterns = written.patterns();
        if patterns.iter().all(is_irrefutable) {
            return Ok(());
        }
        let columns = written.columns();
        let rows = t::Pattern::rows(patterns);
        let rows: Vec<_> = rows.iter().map(|row| self.row(row)).collect();
        let missing = self.missing(&rows, &columns, ENUMERATED);
        if missing.is_empty() {
            return Ok(());
        }
        if let Alone::Lambda { expression, .. } = written
            && let Some(found) = ungrouped::find(text, |found| found.lambda == expression.span)
        {
            return Err(found.message.at(module, found.at));
        }
        Err(self.uncovered_alone(module, written, &missing, text))
    }
}

fn written(ty: &h::Type, bound: &HashMap<Symbol, Ty>) -> Column {
    let all = |types: &[h::Type]| -> Option<Vec<Ty>> {
        types.iter().map(|ty| written(ty, bound)).collect()
    };
    Some(match ty {
        h::Type::Named(name, arguments) => Ty::named(*name, all(arguments)?),
        h::Type::Variable(variable) => *bound.get(variable)?,
        h::Type::Hole => return None,
        h::Type::Function(parameters, arrow, result) => {
            Ty::function(all(parameters)?, *arrow, written(result, bound)?)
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

#[cfg(test)]
mod tests;
