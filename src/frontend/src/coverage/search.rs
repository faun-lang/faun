//! Finds the values that no clause matches, and the clauses that no value
//! reaches.
//!
//! ```text
//! f(True, _) -> 1
//! f(_, False) -> 2
//! f(True, False) -> 3
//! ```
//!
//! No clause here matches `(False, True)`, and no value reaches the third
//! clause.
//!
//! The search takes one column at a time. It divides the values of the first
//! column into groups that the patterns tell apart ([`super::types`]), here
//! `True` and everything else. For each group it keeps the rows that can match
//! those values and continues with the next column:
//!
//! ```text
//! True:             _, False, False
//! everything else:     False
//! ```
//!
//! After the last column, a group with no rows left is a missing case
//! ([`uncovered`]). Only rows that cover their values take part in that. For
//! the other question, the search marks each clause that some value reaches,
//! and the clauses without a mark cannot run ([`unreachable`]).
//!
//! This is the usefulness algorithm from Maranget's "Warnings for pattern
//! matching", run for all clauses at once. The problem is NP-complete, because
//! a row with a wildcard belongs to every group and each column can double the
//! number of rows. The search therefore skips a group as soon as it cannot
//! add a case or a mark.

use std::cell::LazyCell;

use super::head::{Head, Outcome};
use super::pattern::Pattern;
use super::types::{Cell, Division, Group, Listed, Place, Types, is_open};
use crate::check::Ty;

/// The search stops after this many cases.
const COUNTED: usize = 64;

/// The values that no head covers, as rows of patterns.
#[derive(Debug)]
pub(super) struct Uncovered {
    pub(super) cases: Vec<Vec<Pattern>>,
    /// False when the search stopped early and there are more cases.
    pub(super) is_all: bool,
}

/// Returns the cases that no head covers, or `None` if every value is covered.
pub(super) fn uncovered(heads: &[Head], columns: &[Ty], types: &Types<'_>) -> Option<Uncovered> {
    let mut cases = cases(heads, columns, types, COUNTED + 1);
    if cases.is_empty() {
        return None;
    }
    let is_all = cases.len() <= COUNTED;
    cases.truncate(COUNTED);
    Some(Uncovered {
        cases: cases.into_iter().map(ReversedCase::into_row).collect(),
        is_all,
    })
}

pub(super) fn cover_everything(heads: &[Head], columns: &[Ty], types: &Types<'_>) -> bool {
    cases(heads, columns, types, 1).is_empty()
}

/// Returns the position of each head that no value reaches.
pub(super) fn unreachable(heads: &[Head], columns: &[Ty], types: &Types<'_>) -> Vec<usize> {
    let mut reached = Reached {
        types,
        heads: vec![false; heads.len()],
    };
    reached.mark(rows(heads), reversed(columns));
    let heads = reached.heads.iter().enumerate();
    heads
        .filter(|(_, is_reached)| !**is_reached)
        .map(|(at, _)| at)
        .collect()
}

/// Whether `earlier` by itself keeps every value from reaching `later`.
pub(super) fn covers(earlier: &Head, later: &Head, columns: &[Ty], types: &Types<'_>) -> bool {
    unreachable(&[earlier.clone(), later.clone()], columns, types).contains(&1)
}

fn cases(heads: &[Head], columns: &[Ty], types: &Types<'_>, limit: usize) -> Vec<ReversedCase> {
    let mut covering = rows(heads);
    covering.retain(|row| row.outcome == Outcome::Covers);
    uncovered_rows(covering, reversed(columns), types, limit)
}

/// The patterns of a head that are still to be matched. They are stored last
/// column first, so that the next one can be popped off the end.
#[derive(Clone)]
struct Row<'p> {
    cells: Vec<Cell<'p>>,
    head: usize,
    outcome: Outcome,
    /// Whether this branch of the search can be the first to reach the head.
    /// See [`Reached::mark`].
    is_sought: bool,
}

impl<'p> Row<'p> {
    fn with(&self, parts: impl DoubleEndedIterator<Item = Cell<'p>>) -> Self {
        let mut row = self.clone();
        row.cells.extend(parts.rev());
        row
    }

    fn matches_everything(&self) -> bool {
        self.cells.iter().all(Cell::is_wild)
    }
}

fn rows(heads: &[Head]) -> Vec<Row<'_>> {
    let heads = heads.iter().enumerate();
    heads
        .flat_map(|(head, written)| {
            written.rows.iter().map(move |row| Row {
                cells: row.patterns.iter().rev().map(Cell::Written).collect(),
                head,
                outcome: row.outcome,
                is_sought: true,
            })
        })
        .collect()
}

/// The columns in the order that a [`Row`] keeps its cells.
fn reversed(columns: &[Ty]) -> Vec<Ty> {
    columns.iter().rev().copied().collect()
}

/// The rows that can match each group of the next column's values.
struct Divided<'p> {
    division: Division<'p>,
    groups: Vec<Vec<Row<'p>>>,
    /// The rows that match the values outside every group, or `None` if there
    /// are no such values.
    others: Option<Vec<Row<'p>>>,
}

fn divide<'p>(column: Ty, rows: Vec<Row<'p>>, types: &Types<'_>) -> Divided<'p> {
    let next = |row: &Row<'p>| row.cells.last().expect("a cell for each column").clone();
    let cells: Vec<_> = rows.iter().map(next).collect();
    let division = types.divide(column, &cells);
    let has_others = types.has_others(column, &division);
    let mut groups = vec![Vec::new(); division.len()];
    let mut others = Vec::new();
    for (cell, mut row) in cells.into_iter().zip(rows) {
        row.cells.pop();
        match division.place(&cell) {
            Place::Groups(matched) => {
                for (at, parts) in matched {
                    groups[at].push(row.with(parts.into_iter()));
                }
                continue;
            }
            Place::Everywhere => {}
            Place::Unknown => row.outcome = Outcome::MayContinue,
        }
        for (at, rows) in groups.iter_mut().enumerate() {
            let parts = std::iter::repeat_n(Cell::WILD, division.parts(at).len());
            rows.push(Row {
                is_sought: row.is_sought && !has_others,
                ..row.with(parts)
            });
        }
        others.push(row);
    }
    Divided {
        division,
        groups,
        others: has_others.then_some(others),
    }
}

/// Puts the types of a group's parts in front of the columns after it.
fn with_parts(columns: &[Ty], parts: &[Ty]) -> Vec<Ty> {
    columns.iter().chain(parts.iter().rev()).copied().collect()
}

/// Patterns for a missing value, stored last column first like a [`Row`].
#[derive(Clone, Debug, PartialEq, Eq)]
struct ReversedCase(Vec<Pattern>);

impl ReversedCase {
    fn with(mut self, pattern: Pattern) -> Self {
        self.0.push(pattern);
        self
    }

    /// Replaces the patterns of a group's parts by one pattern around them.
    fn around(mut self, group: &Group) -> Self {
        let mut parts = self.0.split_off(self.0.len() - group.parts.len());
        parts.reverse();
        self.with(group.pattern(parts))
    }

    fn into_row(mut self) -> Vec<Pattern> {
        self.0.reverse();
        self.0
    }
}

/// Returns at most `limit` cases that no row covers, in the order that an
/// error lists them.
fn uncovered_rows(
    rows: Vec<Row<'_>>,
    mut columns: Vec<Ty>,
    types: &Types<'_>,
    limit: usize,
) -> Vec<ReversedCase> {
    let covers_the_rest =
        |row: &Row<'_>| row.outcome == Outcome::Covers && row.matches_everything();
    if limit == 0 || rows.iter().any(covers_the_rest) {
        return Vec::new();
    }
    let Some(column) = columns.pop() else {
        return vec![ReversedCase(Vec::new())];
    };
    let divided = divide(column, rows, types);
    let cases = match divided.others {
        // Every row that matches the others also matches each number that a
        // pattern names, so the others have all the missing cases.
        Some(others) if divided.division.always_has_others() => {
            let cases = uncovered_rows(others, columns, types, limit).into_iter();
            cases.map(|case| case.with(Pattern::Wild)).collect()
        }
        _ => uncovered_groups(divided, column, &columns, types, limit),
    };
    // Tested last, because most columns have no missing case.
    if !cases.is_empty() && !types.has_values(column) {
        return Vec::new();
    }
    cases
}

/// Returns the cases of [`uncovered_rows`] for a `column` whose values an error
/// lists one group at a time. `columns` are those after it.
fn uncovered_groups(
    Divided {
        division,
        mut groups,
        others,
    }: Divided<'_>,
    column: Ty,
    columns: &[Ty],
    types: &Types<'_>,
    limit: usize,
) -> Vec<ReversedCase> {
    // Every variant that no pattern names has the same cases.
    let in_others = LazyCell::new(|| {
        let others = others.unwrap_or_default();
        uncovered_rows(others, columns.to_vec(), types, limit)
    });
    let others = |pattern: &Pattern| -> Vec<ReversedCase> {
        let cases = in_others.iter().cloned();
        cases.map(|case| case.with(pattern.clone())).collect()
    };
    let mut found = Vec::new();
    for Listed { values, group } in types.listed(column, &division) {
        if found.len() >= limit {
            break;
        }
        if let Some(at) = group {
            let rows = std::mem::take(&mut groups[at]);
            let left = limit - found.len();
            let cases = uncovered_rows(rows, with_parts(columns, &values.parts), types, left);
            found.extend(cases.into_iter().map(|case| case.around(&values)));
        } else if !in_others.is_empty() && types.all_have_values(&values.parts) {
            let parts = vec![Pattern::Wild; values.parts.len()];
            found.extend(others(&values.pattern(parts)));
        }
    }
    if division.has_lengths() && found.len() < limit {
        join_lengths(&mut found);
    }
    if is_open(column) {
        found.extend(others(&Pattern::Wild));
    }
    found.truncate(limit);
    found
}

struct Reached<'a> {
    types: &'a Types<'a>,
    /// Whether the search has found a value that reaches each head.
    heads: Vec<bool>,
}

impl Reached<'_> {
    /// Marks the heads that some value of `columns` reaches. A clause for
    /// values that cannot exist, such as `Error(_)` in a `Result(Nat, [])`, is
    /// marked too.
    ///
    /// A row with a wildcard belongs to the values outside every group and to
    /// each group. A group can only have more rows before it, so a value of the
    /// group reaches its head only if one outside does. The row is therefore
    /// not sought in the groups. Without this rule, one clause that cannot run
    /// makes the search try every combination of groups.
    fn mark(&mut self, mut rows: Vec<Row<'_>>, mut columns: Vec<Ty>) {
        let stops_all = |row: &Row<'_>| row.outcome.stops() && row.matches_everything();
        if let Some(last) = rows.iter().position(stops_all) {
            rows.truncate(last + 1);
        }
        let is_sought = |row: &Row<'_>| row.is_sought && !self.heads[row.head];
        let Some(last) = rows.iter().rposition(is_sought) else {
            return;
        };
        rows.truncate(last + 1);
        let Some(column) = columns.pop() else {
            for row in rows {
                self.heads[row.head] = true;
            }
            return;
        };
        let divided = divide(column, rows, self.types);
        if let Some(others) = divided.others {
            self.mark(others, columns.clone());
        }
        for (at, rows) in divided.groups.into_iter().enumerate() {
            self.mark(rows, with_parts(&columns, divided.division.parts(at)));
        }
    }
}

/// Joins cases that differ only in the length of a list. `[_]` and
/// `[_, _, *_]` become `[_, *_]`. The empty list stays a case of its own.
fn join_lengths(missing: &mut Vec<ReversedCase>) {
    let mut at = 0;
    while at < missing.len() {
        let (list, rest) = missing[at].0.split_last().expect("a case has the list");
        let joined = shortened(list).into_iter().find_map(|(shorter, open)| {
            let is_shorter = |case: &ReversedCase| {
                let (list, others) = case.0.split_last().expect("a case has the list");
                *list == shorter && others == rest
            };
            Some((missing.iter().position(is_shorter)?, open))
        });
        match joined {
            Some((shorter, open)) => {
                *missing[at].0.last_mut().expect("a case has the list") = open;
                missing.remove(shorter);
                at -= usize::from(shorter < at);
            }
            None => at += 1,
        }
    }
}

/// For an open list such as `[a, _, *_]`, returns the shorter list `[a]` and the
/// open list `[a, *_]` that matches both. A list with a wildcard on each side
/// of `*_` has two such pairs.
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
