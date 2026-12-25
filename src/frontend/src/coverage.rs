//! Checks that patterns match every value, and that each clause can run.
//!
//! ```text
//! f(True, _) -> 1
//! f(_, False) -> 2
//! f(True, False) -> 3
//! ```
//!
//! This function has two errors. No clause matches `f(False, True)`, and the
//! third clause cannot run, because the first two match all of its values. The
//! same two rules apply to the arms of an `is`. A binding or a lambda has only
//! one pattern, so that pattern must match every value. An `is` test that always
//! succeeds gets a warning.
//!
//! A clause with a guard or a range does not count as covering its values. A
//! guard can be false, and a range compiles to comparisons that can fail.
//!
//! The check runs before specialization. Its errors can then show the types that
//! the programmer wrote, and it also checks generic functions that are never
//! called.
//!
//! [`within`] finds the patterns, and [`head`] and [`pattern`] convert them for
//! the search. [`search`] finds the errors, using [`types`] to divide the values
//! of a type. [`report`] and [`cases`] write the messages.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::ast::Span;
use crate::check::{Environment, Ty};
use crate::context::Context;
use crate::declarations::Data;
use crate::diagnostic::PassError;
use crate::typed as t;
use crate::{ModuleId, Symbol};
use faun_diagnostics::coverage::{Branch, Overlap};

mod cases;
mod certain_tests;
mod head;
mod numbers;
mod pattern;
mod report;
mod search;
mod types;
mod within;

pub(crate) use certain_tests::CertainTest;
use head::Head;
use report::Report;
use types::Types;
use within::{Match, SolePattern, Within};

/// The declarations that the checked functions refer to.
pub(crate) struct Declared<'a> {
    pub(crate) data: &'a HashMap<Symbol, Data>,
    pub(crate) environment: &'a Environment,
    pub(crate) visible_constructors: &'a HashMap<ModuleId, HashSet<Symbol>>,
}

/// Checks `functions` and returns the `is` tests in them that always succeed.
pub(crate) fn check(
    functions: &[t::Function],
    declared: &Declared<'_>,
    cx: &Context,
) -> Result<Vec<CertainTest>, PassError> {
    let types = Types::new(declared.data, declared.environment, cx);
    let mut certain = Vec::new();
    for function in functions {
        if let t::Definition::Body(clauses) = &function.definition {
            let text = cx.source(function.module).text();
            let checker = Checker {
                report: Report {
                    types: &types,
                    visible_constructors: declared.visible_constructors,
                    module: function.module,
                    text,
                },
            };
            checker.function(function, clauses)?;
            certain.extend(certain_tests::find(function.module, clauses, &types, text));
        }
    }
    Ok(certain)
}

struct Checker<'a> {
    report: Report<'a>,
}

impl Checker<'_> {
    fn function(&self, function: &t::Function, clauses: &[t::Clause]) -> Result<(), PassError> {
        let first = &clauses[0];
        let columns = &first.signature.parameters;
        let heads: Vec<_> = clauses
            .iter()
            .map(|clause| self.head(&clause.patterns, clause.guard.is_some()))
            .collect();
        if let Some(uncovered) = search::uncovered(&heads, columns, self.report.types) {
            return Err(self
                .report
                .uncovered_function(function, clauses, &uncovered));
        }
        // A clause of a derived method that cannot run is not the programmer's
        // mistake.
        if first.is_written() {
            let spans: Vec<_> = clauses.iter().map(t::Clause::parameters_span).collect();
            self.all_run(Branch::Clause, &heads, columns, &spans)?;
        }
        let Within { sole, matches } = Within::of(clauses);
        for sole in &sole {
            self.sole(sole)?;
        }
        for found in &matches {
            self.arms(found)?;
        }
        Ok(())
    }

    fn arms(&self, Match { value, arms }: &Match<'_>) -> Result<(), PassError> {
        let columns = [value.ty];
        let heads: Vec<_> = arms
            .iter()
            .map(|arm| self.head(std::slice::from_ref(&arm.pattern), arm.guard.is_some()))
            .collect();
        if let Some(uncovered) = search::uncovered(&heads, &columns, self.report.types) {
            return Err(self.report.uncovered_match(value, arms, &uncovered));
        }
        let spans: Vec<_> = arms.iter().map(|arm| arm.pattern_span).collect();
        self.all_run(Branch::Arm, &heads, &columns, &spans)
    }

    fn sole(&self, sole: &SolePattern<'_>) -> Result<(), PassError> {
        let head = Head::unguarded(sole.patterns(), self.report.types.prelude);
        if let Some(uncovered) = search::uncovered(&[head], &sole.columns(), self.report.types) {
            return Err(self.report.uncovered_sole(sole, &uncovered));
        }
        Ok(())
    }

    fn head(&self, patterns: &[t::Pattern], is_guarded: bool) -> Head {
        Head::read(patterns, is_guarded, self.report.types.prelude)
    }

    /// Returns an error for the first clause or arm that no value reaches.
    ///
    /// A clause below a range can be needed although it cannot run. In
    /// `f(0.._) -> 1`, `f(Zero) -> 2`, `f(Succ(_)) -> 3`, the range does not count
    /// as covering its values, so removing `f(Zero)` would leave a missing case.
    fn all_run(
        &self,
        branch: Branch,
        heads: &[Head],
        columns: &[Ty],
        spans: &[Span],
    ) -> Result<(), PassError> {
        let is_needed = |at: usize| {
            let mut others = heads.to_vec();
            others.remove(at);
            !search::cover_everything(&others, columns, self.report.types)
        };
        let unreachable = search::unreachable(heads, columns, self.report.types);
        if let Some(at) = unreachable.into_iter().find(|at| !is_needed(*at)) {
            let overlap = self.overlap(&heads[at], &heads[..at], columns, spans);
            return Err(self.report.unreachable(branch, spans[at], overlap));
        }
        Ok(())
    }

    /// Compares a head that cannot run with each earlier one.
    fn overlap(&self, head: &Head, earlier: &[Head], columns: &[Ty], spans: &[Span]) -> Overlap {
        let covers = |a: &Head, b: &Head| search::covers(a, b, columns, self.report.types);
        let covering = earlier
            .iter()
            .zip(spans)
            .find(|(earlier, _)| covers(earlier, head));
        match covering {
            Some((earlier, span)) if covers(head, earlier) => {
                Overlap::Same(self.report.earlier(*span))
            }
            Some((_, span)) => Overlap::Narrower(self.report.earlier(*span)),
            None if earlier.iter().any(|earlier| covers(head, earlier)) => Overlap::Wider,
            None => Overlap::Partial,
        }
    }
}

#[cfg(test)]
mod tests;
