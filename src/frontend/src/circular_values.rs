//! Rejects a value that needs itself.
//!
//! A definition without parameters is evaluated before anything reads it. If it
//! reads itself, directly or through other values, it has no result. Only reads
//! that certainly happen count, because a function may not use its argument and
//! a branch may not run.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::ast::{BinaryOp, Span};
use crate::declarations::{Function, Program};
use crate::diagnostic::PassError;
use crate::hir as h;
use crate::{Symbol, Symbols};
use faun_diagnostics::definitions::circular_value;

struct Read {
    name: Symbol,
    span: Span,
}

type Reads = HashMap<Symbol, Vec<Read>>;

pub(crate) fn check(program: &Program, symbols: &Symbols) -> Result<(), PassError> {
    let values: Vec<&Function> = program.functions.iter().filter(|it| is_value(it)).collect();
    let reads: Reads = values
        .iter()
        .map(|value| (value.name, needed(value)))
        .collect();
    for value in values {
        if let Some(cycle) = cycle_from(value.name, &reads) {
            return Err(circular(value, &cycle, symbols));
        }
    }
    Ok(())
}

fn is_value(function: &Function) -> bool {
    !function.clauses.is_empty()
        && function
            .clauses
            .iter()
            .all(|clause| clause.patterns.is_empty())
}

fn needed(value: &Function) -> Vec<Read> {
    let mut reads = Vec::new();
    for clause in &value.clauses {
        for expression in clause.body.exprs() {
            add_needed(expression, &mut reads);
        }
    }
    reads
}

fn add_needed(expression: &h::Expr, reads: &mut Vec<Read>) {
    let mut add = |inner: &h::Expr| add_needed(inner, reads);
    match &expression.kind {
        h::ExprKind::Global(name) => reads.push(Read {
            name: *name,
            span: expression.span,
        }),
        h::ExprKind::Call(called, _)
            if !matches!(
                called.kind,
                h::ExprKind::Constructor(_) | h::ExprKind::Tag(_)
            ) =>
        {
            add(called);
        }
        h::ExprKind::Method(first, ..)
        | h::ExprKind::If(first, ..)
        | h::ExprKind::Match(first, _)
        | h::ExprKind::Binary(BinaryOp::And | BinaryOp::Or, first, _) => add(first),
        h::ExprKind::Lambda(..) => {}
        _ => expression.for_each_child(add),
    }
}

/// The reads that lead from `start` back to it, in order.
fn cycle_from(start: Symbol, reads: &Reads) -> Option<Vec<&Read>> {
    let mut reached_by: HashMap<Symbol, (Symbol, &Read)> = HashMap::default();
    let mut seen = HashSet::default();
    let mut waiting = vec![start];
    while let Some(name) = waiting.pop() {
        for read in reads.get(&name).into_iter().flatten() {
            if read.name == start {
                let mut cycle = vec![read];
                let mut at = name;
                while at != start {
                    let (from, read) = reached_by[&at];
                    cycle.push(read);
                    at = from;
                }
                cycle.reverse();
                return Some(cycle);
            }
            if seen.insert(read.name) {
                reached_by.insert(read.name, (name, read));
                waiting.push(read.name);
            }
        }
    }
    None
}

fn circular(value: &Function, cycle: &[&Read], symbols: &Symbols) -> PassError {
    let reads: Vec<_> = (cycle.iter())
        .map(|read| symbols.spelling(read.name))
        .collect();
    circular_value(symbols.spelling(value.name), &reads).at(value.module, cycle[0].span)
}
