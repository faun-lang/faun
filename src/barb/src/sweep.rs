//! Remove the definitions that the entry doesn't reach.
//!
//! Inlining and fusion copy definitions and leave the originals behind, often
//! without callers. Earlier passes treat every definition as reachable, so
//! these stay in the program until this pass.
//!
//! The remaining definitions keep their order but get new IDs, so a `FnId` from
//! before this pass is no longer valid. Types, constructors and constants keep
//! their IDs, and none are removed.

use super::{Expr, ExprId, FnId, Program};
use crate::index::Pool;

pub(crate) fn sweep(program: &mut Program) {
    let entry = program.entry();
    let (reached, calls) = reached_calls(program, entry);
    if reached.iter().all(|&kept| kept) {
        return;
    }
    let mut renamed = vec![None; reached.len()];
    let mut kept = Pool::default();
    for (id, function) in program.functions.iter_enumerated() {
        if reached[id.index()] {
            renamed[id.index()] = Some(kept.push(function.clone()));
        }
    }
    let renamed = |id: FnId| renamed[id.index()].expect("a reached definition");
    for expr in calls {
        let Expr::Call(callee, args) = program.expr(expr) else {
            unreachable!("a call found reaching");
        };
        program.write(expr, Expr::Call(renamed(callee), args));
    }
    program.entry = Some(renamed(entry));
    program.functions = kept;
    program.redefined();
}

/// Collect each call to rename as we find the reachable definitions.
/// Inlined bodies can share expressions, so visit each expression once.
fn reached_calls(program: &Program, entry: FnId) -> (Vec<bool>, Vec<ExprId>) {
    let mut reached = vec![false; program.functions().len()];
    let mut seen = vec![false; program.terms.exprs_count()];
    let mut calls = Vec::new();
    let mut pending = Vec::new();
    let mut visit = |callee: FnId, pending: &mut Vec<ExprId>| {
        if !std::mem::replace(&mut reached[callee.index()], true)
            && let Some(body) = program.function(callee).body()
        {
            pending.extend(program.expressions(body));
        }
    };
    visit(entry, &mut pending);
    while let Some(expr) = pending.pop() {
        if std::mem::replace(&mut seen[expr.index()], true) {
            continue;
        }
        match program.expr(expr) {
            Expr::Call(callee, _) => {
                calls.push(expr);
                visit(callee, &mut pending);
            }
            Expr::Match(_, arms) => {
                for arm in program.arms(arms) {
                    pending.extend(program.expressions(arm.body));
                }
            }
            Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => {}
        }
    }
    (reached, calls)
}
