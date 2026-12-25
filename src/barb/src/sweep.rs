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
    let reached = program.graph().reached(entry);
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
    for expr in calls(program, &reached) {
        let Expr::Call(callee, args) = program.expr(expr) else {
            unreachable!("a call found reaching");
        };
        program.write(expr, Expr::Call(renamed(callee), args));
    }
    program.entry = Some(renamed(entry));
    program.functions = kept;
    program.redefined();
}

/// Every call in the functions that are `reached`. Bodies can share an
/// expression, but it is only listed once.
fn calls(program: &Program, reached: &[bool]) -> Vec<ExprId> {
    let mut seen = vec![false; program.terms.exprs_count()];
    let mut calls = Vec::new();
    let functions = program.function_ids().filter(|id| reached[id.index()]);
    for body in functions.filter_map(|id| program.function(id).body()) {
        let mut exprs = program.bindings(body.bindings).to_vec();
        exprs.push(body.tail);
        while let Some(expr) = exprs.pop() {
            if std::mem::replace(&mut seen[expr.index()], true) {
                continue;
            }
            match program.expr(expr) {
                Expr::Call(..) => calls.push(expr),
                Expr::Match(_, arms) => {
                    for arm in program.arms(arms) {
                        exprs.extend_from_slice(program.bindings(arm.body.bindings));
                        exprs.push(arm.body.tail);
                    }
                }
                Expr::Atom(_) | Expr::Con(..) | Expr::Static(_) => {}
            }
        }
    }
    calls
}
