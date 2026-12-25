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
    let Reachability {
        functions: reached,
        calls,
    } = reached(program, entry);
    if reached.iter().all(|&kept| kept) {
        return;
    }
    let mut renamed = vec![None; reached.len()];
    let mut kept = Pool::default();
    for (at, function) in program.functions.iter().enumerate() {
        if reached[at] {
            renamed[at] = Some(kept.push(function.clone()));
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

pub(super) struct Reachability {
    pub(super) functions: Vec<bool>,
    pub(super) calls: Vec<ExprId>,
}

/// Returns whether `entry` reaches each definition, and every call in those it
/// reaches. A call that several bodies share is listed once.
pub(super) fn reached(program: &Program, entry: FnId) -> Reachability {
    let mut reached = vec![false; program.functions.len()];
    let mut seen = vec![false; program.terms.exprs_count()];
    let mut calls = Vec::new();
    let mut waiting = vec![entry];
    while let Some(id) = waiting.pop() {
        if std::mem::replace(&mut reached[id.index()], true) {
            continue;
        }
        let Some(body) = program.functions[id].body() else {
            continue;
        };
        let mut exprs: Vec<_> = program.bindings(body.bindings).to_vec();
        exprs.push(body.tail);
        while let Some(expr) = exprs.pop() {
            if std::mem::replace(&mut seen[expr.index()], true) {
                continue;
            }
            match program.expr(expr) {
                Expr::Call(callee, _) => {
                    waiting.push(callee);
                    calls.push(expr);
                }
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
    Reachability {
        functions: reached,
        calls,
    }
}
