//! Finds powers that are only used by a remainder in the same body, as in
//! `base ** exponent % modulus`.
//!
//! The two can be computed together. Moving the power down to the remainder is
//! safe, because a power always ends and has no effects. The bindings of the
//! operands stay where they are, even if the modulus is computed after the
//! power.
use rustc_hash::{FxHashMap, FxHashSet};

use super::{Callee, Class, Lowering};
use barb::{Atom, Body, Expr, ExprId, Operation, Program};

#[derive(Default)]
pub(super) struct Plan {
    skipped: FxHashSet<usize>,
    modular: FxHashMap<usize, [Atom; 3]>,
}

impl Plan {
    pub(super) fn skips(&self, at: usize) -> bool {
        self.skipped.contains(&at)
    }

    pub(super) fn at(&self, at: usize) -> Option<[Atom; 3]> {
        self.modular.get(&at).copied()
    }
}

pub(super) fn find(lowering: &Lowering<'_>, body: Body, start: usize) -> Plan {
    let program = lowering.barb;
    let bindings = program.bindings(body.bindings);
    let mut candidates = Vec::new();
    let expressions = || bindings.iter().copied().chain(std::iter::once(body.tail));
    for (at, expr) in expressions().enumerate() {
        let Some([power, modulus]) = operands(lowering, expr, Operation::Mod) else {
            continue;
        };
        let Some(from) = power.0.index().checked_sub(start).filter(|&from| from < at) else {
            continue;
        };
        // A power that fits in a word is computed directly. A power of two is
        // just a shift.
        if lowering.width(bindings[from]) == Class::Natural
            && let Some([base, exponent]) = operands(lowering, bindings[from], Operation::Pow)
        {
            candidates.push((from, at, [base, exponent, modulus]));
        }
    }

    let mut plan = Plan::default();
    if candidates.is_empty() {
        return plan;
    }
    let mut reads = vec![0u8; bindings.len()];
    for (at, expression) in expressions().enumerate() {
        count(program, expression, start, &mut reads[..at]);
    }
    for (from, at, inputs) in candidates {
        if reads[from] == 1 {
            plan.skipped.insert(from);
            plan.modular.insert(at, inputs);
        }
    }
    plan
}

fn operands(lowering: &Lowering<'_>, expr: ExprId, op: Operation) -> Option<[Atom; 2]> {
    let Expr::Call(function, args) = lowering.barb.expr(expr) else {
        return None;
    };
    if !matches!(lowering.callees[function.index()], Callee::Instruction(found) if found == op) {
        return None;
    }
    lowering.barb.atoms(args).try_into().ok()
}

/// Counts the uses of the outer body's locals, including uses in nested arms.
/// `reads` only covers the locals bound so far, because an arm can reuse the
/// numbers of later ones.
fn count(program: &Program, expression: ExprId, start: usize, reads: &mut [u8]) {
    let mut read = |atom: Atom| {
        if let Some(slot) = atom
            .0
            .index()
            .checked_sub(start)
            .and_then(|at| reads.get_mut(at))
        {
            *slot = slot.saturating_add(1);
        }
    };
    match program.expr(expression) {
        Expr::Atom(atom) => read(atom),
        Expr::Call(_, args) | Expr::Con(_, args) => {
            program.atoms(args).iter().copied().for_each(read);
        }
        Expr::Static(_) => (),
        Expr::Match(atom, arms) => {
            read(atom);
            for arm in program.arms(arms) {
                for &binding in program.bindings(arm.body.bindings) {
                    count(program, binding, start, reads);
                }
                count(program, arm.body.tail, start, reads);
            }
        }
    }
}
