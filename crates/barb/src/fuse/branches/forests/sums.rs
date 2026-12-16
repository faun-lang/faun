//! Fold results used only through their sum can share a state. The first
//! result carries all contributions. The others return their seeds, so
//! each seed still contributes exactly once, even on an empty list.

use super::{Body, Expr, ExprId, FnId, Fold, HashMap, Program, Read, Recognised, Use, walk};
use crate::Operation;

// Map each summand to the highest addition reached through single uses.
// Stop at anything else, including an addition whose answer is shared.
pub(super) fn roots(
    p: &Program,
    known: &Recognised,
    body: Body,
    base: usize,
) -> HashMap<ExprId, ExprId> {
    let bindings = p.bindings(body.bindings);
    let reads = walk::live_reads(p, body, base);
    let mut roots = HashMap::default();
    for &e in bindings.iter().chain([&body.tail]).rev() {
        if let Expr::Call(f, args) = p.expr(e)
            && known.operations.get(f.index()) == Some(&Some(Operation::Add))
        {
            let root = roots.get(&e).copied().unwrap_or(e);
            for a in p.atoms(args) {
                if let Some(i) = a.0.index().checked_sub(base)
                    && reads[i] == 1
                {
                    roots.insert(bindings[i], root);
                }
            }
        }
    }
    roots
}

// A child answer must itself be a summand. Scaling it, testing it or
// reading the incoming accumulator could distinguish the original states.
fn additive(p: &Program, known: &Recognised, id: FnId, fold: Fold) -> bool {
    let state = p.params(id).len() - 1;
    known.operations[fold.combine.index()] == Some(Operation::Add)
        && p.arms(fold.arms).iter().all(|arm| {
            let base = state + 3 + p.fields(arm.ctor).len();
            if walk::reads(p, walk::within(p, arm.body), state) != 0 {
                return false;
            }
            let child = p
                .bindings(arm.body.bindings)
                .iter()
                .find(|&&e| matches!(p.expr(e), Expr::Call(f,_) if f == fold.child));
            child.is_none_or(|e| roots(p, known, arm.body, base).get(e) == Some(&arm.body.tail))
        })
}

#[derive(Clone, Copy, Hash, Eq, PartialEq)]
pub(super) enum State {
    Separate,
    Carry,
    Join,
}

#[derive(Hash, Eq, PartialEq)]
pub(super) struct Input {
    pub read: Read,
    pub state: State,
    pub index: usize,
}

impl Input {
    pub(super) fn output(&self) -> Option<usize> {
        (self.state != State::Join).then_some(self.index)
    }
}

pub(super) fn inputs(
    p: &Program,
    known: &Recognised,
    folds: &[Option<Fold>],
    group: &[Use],
    sums: &HashMap<ExprId, ExprId>,
) -> Vec<Input> {
    let mut slots = HashMap::default();

    group
        .iter()
        .map(|u| {
            let read = u.read.clone();
            let fold = folds[read.id.index()].unwrap();
            let carry = additive(p, known, read.id, fold);
            let root = sums.get(&u.end).filter(|_| carry).copied().unwrap_or(u.end);
            let next = slots.len();
            let index = *slots.entry(root).or_insert(next);
            let state = if index != next {
                State::Join
            } else if carry {
                State::Carry
            } else {
                State::Separate
            };
            Input { read, state, index }
        })
        .collect()
}
