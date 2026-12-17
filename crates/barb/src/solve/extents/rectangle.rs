//! A counted outer loop adding a fixed number of elements per step.
//! Check the returned accumulator, the actual decrement and the unchanged
//! inner count. An inner loop with a filter has no exact additive summary.

use super::{Block, Call, Evaluation, Field, Kind, Length, Numeric, Test, Var};

#[derive(Clone, Copy)]
pub(super) struct Rectangle {
    outer: Var,
    inner: Var,
    seed: Var,
}

impl Rectangle {
    pub(super) fn infer(numeric: &Numeric, lengths: &[Option<Length>]) -> Vec<Option<Self>> {
        numeric
            .functions
            .iter()
            .enumerate()
            .map(|(id, f)| {
                let Evaluation::Body(body) = &f.evaluation else {
                    return None;
                };
                Self::of(id, body, f.counts.len(), lengths)
            })
            .collect()
    }

    fn of(id: usize, body: &Block, arity: usize, lengths: &[Option<Length>]) -> Option<Self> {
        let Kind::Match { on, arms, .. } = &body.tail.kind else {
            return None;
        };
        if *on >= arity || arms.len() != 2 {
            return None;
        }
        let done = arms.iter().find(|arm| matches!(arm.test, Test::Empty))?;
        let Kind::Copy(seed) = done.body.tail.kind else {
            return None;
        };
        let step = arms.iter().find(|arm| matches!(arm.test, Test::Step(_)))?;
        let base = arity + body.statements.len();
        let rest = base
            + step
                .fields
                .iter()
                .position(|field| matches!(field.field, Field::Rest))?;
        let Kind::Call(next) = &step.body.tail.kind else {
            return None;
        };
        if seed >= arity || next.callee != id || next.args[*on] != rest {
            return None;
        }
        let index = next.args[seed].checked_sub(base + step.fields.len())?;
        let Kind::Call(row) = &step.body.statements.get(index)?.term.kind else {
            return None;
        };
        if row.callee == id {
            return None;
        }
        let [a, b] = lengths[row.callee].as_ref()?.sum_arguments()?;
        let inner = [(a, b), (b, a)]
            .into_iter()
            .find_map(|(from, to)| (row.args[from] == seed).then_some(row.args[to]))?;
        (inner < arity && next.args[inner] == inner).then_some(Self {
            outer: *on,
            inner,
            seed,
        })
    }

    pub(super) fn inputs(self, call: &Call) -> [Var; 3] {
        [self.outer, self.inner, self.seed].map(|i| call.args[i])
    }
}
