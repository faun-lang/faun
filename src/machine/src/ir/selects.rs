//! A choice of two values written as a branch, for a target with no
//! instruction that chooses: an if whose arms yield the two values.

use super::rewrite::{self, Pass, Rebuild};
use super::{Builder, Op, Program, ValueId};

/// `program` with each [`Op::Select`] an if.
#[must_use]
pub fn expand_selects(program: &Program) -> Program {
    if !program.ops.iter().any(|op| matches!(op, Op::Select { .. })) {
        return program.clone();
    }
    rewrite::rebuild(program, &mut Branches)
}

struct Branches;

impl Pass for Branches {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Select {
            condition,
            then,
            otherwise,
        } = op
        else {
            return false;
        };
        let class = rebuild.source().class(results[0]);
        let (then, otherwise) = (rebuild.value(then), rebuild.value(otherwise));
        let chosen = b.if_(
            rebuild.value(condition),
            &[class],
            |b| b.yield_(&[then]),
            |b| b.yield_(&[otherwise]),
        );
        rebuild.stands_for(results[0], chosen[0]);
        true
    }
}
