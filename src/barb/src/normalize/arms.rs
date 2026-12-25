//! What a loop does with a list one match chose, done in the match's arms.
//!
//! ```text
//! next = match x                      match x
//!   A(y) -> append(built, y)            A(y) -> next = append(built, y)
//!   B -> built                   =>             walk(rest, next)
//! walk(rest, next)                      B -> walk(rest, built)
//! ```
//!
//! Fusion follows a loop's list along each path to the next call, and a join
//! with nothing, or with one element, is then neither. The same holds of
//! `next = join(built, match x ..)`, which is `flat_map` keeping some.

use crate::sequence::sequence;
use crate::walk;
use crate::{Body, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation};

use super::{Recognised, Rewrite};

/// The most expressions following the match that each arm repeats.
const MOST_REPEATED: usize = 4;

/// The most ways through the match.
const MOST_WAYS: usize = 4;

/// Each definition with a match [`Chosen::arms`] finds.
pub(super) fn choosing(program: &mut Program) -> Vec<FnId> {
    let recognised = program.recognised().clone();
    program
        .function_ids()
        .filter(|&id| !recognised.is_recognised(id))
        .filter(|&id| {
            let chosen = Chosen {
                program,
                recognised: &recognised,
                walk: id,
            };
            let level = program.params(id).len();
            (program.function(id).body()).is_some_and(|body| chosen.within(body, level))
        })
        .collect()
}

/// What one match chooses for the next step of `walk`.
struct Chosen<'p> {
    program: &'p Program,
    recognised: &'p Recognised,
    walk: FnId,
}

impl Chosen<'_> {
    /// Whether `body`, whose first binding is local `level`, or an arm in it
    /// has such a match.
    fn within(&self, body: Body, level: usize) -> bool {
        let bindings = body.bindings.range();
        let tail = level + bindings.len();
        bindings.zip(level..).any(|(at, level)| {
            self.opens(at)
                || self.arms(body, at, level).is_some()
                || self.within_arms(self.program.terms.binding(at), level)
        }) || self.within_arms(body.tail, tail)
    }

    fn within_arms(&self, id: ExprId, level: usize) -> bool {
        let Expr::Match(_, arms) = self.program.expr(id) else {
            return false;
        };
        self.program.arms(arms).iter().any(|arm| {
            let fields = self.program.fields(arm.ctor).len();
            self.within(arm.body, level + fields)
        })
    }

    /// Whether the binding at `at` takes a value apart to walk a list in it,
    /// so what reads the walk's own list goes in the arm beside it.
    fn opens(&self, at: usize) -> bool {
        let Expr::Match(_, arms) = self.program.expr(self.program.terms.binding(at)) else {
            return false;
        };
        let &[arm] = self.program.arms(arms) else {
            return false;
        };
        let Expr::Call(callee, _) = self.program.expr(arm.body.tail) else {
            return false;
        };
        sequence(self.program, self.program.function(callee).result).is_some()
    }

    /// The arms of the binding at `at`, which binds local `level`, where the
    /// rest of `body` can be repeated in each.
    fn arms(&self, body: Body, at: usize, level: usize) -> Option<Range> {
        let Expr::Call(next, passed) = self.program.expr(body.tail) else {
            return None;
        };
        let Expr::Match(_, arms) = self.program.expr(self.program.terms.binding(at)) else {
            return None;
        };
        let after = at + 1..body.bindings.range().end;
        if next != self.walk || after.len() > MOST_REPEATED {
            return None;
        }
        let after: Vec<_> = after.map(|at| self.program.terms.binding(at)).collect();
        let following = after.iter().copied().chain([body.tail]);
        if walk::reads(self.program, walk::nested(self.program, following), level) != 1
            || (after.iter()).any(|&id| matches!(self.program.expr(id), Expr::Match(..)))
        {
            return None;
        }
        let chosen = Local::at(level);
        let choice = self.program.terms.binding(at);
        let suits = if (self.program.atoms(passed).iter()).any(|atom| atom.0 == chosen) {
            self.appends_or_keeps(choice)
        } else {
            after.iter().any(|&id| self.joins(id, chosen)) && self.short(choice)
        };
        suits.then_some(arms)
    }

    /// Whether `id` puts the list `last` after another.
    fn joins(&self, id: ExprId, last: Local) -> bool {
        let Expr::Call(callee, args) = self.program.expr(id) else {
            return false;
        };
        self.recognised.sequences[callee.index()] == Some(SequenceOperation::Prepend)
            && self.program.atoms(args)[1].0 == last
    }

    /// Whether each way through `choice` appends to a list of the walk's or
    /// leaves it as it was, and one of them appends.
    fn appends_or_keeps(&self, choice: ExprId) -> bool {
        let params = self.program.params(self.walk).len();
        let mut appends = false;
        self.each_way(choice, |expr| match expr {
            Expr::Call(callee, _) => {
                appends = true;
                self.recognised.sequences[callee.index()] == Some(SequenceOperation::Append)
            }
            Expr::Atom(kept) => kept.0.index() < params,
            _ => false,
        }) && appends
    }

    /// Whether each way through `choice` ends in a list written there.
    fn short(&self, choice: ExprId) -> bool {
        self.each_way(choice, |expr| {
            matches!(expr, Expr::Con(..) | Expr::Static(_))
        })
    }

    fn each_way(&self, choice: ExprId, mut suits: impl FnMut(Expr) -> bool) -> bool {
        let mut ways = 0;
        walk::tails(self.program, choice, &mut |tail| {
            ways += 1;
            ways <= MOST_WAYS && suits(self.program.expr(tail))
        })
    }
}

impl Rewrite<'_> {
    /// The arms of the binding at `at` where what follows it goes into them.
    /// The bodies read here are the definition's own, so a local's level in
    /// `body` is how many are in reach.
    pub(super) fn repeats_in_arms(&self, body: Body, at: usize, level: usize) -> Option<Range> {
        let walk = self.arms_of?;
        let chosen = Chosen {
            program: self.program,
            recognised: &self.recognised,
            walk,
        };
        chosen.arms(body, at, level)
    }
}
