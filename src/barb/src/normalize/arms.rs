//! Move the end of a loop's body into the arms of a match that chooses its next
//! list.
//!
//! ```text
//! next = match x                      match x
//!   A(y) -> append(built, y)            A(y) -> next = append(built, y)
//!   B -> built                   =>             walk(rest, next)
//! walk(rest, next)                      B -> walk(rest, built)
//! ```
//!
//! Fusion follows a loop's list along each path to the next call. After this
//! rewrite, a path that adds nothing has no join at all, and a path that adds
//! one element has a plain append. The same works for
//! `next = join(built, match x ..)`, which is how `flat_map` keeps only some
//! elements.

use crate::sequence::sequence;
use crate::walk;
use crate::{Body, Expr, ExprId, FnId, Local, Program, Range, SequenceOperation};

use super::{Recognised, Rewrite};

/// The maximum number of bindings after the match that are copied into each
/// arm.
const MOST_REPEATED: usize = 4;

/// The maximum number of paths through the match.
const MOST_WAYS: usize = 4;

/// Returns the definitions that have a match to rewrite.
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

/// A search for matches that choose the next list of the loop `walk`.
struct Chosen<'p> {
    program: &'p Program,
    recognised: &'p Recognised,
    walk: FnId,
}

impl Chosen<'_> {
    /// Returns whether `body`, or an arm in it, has a match to rewrite. The
    /// first binding of `body` has level `level`.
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

    /// Returns whether the binding at `at` is a match with a single arm that
    /// ends by calling a function that returns a list. The expressions that
    /// follow can move into that arm.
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

    /// Returns the arms of the binding at `at`, which has level `level`, if the
    /// rest of `body` can be copied into each of them.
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

    /// Returns whether `id` joins the list `last` to the end of another list.
    fn joins(&self, id: ExprId, last: Local) -> bool {
        let Expr::Call(callee, args) = self.program.expr(id) else {
            return false;
        };
        self.recognised.sequences[callee.index()] == Some(SequenceOperation::Prepend)
            && self.program.atoms(args)[1].0 == last
    }

    /// Returns whether each path through `choice` appends to a list or returns
    /// a parameter of the loop unchanged. At least one path must append.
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

    /// Returns whether each path through `choice` ends in a construction or a
    /// constant.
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
    /// Returns the arms of the binding at `at` if the rest of `body` moves into
    /// them. `body` must come from the original definition, where a local's
    /// level is the number of locals in scope.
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
