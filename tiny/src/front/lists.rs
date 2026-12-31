//! What the current function knows about the lengths of its lists.
use super::{
    Front, Length,
    Length::{Exact, Local},
    Value,
};
use crate::{
    check::NAT,
    ssa::{Inst, Val},
};

impl Front<'_, '_> {
    fn length(&self, v: Val) -> Option<Length> {
        self.lists.get(&v)?.length
    }

    /// Whether a list whose items have no type yet can still have some, like the
    /// state of `fold([], …)`.
    pub(super) fn growing(&mut self, (v, t): Value) -> bool {
        self.types.empty(t) && self.length(v) != Some(Exact(0))
    }

    pub(super) fn set_length(&mut self, v: Val, n: Length) {
        self.lists.entry(v).or_default().length = Some(n);
    }

    pub(super) fn join_length(&mut self, v: Val, a: Val, b: Val) {
        let errors = |v| self.lists.get(&v)?.inner.get();
        self.set_inner(v, errors(a).zip(errors(b)).map(|(a, b)| a | b));
        if let Some(n) = self.length(a)
            && self.length(b) == Some(n)
        {
            self.set_length(v, n);
        }
    }

    pub(super) fn bound(&mut self, v: Val) -> Val {
        // Another use of the list itself would force a copy.
        if let Some((list, block, n)) = self.ssa.taken
            && (list, block) == (v, self.ssa.block())
        {
            return n;
        }
        match self.length(v) {
            Some(Local(n)) => n,
            Some(Exact(n)) => self.ssa.bind(Inst::Num(n.into()), NAT),
            _ => self.ssa.length(v),
        }
    }
}
