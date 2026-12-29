//! A caller can reuse a constant length or substitute the corresponding argument.
use super::{
    Front, Length,
    Length::{Exact, Local, Parameter},
    Output, Value,
};
use crate::{
    check::{EMPTY, END_LIST, INTS, NAT, U64},
    ssa::{Inst, Val},
};

impl Front<'_, '_> {
    fn length(&self, v: Val) -> Option<Length> {
        if v.index() < self.frame.arity {
            Some(Parameter(v))
        } else {
            self.lists.get(&v)?.length
        }
    }

    /// Whether a list whose items have no type yet can still have some, like the
    /// state of `fold([], …)`.
    pub(super) fn growing(&self, (v, t): Value) -> bool {
        t == EMPTY && self.length(v) != Some(Exact(0))
    }

    pub(super) fn set_length(&mut self, v: Val, n: Length) {
        self.lists.entry(v).or_default().length = Some(n);
    }

    pub(super) fn summarize_length(&mut self, id: usize, (v, t): Value) {
        if matches!(self.types.root(t), INTS..=END_LIST | EMPTY)
            && let Some(n @ (Exact(_) | Parameter(_))) = self.length(v)
        {
            self.aggregates.entry(id).or_default().output = Some(Output::List(n));
        }
    }

    pub(super) fn call_length(&mut self, length: Length, v: Val) {
        let n = match length {
            Parameter(i) => self
                .ssa
                .call_args(v)
                .and_then(|(_, args)| self.length(args[i.index()])),
            n => Some(n),
        };
        if let Some(n) = n {
            self.set_length(v, n);
        }
    }

    pub(super) fn join_length(&mut self, v: Val, a: Val, b: Val) {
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
            _ => self.ssa.bind(Inst::Length(v), U64),
        }
    }
}
