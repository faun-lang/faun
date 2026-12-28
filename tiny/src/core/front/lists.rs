//! A caller can reuse a constant length or substitute the corresponding argument.
use super::{
    Front, Length,
    Length::{Exact, Local, Parameter},
    Value,
};
use crate::{
    check::{EMPTY, END_LIST, INT, WORDS},
    ssa::{Inst, Val},
};

impl Front<'_, '_> {
    fn length(&self, v: Val) -> Option<Length> {
        if v.index() < self.frame.arity {
            Some(Parameter(v.index()))
        } else {
            self.bounds.get(&v).copied()
        }
    }

    pub(super) fn summarize_length(&mut self, id: usize, (v, t): Value) {
        if matches!(self.types.root(t), WORDS..=END_LIST | EMPTY)
            && let Some(n @ (Exact(_) | Parameter(_))) = self.length(v)
        {
            if id >= self.lengths.len() {
                self.lengths.resize(id + 1, None);
            }
            self.lengths[id] = Some(n);
        }
    }

    pub(super) fn call_length(&mut self, id: usize, v: Val) {
        let n = match self.lengths.get(id).copied().flatten() {
            Some(Parameter(i)) => self
                .ssa
                .call_args(v)
                .and_then(|(_, args)| self.length(args[i])),
            n => n,
        };
        if let Some(n) = n {
            self.bounds.insert(v, n);
        }
    }

    pub(super) fn join_length(&mut self, v: Val, a: Val, b: Val) {
        if let Some(n) = self.length(a)
            && self.length(b) == Some(n)
        {
            self.bounds.insert(v, n);
        }
    }

    pub(super) fn bound(&mut self, v: Val) -> Val {
        match self.length(v) {
            Some(Local(n)) => n,
            Some(Exact(n)) => self.ssa.int(n.try_into().unwrap()),
            _ => self.ssa.bind(Inst::Length(v), INT),
        }
    }
}
