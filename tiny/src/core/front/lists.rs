//! A caller can reuse a constant length or substitute the corresponding argument.
use super::{
    Front, Length,
    Length::{Exact, Local, Parameter},
    Value,
};
use crate::{
    check::{EMPTY, END_LIST, INTS, U64},
    ssa::{Inst, Val},
};

impl Front<'_, '_> {
    // Follow a returned parameter back through the calls that supplied it.
    fn length(&self, mut v: Val) -> Option<Length> {
        while v.index() >= self.frame.arity {
            if let Some(n) = self.lists.get(&v).and_then(|f| f.length) {
                return Some(n);
            }
            let (id, args) = self.ssa.call_args(v)?;
            match *self.lengths.get(&id)? {
                Parameter(i) => v = args[i.index()],
                n => return Some(n),
            }
        }
        Some(Parameter(v))
    }

    pub(super) fn set_length(&mut self, v: Val, n: Length) {
        self.lists.entry(v).or_default().length = Some(n);
    }

    pub(super) fn summarize_length(&mut self, id: usize, (v, t): Value) {
        if matches!(self.types.root(t), INTS..=END_LIST | EMPTY)
            && let Some(n @ (Exact(_) | Parameter(_))) = self.length(v)
        {
            self.lengths.insert(id, n);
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
        match self.length(v) {
            Some(Local(n)) => n,
            Some(Exact(n)) => self.ssa.int(n.into()),
            _ => self.ssa.bind(Inst::Length(v), U64),
        }
    }
}
