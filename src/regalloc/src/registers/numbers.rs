//! Numbers for some of the values of each function.

use barb::index::{BitSet, Id};

use super::VReg;
use crate::FunctionId;

/// Each value's number among those chosen in its function, so that a set of
/// them is only as wide as the function needs.
pub(super) struct Numbers<I> {
    of: Vec<Option<I>>,
    /// How many each function has.
    counts: Vec<usize>,
}

impl<I: Id> Numbers<I> {
    /// Numbers those of `functions` that are to be `kept`, in order.
    /// `values` is how many values there are.
    pub(super) fn new(values: usize, functions: &[Vec<VReg>], kept: impl Fn(VReg) -> bool) -> Self {
        let mut of = vec![None; values];
        let mut counts = Vec::with_capacity(functions.len());
        for chosen in functions {
            let mut count = 0;
            for &value in chosen.iter().filter(|&&value| kept(value)) {
                of[value.index()] = Some(I::at(count));
                count += 1;
            }
            counts.push(count);
        }
        Self { of, counts }
    }

    pub(super) fn of(&self, value: VReg) -> Option<I> {
        self.of[value.index()]
    }

    pub(super) fn count(&self, function: FunctionId) -> usize {
        self.counts[function.index()]
    }

    pub(super) fn empty_set(&self, function: FunctionId) -> BitSet<I> {
        BitSet::new(self.count(function))
    }
}
