//! Numbers the values of interest in each function from zero.

use barb::index::{BitSet, Id};

use super::VReg;
use crate::FunctionId;

/// Numbers for some of the values of each function. A [`BitSet`] of these
/// numbers has one bit for each chosen value, which is much smaller than one
/// bit for each value of the program.
pub(super) struct Numbers<I> {
    of: Vec<Option<I>>,
    /// The number of values that are numbered in each function.
    counts: Vec<usize>,
}

impl<I: Id> Numbers<I> {
    /// Numbers the values that `kept` accepts. `functions` lists the values
    /// of each function, and `values` is the number of values in the program.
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
