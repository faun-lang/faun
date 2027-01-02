//! Uses of a part of a list that can copy it, so that most runs make no copy. An error
//! that keeps a word of the input is one.
use super::super::{Bodies, Body};
use crate::check::FAILED;
use crate::ssa::{End, Val, narrow, wide};

/// The place of the end of a block. Instructions come before all of them.
pub(super) const END: u32 = 1 << 31;
/// Something needs a list, and not because of another value.
pub(super) const LIST: u32 = u32::MAX;

/// Where a list takes the place of another value, or something needs it.
#[derive(Clone, Copy, Default)]
pub(super) struct Use {
    pub from: u32,
    pub to: u32,
    pub site: Site,
}

#[derive(Clone, Copy, Default)]
pub(super) struct Site {
    /// The place of the instruction, in the order of `Bodies`.
    pub at: u32,
    pub block: u32,
    /// Whether the block ends with an error.
    pub fails: bool,
    /// Whether this starts the next step of a loop or a recursive function.
    pub again: bool,
}

impl Bodies {
    /// Whether this can happen more than once after the value is made.
    pub(super) fn repeats(&self, u: &Use) -> bool {
        let n = self.ends.partition_point(|end| end[0] <= wide(u.from));
        if u.site.again || n == self.ends.len() {
            return true;
        }
        let (f, [value, first, ..]) = (self.get(n), self.start(n));
        let v = u.from - narrow(value);
        let block = wide(u.site.block) - first;
        let makes = |b: &crate::ssa::Block| {
            b.params.contains(&v) || f.code[b.range()].iter().any(|c| c.0.index() == wide(v))
        };
        let made = f.blocks.iter().position(makes).unwrap_or(0);
        f.blocks[block..].iter().any(|b| {
            let (mut back, mut end) = (false, b.end);
            end.each_target(|to| back |= (made + 1..=block).contains(&to.index()));
            back
        })
    }
}

impl Body<'_> {
    /// Find the blocks that go on to make a result of their error. Two values can stand
    /// for a result, and then the first is missing.
    pub(super) fn fails(self, fails: &mut Vec<bool>) {
        fails.clear();
        fails.resize(self.blocks.len(), false);
        let missing = |x: &Val| self.repr[x.index()].ty() == FAILED;
        for (i, b) in self.blocks.iter().enumerate().rev() {
            let (End::Jump(_, args) | End::Return(args)) = b.end else {
                continue;
            };
            let mut pairs = self.args(args).array_windows();
            fails[i] = match (pairs.find(|[a, b]| missing(a) != missing(b)), b.end) {
                (Some([a, _]), _) => missing(a),
                // A loop goes back to a block that isn't known yet.
                (_, End::Jump(to, _)) => fails[to.index()],
                _ => false,
            };
        }
    }
}
