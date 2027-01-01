//! Fill an old list instead of a new one.
//!
//! In `to.map2(from, |old, x| old + x)`, a loop fills a new list and reads `to` only at
//! the index it fills next. If that was the last use of `to`, the loop can write over it.
//! The program checks that nothing else refers to `to` and that it has the right length.
use crate::{
    loans::Loans,
    share::{mode, owns},
    ssa::{Block, End, Host, Inst, Ssa, Val, wide},
};

/// How many blocks after a new list to look at for an old one.
const NEAR: usize = 64;

/// A block and an instruction.
type Place = (usize, usize);

#[derive(Default)]
pub(crate) struct Overwrites {
    /// The last block that uses each value.
    last: Vec<usize>,
    /// The lists that the code after the new one reads, and the index of each read.
    reads: Vec<(Val, Val)>,
    /// The index and the place of each read of the old list and each write to the new one.
    places: Vec<(Val, Place)>,
    writes: Vec<(Val, Place)>,
}

impl Overwrites {
    /// Give each new list an old one to write over, if there is one. Return whether any is.
    pub(crate) fn find(&mut self, ssa: &mut Ssa) -> bool {
        self.last.clear();
        let mut found = false;
        for b in 0..ssa.blocks.len() {
            for at in ssa.blocks[b].range() {
                if let (new, Inst::Host(Host::Array, args)) = ssa.code[at]
                    && let Some(size) = plain(ssa, new)
                    && let Some(old) = self.old(ssa, (b, at), new, size)
                {
                    let n = ssa.args(args)[0];
                    ssa.code[at].1 = Inst::Host(Host::ArrayOver, ssa.arguments([n, old]));
                    found = true;
                }
            }
        }
        found
    }

    /// Go back to a new list if this function only borrows the old one, or if another
    /// name for the old one could read it at any index.
    pub(crate) fn check(ssa: &mut Ssa, loans: &Loans) {
        for at in 0..ssa.code.len() {
            let Inst::Host(Host::ArrayOver, args) = ssa.code[at].1 else {
                continue;
            };
            let &[n, old] = ssa.args(args) else {
                unreachable!()
            };
            let borrows = |v: Val| loans.owner(v).is_some_and(|owner| owner.value == old);
            if !owns(ssa, old) || ssa.blocks.iter().flat_map(Block::params).any(borrows) {
                ssa.code[at].1 = Inst::Host(Host::Array, ssa.arguments([n]));
            }
        }
    }

    /// The first list that the loop after `from` can write over.
    fn old(&mut self, ssa: &Ssa, from: Place, new: Val, size: u8) -> Option<Val> {
        self.reads.clear();
        self.writes.clear();
        for (b, block) in ssa.blocks.iter().enumerate().skip(from.0 + 1).take(NEAR) {
            for at in block.range() {
                match ssa.code[at].1 {
                    Inst::Read(old, i, _) if old < new => self.reads.push((old, i)),
                    Inst::Store(list, i, ..) if list == new => self.writes.push((i, (b, at))),
                    _ => {}
                }
            }
        }
        // Most lists fail this.
        let written = |i: Val| self.writes.iter().any(|w| w.0 == i);
        let mut reads = std::mem::take(&mut self.reads);
        reads.retain(|r| written(r.1) && plain(ssa, r.0) == Some(size));
        reads.dedup_by_key(|r| r.0);
        let found = reads.iter().find(|r| self.fits(ssa, from, new, r.0));
        let found = found.map(|r| r.0);
        self.reads = reads;
        found
    }

    /// Whether only the loop after `from` still needs `old`, and reads it only at the index
    /// where it writes to `new` next. No loop writes to an index twice.
    fn fits(&mut self, ssa: &Ssa, from: Place, new: Val, old: Val) -> bool {
        let Some(last) = self.end(ssa, from.0, old) else {
            return false;
        };
        self.places.clear();
        self.writes.clear();
        for b in from.0..=last {
            let block = &ssa.blocks[b];
            let mut used = false;
            let mut other = |x: Val| used |= x == old || x == new;
            for at in block.range() {
                let inst = ssa.code[at].1;
                match inst {
                    _ if (b, at) <= from => {}
                    Inst::Length(x) if x == old => {}
                    Inst::Read(x, i, _) if x == old => self.places.push((i, (b, at))),
                    Inst::Store(x, i, ..) if x == new => self.writes.push((i, (b, at))),
                    _ => inst.inputs(&ssa.operands, &mut other),
                }
            }
            if let End::Jump(_, args) | End::Return(args) = block.end {
                ssa.args(args).iter().copied().for_each(other);
            }
            if used {
                return false;
            }
        }
        // A write at index -1 would change the length of the old list too.
        let item = |w: &(Val, Place)| !matches!(ssa.earlier(w.0), Some(Inst::Num(-1)));
        self.writes.iter().all(item)
            && self.places.iter().all(|&(i, place)| {
                let mut writes = self.writes.iter().filter(|w| w.0 == i).peekable();
                writes.peek().is_some() && writes.all(|w| place < w.1)
            })
    }

    /// The last block that can run before `old` dies, if the list in block `from` can take
    /// its place.
    fn end(&mut self, ssa: &Ssa, from: usize, old: Val) -> Option<usize> {
        if self.last.is_empty() {
            self.uses(ssa);
        }
        let mut last = self.last[old.index()];
        for (b, block) in ssa.blocks.iter().enumerate().skip(from) {
            if let End::Jump(to, _) = block.end
                && to.index() <= b
            {
                // The next round of a loop around the new list needs the old one again.
                if to.index() <= from && old.index() < wide(ssa.blocks[to.index()].params.start) {
                    return None;
                }
                if (from + 1..=last).contains(&to.index()) {
                    last = last.max(b);
                }
            }
        }
        Some(last)
    }

    /// Find the last block that uses each value.
    fn uses(&mut self, ssa: &Ssa) {
        self.last.resize(ssa.repr.len(), 0);
        for (b, block) in ssa.blocks.iter().enumerate() {
            let mut mark = |x: Val| self.last[x.index()] = b;
            for (_, inst) in &ssa.code[block.range()] {
                inst.inputs(&ssa.operands, &mut mark);
            }
            if let End::Jump(_, args) | End::Return(args) = block.end {
                ssa.args(args).iter().copied().for_each(mark);
            }
        }
    }
}

/// The size of the items of a list, if they are numbers that need no counts.
fn plain(ssa: &Ssa, v: Val) -> Option<u8> {
    let repr = ssa.repr[v.index()];
    let plain = repr.pointer()
        && !repr.can_fail()
        && !repr.is_record()
        && !repr.has_records()
        && mode(ssa, v) == 0;
    plain.then(|| repr.stride())
}
