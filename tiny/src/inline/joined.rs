//! Write a new list straight into the list that it's added to.
//!
//! `built.concat(xs.map(f))` first makes room for the new items at the end of `built`.
//! Then the loop of the `map` stores them there. A loop that only adds to an empty list
//! can start with `built` instead.
use super::{
    Body,
    flat::{block, defined, empty, insert, number},
};
use crate::ssa::{Bin, BlockId, End, Host, Inst, Repr, Ssa, Val, narrow};

/// A list, the new one that the code adds to it, and the result.
struct Join {
    list: Val,
    row: Val,
    joined: Val,
    at: usize,
}

pub(super) fn join(ssa: &mut Ssa) {
    let mut end = ssa.code.len();
    let joins = |c: &(Val, Inst)| matches!(c.1, Inst::Host(Host::Concat, _));
    while let Some(at) = ssa.code[..end].iter().rposition(joins) {
        let before = ssa.code.len();
        if let (joined, Inst::Host(_, args)) = ssa.code[at]
            && let &[list, row] = ssa.args(args)
        {
            let join = Join {
                list,
                row,
                joined,
                at,
            };
            // The code often makes a row just before it's added.
            let _ = match ssa.code[..at].iter().rposition(|c| c.0 == row) {
                Some(made) => join.fill(ssa, made),
                None => join.go_on(ssa),
            };
        }
        end = at + ssa.code.len() - before;
    }
}

impl Join {
    /// Make room in the list where the code makes the row, and store the items there.
    fn fill(self, ssa: &mut Ssa, made: usize) -> Option<()> {
        let Inst::Host(Host::Array, size) = ssa.code[made].1 else {
            return None;
        };
        let size = ssa.args(size)[0];
        let stores = |c: &&(Val, Inst)| matches!(c.1, Inst::Store(to, ..) if to == self.row);
        let count = narrow(ssa.code[made..self.at].iter().filter(stores).count());
        if Body::of(ssa).read_counts()[self.row.index()] != count + 1 {
            return None;
        }
        self.reaches(ssa, block(ssa, made)?, made)?;
        self.finish(ssa);
        let repr = ssa.repr[self.row.index()];
        let mut at = made;
        // New instructions change the numbers of the row and of later values.
        let items = insert(ssa, at, Inst::Length(self.list));
        let mut start = items;
        if repr.packed() {
            let words = number(ssa, at + 1, i64::from(repr.stride() / repr.unit()));
            start = insert(ssa, at + 2, Inst::Binary(Bin::Mul, items, words));
            at += 2;
        }
        let args = ssa.arguments([self.list, size]);
        ssa.code[at + 1].1 = Inst::Host(Host::Grow, args);
        move_stores(ssa, at + 1, count, [items, start]);
        Some(())
    }

    /// Start a loop that only adds to an empty list with this list instead.
    fn go_on(self, ssa: &mut Ssa) -> Option<()> {
        let (header, place) = ssa.parameter(self.row)?;
        let uses = Body::of(ssa).read_counts();
        if uses[self.row.index()] != 2 {
            return None;
        }
        let mut start = None;
        for (i, block) in ssa.blocks.iter().enumerate() {
            let End::Jump(to, args) = block.end else {
                continue;
            };
            if to.index() != header {
                continue;
            }
            let x = ssa.args(args)[place];
            if i < header {
                (empty(ssa, x) && start.is_none()).then_some(())?;
                start = Some((i, args.range().start + place));
            } else if let Inst::Host(Host::Concat, args) = ssa.code[defined(ssa, x)?].1 {
                (ssa.args(args)[0] == self.row && uses[x.index()] == 1).then_some(())?;
            } else {
                return None;
            }
        }
        let (first, operand) = start?;
        self.reaches(ssa, first, ssa.blocks[first].range().end)?;
        ssa.operands[operand] = self.list;
        self.finish(ssa);
        Some(())
    }

    /// The row becomes the result.
    fn finish(&self, ssa: &mut Ssa) {
        // The ranges are those of the last function.
        ssa.ranges.clear();
        ssa.repr[self.row.index()] = ssa.repr[self.joined.index()];
        ssa.rename(|v| if v == self.joined { self.row } else { v });
        ssa.forget(self.at);
    }

    /// Whether the code at `from` in block `first` has the list, always gets to where the
    /// lists are joined, and doesn't read the list on the way. Nothing else gets there.
    fn reaches(&self, ssa: &Ssa, first: usize, from: usize) -> Option<()> {
        let has = match defined(ssa, self.list) {
            Some(at) => at < from,
            None => ssa.parameter(self.list)?.0 <= first,
        };
        let last = block(ssa, self.at)?;
        let inside = |to: BlockId| first < to.index() && to.index() <= last;
        let mut fits = has;
        for (i, block) in ssa.blocks.iter().enumerate() {
            let before = (first..last).contains(&i);
            fits &= !(before && matches!(block.end, End::Return(_)));
            let mut end = block.end;
            end.each_target(|to| fits &= inside(*to) == before);
            if let End::Jump(_, args) = end {
                fits &= !before || !ssa.args(args).contains(&self.list);
            }
        }
        for (_, inst) in &ssa.code[from..self.at] {
            inst.inputs(&ssa.operands, |x| fits &= x != self.list);
        }
        fits.then_some(())
    }
}

/// Move `count` stores to the list that the code makes at `at` past its old items, which
/// start at `start` and are as many as `items`.
fn move_stores(ssa: &mut Ssa, mut at: usize, mut count: u32, [items, start]: [Val; 2]) {
    let list = ssa.code[at].0;
    while count != 0 {
        at += 1;
        let Inst::Store(to, index, x, field) = ssa.code[at].1 else {
            continue;
        };
        if to != list {
            continue;
        }
        count -= 1;
        // The store only reads values before it, and their numbers stay the same.
        ssa.code[at + 1].1 = if ssa.is_length(index) {
            let length = insert(ssa, at, Inst::Binary(Bin::Add, items, x));
            Inst::Store(to, index, length, field)
        } else {
            let place = insert(ssa, at, Inst::Binary(Bin::Add, start, index));
            Inst::Store(to, place, x, field)
        };
        at += 1;
    }
}

impl Ssa {
    /// Whether a store at this index writes the length of the list.
    fn is_length(&self, index: Val) -> bool {
        defined(self, index).is_some_and(|i| matches!(self.code[i].1, Inst::Num(-1)))
    }

    /// The block that has this parameter, and its place there.
    pub(super) fn parameter(&self, v: Val) -> Option<(usize, usize)> {
        let mut blocks = self.blocks.iter().enumerate();
        blocks.find_map(|(i, b)| Some((i, b.params().position(|p| p == v)?)))
    }

    /// Leave out an instruction that nothing reads any more.
    pub(super) fn forget(&mut self, at: usize) {
        let v = self.code[at].0;
        self.code[at].1 = Inst::Num(0);
        self.repr[v.index()] = Repr::NUMERAL;
    }
}
