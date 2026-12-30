//! Find the values that a function only reads. While the record or list that
//! one comes from stays alive, nothing has to count a reference to it.

use crate::{
    share::owns as counts,
    ssa::{End, Host, Inst, Ssa, Val, wide},
};

/// Whether a routine takes this argument. It only reads the others.
pub(crate) const fn takes(op: Host, argument: usize) -> bool {
    match op {
        Host::SetWord => argument != 1,
        Host::Cons
        | Host::Swap
        | Host::Append
        | Host::Suffix
        | Host::Sublist
        | Host::Private
        | Host::Concat
        | Host::SystemRead => argument == 0,
        Host::Leave => argument == 1,
        _ => false,
    }
}

#[derive(Clone, Copy)]
struct Uses {
    /// The first place that takes the value, among those after the current one.
    taken: usize,
    /// The last place that reads it or something borrowed from it.
    last: usize,
    /// Whether something takes a field or an item of it.
    opened: bool,
}

/// The value that keeps a borrowed one alive, and the fields that it needs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Owner {
    pub(crate) value: Val,
    pub(crate) fields: u64,
}

const NOBODY: Owner = Owner {
    value: Val::NONE,
    fields: 0,
};

/// What the parameter of a block can borrow from, as far as the jumps to it say.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Join {
    Unseen,
    From(Owner),
    Mixed,
}

#[derive(Default)]
pub(crate) struct Loans {
    uses: Vec<Uses>,
    /// `NOBODY` for a value that has its own reference or needs none.
    owners: Vec<Owner>,
    joins: Vec<Join>,
    /// The block that defines each value.
    blocks: Vec<usize>,
    /// The closest block that every path to a block goes through.
    dominators: Vec<usize>,
    /// Where the function calls something, last one first.
    calls: Vec<usize>,
}

impl Loans {
    pub(crate) fn owner(&self, v: Val) -> Option<Owner> {
        let owner = self.owners.get(v.index()).copied()?;
        (owner != NOBODY).then_some(owner)
    }

    pub(crate) fn clear(&mut self) {
        self.owners.clear();
    }

    /// Mark the values that `ssa` can borrow. `borrows` says whether a call
    /// only reads an argument.
    pub(crate) fn find(&mut self, ssa: &mut Ssa, borrows: impl Fn(Inst, usize) -> bool) {
        self.owners.clear();
        let source = |&(v, inst): &(Val, Inst)| {
            matches!(inst, Inst::Read(..) | Inst::Field(..)) && counts(ssa, v)
        };
        if !ssa.code.iter().any(source) {
            return;
        }
        self.owners.resize(ssa.repr.len(), NOBODY);
        self.uses.clear();
        let unused = Uses {
            taken: usize::MAX,
            last: 0,
            opened: false,
        };
        self.uses.resize(ssa.repr.len(), unused);
        self.calls.clear();
        for i in (0..ssa.blocks.len()).rev() {
            self.uses(ssa, i, &borrows);
        }
        self.dominators(ssa);
        self.joins.clear();
        self.joins.resize(ssa.repr.len(), Join::Unseen);
        self.blocks.clear();
        self.blocks.resize(ssa.repr.len(), 0);
        for i in 0..ssa.blocks.len() {
            self.lend(ssa, i);
        }
    }

    fn read(&mut self, v: Val, at: usize) {
        let last = &mut self.uses[v.index()].last;
        *last = at.max(*last);
    }

    fn take(&mut self, v: Val, at: usize) {
        self.read(v, at);
        self.uses[v.index()].taken = at;
    }

    /// Go through a block backwards. Each instruction has an even place and the
    /// end of a block an odd one.
    fn uses(&mut self, ssa: &Ssa, i: usize, borrows: &impl Fn(Inst, usize) -> bool) {
        let block = &ssa.blocks[i];
        let end = 2 * wide(block.code.end) + 1;
        match block.end {
            End::Return(args) => ssa.args(args).iter().for_each(|&x| self.take(x, end)),
            End::Jump(to, args) => self.jump(ssa, i, to.index(), ssa.args(args), end),
            End::Branch(..) => {}
        }
        for j in block.range().rev() {
            let (v, inst) = ssa.code[j];
            let at = 2 * j + 2;
            match inst {
                Inst::Record(args) => ssa.args(args).iter().for_each(|&x| self.take(x, at)),
                Inst::Store(to, _, x, _) | Inst::Replace(to, _, x, _) => {
                    self.read(to, at);
                    self.take(x, at);
                }
                Inst::Call(_, args) | Inst::Host(_, args) => {
                    self.calls.push(at);
                    for (i, &x) in ssa.args(args).iter().enumerate() {
                        if borrows(inst, i) {
                            self.read(x, at);
                        } else {
                            self.take(x, at);
                        }
                    }
                }
                Inst::Read(base, ..) | Inst::Field(base, _) if counts(ssa, v) => {
                    self.projection(ssa, v, base, at, matches!(inst, Inst::Field(..)));
                }
                _ => inst.inputs(&ssa.operands, |x| self.read(x, at)),
            }
        }
    }

    /// A block parameter that can borrow reads the value that a jump gives it.
    fn jump(&mut self, ssa: &Ssa, from: usize, to: usize, args: &[Val], at: usize) {
        for (p, &x) in ssa.blocks[to].params().zip(args) {
            let uses = self.uses[p.index()];
            if to > from && uses.taken == usize::MAX {
                self.read(x, uses.last.max(at));
                self.uses[x.index()].opened |= uses.opened;
            } else {
                self.take(x, at);
                self.take(p, at);
            }
        }
    }

    /// Decide whether `v` can borrow from `base`, which it comes from.
    fn projection(&mut self, ssa: &Ssa, v: Val, base: Val, at: usize, field: bool) {
        let uses = self.uses[v.index()];
        let whole = self.uses[base.index()];
        // A later update can only change `base` in place if nothing else needs
        // it any more, and a call should not find it alive for `v` alone.
        let from = whole.last.max(at);
        let next = self.calls.partition_point(|&call| call > from);
        let waits = next != 0 && self.calls[next - 1] < uses.last;
        // If `base` can give `v` away, `v` can give its own parts away in turn.
        let gives = uses.opened && (field || whole.taken != usize::MAX);
        let free = whole.taken > uses.last && !waits && !gives;
        if uses.taken == usize::MAX && (free || !counts(ssa, base)) {
            self.read(base, uses.last);
        } else {
            self.uses[v.index()].taken = at;
            // A node of a tree has no storage that an update could reuse.
            let node = ssa.repr[v.index()].ty() == ssa.repr[base.index()].ty();
            self.uses[base.index()].opened |= !node || uses.opened;
        }
        self.read(base, at);
    }

    fn parameters(&mut self, ssa: &mut Ssa, i: usize) {
        for p in ssa.blocks[i].params() {
            self.blocks[p.index()] = i;
            if let Join::From(owner) = self.joins[p.index()]
                && counts(ssa, p)
                && self.uses[p.index()].taken == usize::MAX
                && (owner == NOBODY || self.dominates(self.blocks[owner.value.index()], i))
            {
                self.borrow(ssa, p, owner);
            }
        }
    }

    /// Go through a block forwards and find an owner for what can borrow.
    fn lend(&mut self, ssa: &mut Ssa, i: usize) {
        self.parameters(ssa, i);
        for j in ssa.blocks[i].range() {
            let (v, inst) = ssa.code[j];
            if v == Val::NONE {
                continue;
            }
            self.blocks[v.index()] = i;
            let (base, fields) = match inst {
                Inst::Read(base, ..) => (base, u64::MAX),
                Inst::Field(base, k) => (base, 1u64.checked_shl(k).unwrap_or(u64::MAX)),
                _ => continue,
            };
            if counts(ssa, v) && self.uses[v.index()].taken == usize::MAX {
                let own = Owner {
                    value: base,
                    fields,
                };
                let own = if counts(ssa, base) { own } else { NOBODY };
                self.borrow(ssa, v, self.owner(base).unwrap_or(own));
            }
        }
        if let End::Jump(to, args) = ssa.blocks[i].end
            && to.index() > i
        {
            for (p, &x) in ssa.blocks[to.index()].params().zip(ssa.args(args)) {
                self.join(ssa, p, x);
            }
        }
    }

    /// Note that a jump gives `x` to the block parameter `p`.
    fn join(&mut self, ssa: &Ssa, p: Val, x: Val) {
        let owner = self.owners[x.index()];
        let join = &mut self.joins[p.index()];
        *join = match *join {
            _ if counts(ssa, x) => Join::Mixed,
            Join::Unseen | Join::From(NOBODY) => Join::From(owner),
            Join::From(a) if owner == NOBODY || a.value == owner.value => Join::From(Owner {
                value: a.value,
                fields: a.fields | owner.fields,
            }),
            _ => Join::Mixed,
        };
    }

    fn borrow(&mut self, ssa: &mut Ssa, v: Val, from: Owner) {
        let repr = &mut ssa.repr[v.index()];
        *repr = repr.borrowed();
        self.owners[v.index()] = from;
    }

    fn dominates(&self, a: usize, mut b: usize) -> bool {
        while b > a {
            b = self.dominators[b];
        }
        a == b
    }

    fn dominators(&mut self, ssa: &Ssa) {
        self.dominators.clear();
        self.dominators.resize(ssa.blocks.len(), usize::MAX);
        self.dominators[0] = 0;
        for (i, block) in ssa.blocks.iter().enumerate() {
            match block.end {
                End::Jump(to, _) if to.index() > i => {
                    let (mut a, mut b) = (i, self.dominators[to.index()]);
                    if b == usize::MAX {
                        b = i;
                    }
                    while a != b {
                        if a > b {
                            a = self.dominators[a];
                        } else {
                            b = self.dominators[b];
                        }
                    }
                    self.dominators[to.index()] = a;
                }
                End::Branch(_, yes, no) => {
                    self.dominators[yes.index()] = i;
                    self.dominators[no.index()] = i;
                }
                _ => {}
            }
        }
    }
}
