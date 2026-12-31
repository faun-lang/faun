//! Find the values that a function only reads. While the record or list that
//! one comes from stays alive, nothing has to count a reference to it.

use crate::{
    share::{counts, owns},
    ssa::{End, Host, Inst, Ssa, Val, narrow, wide},
};

/// The arguments a routine takes. It only reads the others.
pub(crate) const fn takes(op: Host) -> u64 {
    match op {
        Host::SetWord => 0b101,
        Host::Cons
        | Host::Reverse
        | Host::Rotate
        | Host::Swap
        | Host::Append
        | Host::Prefix
        | Host::Suffix
        | Host::Sublist
        | Host::Private
        | Host::Concat
        | Host::SystemRead => 1,
        Host::Leave => 0b10,
        _ => 0,
    }
}

#[derive(Clone, Copy)]
struct Uses {
    /// The first place that takes the value, among those after the current one.
    taken: usize,
    /// The last place that reads it or something borrowed from it.
    last: usize,
    /// The block that defines the value.
    block: u32,
    /// Whether something takes a field or an item of it.
    opened: bool,
    loan: Loan,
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

/// Jumps agree on an owner in the parameter's own slot. When we
/// reach its block, only a loan that survives the dominance check stays.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Loan {
    Unseen,
    From(Owner),
    Mixed,
}

#[derive(Default)]
pub(crate) struct Loans {
    uses: Vec<Uses>,
    /// The first block that leads to each block after the first.
    sources: Vec<usize>,
}

impl Loans {
    pub(crate) fn owner(&self, v: Val) -> Option<Owner> {
        match self.uses.get(v.index())?.loan {
            Loan::From(owner) if owner != NOBODY => Some(owner),
            _ => None,
        }
    }

    pub(crate) fn clear(&mut self) {
        self.uses.clear();
    }

    /// Resolve loans and choose which arguments the caller can keep.
    pub(crate) fn find(
        &mut self,
        id: usize,
        ssa: &mut Ssa,
        borrowed: &[Option<u64>],
    ) -> (bool, u64) {
        self.prepare(ssa, borrowed);
        let mut reads = Reads {
            reader: true,
            mask: u64::MAX,
            late: Some(u64::MAX),
        };
        for i in 0..ssa.blocks.len() {
            if !self.uses.is_empty() {
                self.parameters(ssa, i);
            }
            let end = ssa.blocks[i].end;
            for j in ssa.blocks[i].range() {
                let (v, inst) = ssa.code[j];
                match inst {
                    // A literal lives forever. Joining it with a borrowed
                    // item needn't give the block parameter its own reference.
                    Inst::Literal(..)
                        if owns(ssa, v)
                            && self
                                .uses
                                .get(v.index())
                                .is_some_and(|u| u.taken == usize::MAX) =>
                    {
                        ssa.repr[v.index()] = ssa.repr[v.index()].borrowed();
                    }
                    Inst::Read(x, ..) => self.lend(ssa, v, x, u64::MAX),
                    Inst::Field(x, k) => {
                        self.lend(ssa, v, x, 1u64.checked_shl(k).unwrap_or(u64::MAX));
                    }
                    _ => {}
                }
                reads.instruction(ssa, id, borrowed, end, v, inst);
            }
            if let End::Return(args) | End::Jump(_, args) = end {
                for &x in ssa.args(args) {
                    reads.mask &= !x.bit();
                    reads.reader &= !matches!(end, End::Return(_)) || !owns(ssa, x);
                }
            }
            if let End::Jump(to, args) = end
                && to.index() > i
                && !self.uses.is_empty()
            {
                for (p, &x) in ssa.blocks[to.index()].params().zip(ssa.args(args)) {
                    self.join(ssa, p, x);
                }
            }
        }
        reads.finish(ssa)
    }

    fn prepare(&mut self, ssa: &Ssa, borrowed: &[Option<u64>]) {
        self.uses.clear();
        let source = |&(v, inst): &(Val, Inst)| {
            matches!(inst, Inst::Read(..) | Inst::Field(..)) && owns(ssa, v)
        };
        if !ssa.code.iter().any(source) {
            return;
        }
        let unused = Uses {
            taken: usize::MAX,
            last: 0,
            opened: false,
            loan: Loan::Unseen,
            block: 0,
        };
        self.uses.resize(ssa.repr.len(), unused);
        self.sources.clear();
        self.sources.resize(ssa.blocks.len(), 0);
        for i in (0..ssa.blocks.len()).rev() {
            self.uses(ssa, i, borrowed);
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
    fn uses(&mut self, ssa: &Ssa, i: usize, borrowed: &[Option<u64>]) {
        let block = &ssa.blocks[i];
        let end = 2 * wide(block.code.end) + 1;
        match block.end {
            End::Return(args) => ssa.args(args).iter().for_each(|&x| self.take(x, end)),
            End::Jump(to, args) => self.jump(ssa, i, to.index(), ssa.args(args), end),
            End::Branch(_, yes, no) => {
                self.sources[yes.index() - 1] = i;
                self.sources[no.index() - 1] = i;
            }
        }
        for j in block.range().rev() {
            let (v, inst) = ssa.code[j];
            if v != Val::NONE {
                self.uses[v.index()].block = narrow(i);
            }
            let at = 2 * j + 2;
            match inst {
                Inst::Record(args) => ssa.args(args).iter().for_each(|&x| self.take(x, at)),
                Inst::Store(to, _, x, _) | Inst::Replace(to, _, x, _) => {
                    self.read(to, at);
                    self.take(x, at);
                }
                Inst::Call(f, args) => {
                    self.arguments(ssa.args(args), at, !known(borrowed, f.index()));
                }
                Inst::Host(op, args) => self.arguments(ssa.args(args), at, takes(op)),
                Inst::Read(base, ..) | Inst::Field(base, _) if owns(ssa, v) => {
                    self.projection(ssa, v, base, at, matches!(inst, Inst::Field(..)));
                }
                _ => inst.inputs(&ssa.operands, |x| self.read(x, at)),
            }
        }
    }

    fn arguments(&mut self, args: &[Val], at: usize, taken: u64) {
        for (i, &x) in args.iter().enumerate() {
            if taken & Val::new(i).bit() == 0 {
                self.read(x, at);
            } else {
                self.take(x, at);
            }
        }
    }

    /// A block parameter that can borrow reads the value that a jump gives it.
    fn jump(&mut self, ssa: &Ssa, from: usize, to: usize, args: &[Val], at: usize) {
        if to > from {
            self.sources[to - 1] = from;
        }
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
        // If `base` can give `v` away, `v` can give its own parts away in turn.
        let gives = uses.opened && (field || whole.taken != usize::MAX);
        // A later update can only change `base` in place if nothing else needs it.
        if uses.taken == usize::MAX && whole.taken > uses.last && !gives {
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
            self.uses[p.index()].block = narrow(i);
            if let Loan::From(owner) = self.uses[p.index()].loan
                && owns(ssa, p)
                && self.uses[p.index()].taken == usize::MAX
                && (owner == NOBODY
                    || self.dominates(wide(self.uses[owner.value.index()].block), i))
            {
                ssa.repr[p.index()] = ssa.repr[p.index()].borrowed();
            } else {
                self.uses[p.index()].loan = Loan::Unseen;
            }
        }
    }

    fn lend(&mut self, ssa: &mut Ssa, v: Val, base: Val, fields: u64) {
        if owns(ssa, v) && self.uses[v.index()].taken == usize::MAX {
            let own = if owns(ssa, base) {
                Owner {
                    value: base,
                    fields,
                }
            } else {
                NOBODY
            };
            self.uses[v.index()].loan = Loan::From(self.owner(base).unwrap_or(own));
            ssa.repr[v.index()] = ssa.repr[v.index()].borrowed();
        }
    }

    /// Note that a jump gives `x` to the block parameter `p`.
    fn join(&mut self, ssa: &Ssa, p: Val, x: Val) {
        let owner = self.owner(x).unwrap_or(NOBODY);
        let join = &mut self.uses[p.index()].loan;
        *join = match *join {
            _ if owns(ssa, x) => Loan::Mixed,
            Loan::Unseen | Loan::From(NOBODY) => Loan::From(owner),
            Loan::From(a) if owner == NOBODY || a.value == owner.value => Loan::From(Owner {
                value: a.value,
                fields: a.fields | owner.fields,
            }),
            _ => Loan::Mixed,
        };
    }

    /// Whether every path to block `b` goes through block `a`, as when no jump
    /// from before `a` leads past it.
    fn dominates(&self, a: usize, b: usize) -> bool {
        a <= b && self.sources[a..b].iter().all(|&from| from >= a)
    }
}

fn returns(ssa: &Ssa, end: End, v: Val) -> bool {
    matches!(end, End::Jump(_, a) | End::Return(a) if ssa.args(a).first() == Some(&v))
}

fn known(borrowed: &[Option<u64>], id: usize) -> u64 {
    borrowed.get(id).copied().flatten().unwrap_or(0)
}

/// A reader can borrow every list and record, including projections and joins.
/// Other functions can borrow individual parameters in `mask`.
struct Reads {
    reader: bool,
    mask: u64,
    late: Option<u64>,
}

impl Reads {
    fn instruction(
        &mut self,
        ssa: &Ssa,
        id: usize,
        borrowed: &[Option<u64>],
        end: End,
        v: Val,
        inst: Inst,
    ) {
        self.allocation(ssa, v, inst);
        match inst {
            Inst::Call(f, a) if f.index() == id => {
                self.late = None;
                for (i, &x) in ssa.args(a).iter().enumerate() {
                    let p = Val::new(i);
                    if p != x {
                        self.mask &= !(x.bit() | p.bit());
                    }
                }
            }
            Inst::Call(f, a) => {
                let mask = known(borrowed, f.index());
                // Releasing an argument after a tail call to an unfinished
                // callee could break a cycle of tail jumps.
                if mask == 0 && returns(ssa, end, v) {
                    self.reader = false;
                    self.mask = 0;
                }
                self.reader &= !owns(ssa, v);
                for (i, &x) in ssa.args(a).iter().enumerate() {
                    if mask & Val::new(i).bit() == 0 {
                        self.mask &= !x.bit();
                        self.reader &= !owns(ssa, x);
                    }
                }
            }
            Inst::Field(x, _) | Inst::Read(x, ..) if owns(ssa, v) => self.mask &= !x.bit(),
            Inst::Result(_) => self.reader &= !owns(ssa, v),
            Inst::Host(..) if !owns(ssa, v) => (),
            Inst::Host(..) | Inst::Record(..) | Inst::Store(..) => {
                self.reader = false;
                inst.inputs(&ssa.operands, |x| self.mask &= !x.bit());
            }
            _ => {}
        }
    }

    fn finish(self, ssa: &Ssa) -> (bool, u64) {
        let mut mask = self.mask;
        // A zero mask also marks a potential cycle of tail calls. Leave
        // the high bits alone if there are no loans to shorten.
        if !self.reader
            && let Some(late) = self.late
            && late != u64::MAX
            && ssa.blocks[0]
                .params()
                .any(|p| mask & p.bit() != 0 && counts(ssa, p))
        {
            mask &= late;
        }
        (self.reader, mask)
    }

    fn allocation(&mut self, ssa: &Ssa, v: Val, inst: Inst) {
        // Take arguments we finish with before the last allocation, to free
        // them first. For recursion, avoid counting on each call instead.
        if let Some(late) = &mut self.late {
            if matches!(inst, Inst::Call(..) | Inst::Host(..)) && owns(ssa, v) {
                *late = 0;
            }
            if *late != u64::MAX {
                inst.inputs(&ssa.operands, |x| *late |= x.bit());
            }
        }
    }
}
