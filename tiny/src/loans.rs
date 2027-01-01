//! Find the values that a function only reads. While the record or list that
//! one comes from stays alive, nothing has to count a reference to it.

use crate::{
    share::{counts, family, mode, owns},
    ssa::{Args, BlockId, End, Host, Inst, Ssa, Val, narrow, wide},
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

/// Whether nothing that a routine returns or keeps can be one of its arguments.
const fn looks(op: Host) -> bool {
    use Host::{EqualPart, EqualWords, HexText, Output, SplitText, WriteBytes};
    matches!(
        op,
        EqualPart | EqualWords | HexText | Output | SplitText | WriteBytes
    )
}

#[derive(Clone, Copy)]
#[expect(clippy::struct_excessive_bools, reason = "each can be true alone")]
struct Uses {
    /// The first place that takes the value, among those after the current one.
    taken: usize,
    /// The first place that control can reach after something takes the value.
    next: usize,
    /// The last place that reads it or something borrowed from it.
    last: usize,
    /// The block that defines the value.
    block: u32,
    /// The fields that something after the current place reads.
    fields: u64,
    /// Whether something takes a field or an item of it.
    opened: bool,
    /// Whether something writes over an item of it.
    updated: bool,
    /// Whether a record or a later block gets it. The mask of a record leaves out
    /// borrowed fields, and a block can need a reference of its own.
    passed: bool,
    /// Whether it's a part of a text from a split that can keep its parts.
    part: bool,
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
    /// Where control goes after the current instruction if that ends its block.
    next: usize,
    /// This function, and the arguments of calls to itself that it may borrow.
    own: (usize, u64),
    /// The arguments in `own`, each with what keeps its next value alive.
    needs: Vec<(Val, Val)>,
    /// The loops around the current block, outermost first: the block where each
    /// starts, its first value and the place where it ends.
    loops: Vec<(usize, usize, usize)>,
    /// The first block that leads to each block after the first.
    sources: Vec<usize>,
    /// The places of the splits whose lists do nothing but lend their parts.
    splits: Vec<usize>,
    /// Whether something takes an item that a list lends, so that has to count it.
    pub(crate) given: bool,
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

    /// Resolve loans and choose which arguments the caller can keep. If a function
    /// calls itself, guess which of its arguments those calls can borrow and try again
    /// with fewer until the guess holds.
    pub(crate) fn find(
        &mut self,
        id: usize,
        ssa: &mut Ssa,
        borrowed: &[Option<u64>],
    ) -> (bool, u64) {
        self.own = (id, descends(ssa, id));
        let saved = (self.own.1 != 0).then(|| ssa.repr.clone());
        loop {
            let found = self.attempt(id, ssa, borrowed);
            let kept = self.own.1 & found.1;
            let Some(saved) = saved.as_ref().filter(|_| !found.0 && kept != self.own.1) else {
                return found;
            };
            self.own.1 = kept;
            ssa.repr.clone_from(saved);
        }
    }

    /// Do that for one guess, and return the arguments that it holds for.
    fn attempt(&mut self, id: usize, ssa: &mut Ssa, borrowed: &[Option<u64>]) -> (bool, u64) {
        self.prepare(ssa, borrowed);
        self.needs.clear();
        let mut reads = Reads {
            reader: !self.given,
            mask: u64::MAX,
            late: Some(u64::MAX),
            own: self.own.1,
        };
        for i in 0..ssa.blocks.len() {
            if !self.uses.is_empty() {
                self.parameters(ssa, i);
            }
            let end = ssa.blocks[i].end;
            for j in ssa.blocks[i].range() {
                let (v, inst) = ssa.code[j];
                self.borrow(ssa, v, inst);
                self.descend(ssa, inst);
                reads.instruction(ssa, id, borrowed, end, v, inst);
            }
            if let End::Return(args) | End::Jump(_, args) = end {
                for &x in ssa.args(args) {
                    reads.mask &= !x.parameter();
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
        let (reader, mask) = reads.finish(ssa);
        (reader, self.kept(mask))
    }

    /// Note which parameter keeps each argument of a call to this function alive.
    fn descend(&mut self, ssa: &Ssa, inst: Inst) {
        let Inst::Call(f, args) = inst else { return };
        if f.index() != self.own.0 || self.own.1 == 0 {
            return;
        }
        for (p, &x) in ssa.blocks[0].params().zip(ssa.args(args)) {
            if self.own.1 & p.parameter() != 0 && p != x {
                let owner = self.owner(x).map(|o| o.value);
                if owner.is_some() || owns(ssa, x) {
                    self.needs.push((p, owner.unwrap_or(x)));
                }
            }
        }
    }

    /// Leave out the arguments in `mask` that calls to this function shouldn't borrow.
    fn kept(&self, mut mask: u64) -> u64 {
        // A function that only goes down a tree can free it on the way. But what
        // comes out of another argument has to outlive the call anyway.
        for &(p, _) in &self.needs {
            if !self.needs.iter().any(|&(to, x)| to == p && x != p) {
                mask &= !p.parameter();
            }
        }
        // An argument can only borrow from one that is borrowed too.
        let stuck =
            |mask, &&(p, x): &&(Val, Val)| mask & p.parameter() != 0 && mask & x.parameter() == 0;
        while let Some((p, _)) = self.needs.iter().find(|n| stuck(mask, n)) {
            mask &= !p.parameter();
        }
        mask
    }

    fn borrow(&mut self, ssa: &mut Ssa, v: Val, inst: Inst) {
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
            Inst::Read(x, ..) | Inst::Item(x, _) => self.lend(ssa, v, x, u64::MAX),
            Inst::Field(x, k) => {
                self.lend(ssa, v, x, 1u64.checked_shl(k).unwrap_or(u64::MAX));
            }
            _ => {}
        }
    }

    fn prepare(&mut self, ssa: &mut Ssa, borrowed: &[Option<u64>]) {
        self.uses.clear();
        self.given = false;
        // A record can copy an item that has only numbers.
        let copies = |x: &Val| {
            let at = ssa.code.binary_search_by_key(x, |c| c.0);
            at.is_ok_and(|at| matches!(ssa.code[at].1, Inst::Read(_, _, 0)))
        };
        let source = |&(v, inst): &(Val, Inst)| {
            matches!(inst, Inst::Read(..) | Inst::Field(..)) && counts(ssa, v)
                || matches!(inst, Inst::Record(args) if ssa.args(args).first().is_some_and(copies))
        };
        if !ssa.code.iter().any(source) {
            return;
        }
        let unused = Uses {
            taken: usize::MAX,
            next: usize::MAX,
            last: 0,
            fields: 0,
            opened: false,
            updated: false,
            passed: false,
            part: false,
            loan: Loan::Unseen,
            block: 0,
        };
        self.uses.resize(ssa.repr.len(), unused);
        self.sources.clear();
        self.sources.resize(ssa.blocks.len(), 0);
        self.loops.clear();
        self.find_splits(ssa);
        for i in (0..ssa.blocks.len()).rev() {
            self.uses(ssa, i, borrowed);
        }
        self.keep_parts(ssa);
    }

    /// Find the splits whose lists the code only measures and reads.
    fn find_splits(&mut self, ssa: &Ssa) {
        self.splits.clear();
        let split = |c: &(Val, Inst)| matches!(c.1, Inst::Host(Host::SplitText, _));
        let Some(first) = ssa.code.iter().position(split) else {
            return;
        };
        let code = &ssa.code[first..];
        self.splits
            .extend((first..).zip(code).filter(|c| split(c.1)).map(|c| c.0));
        let mut escape = |x: Val| self.splits.retain(|&at| ssa.code[at].0 != x);
        for &(_, inst) in code {
            if !matches!(inst, Inst::Length(_) | Inst::Read(..)) {
                inst.inputs(&ssa.operands, &mut escape);
            }
        }
        for block in &ssa.blocks {
            if let End::Jump(_, args) | End::Return(args) = block.end {
                ssa.args(args).iter().copied().for_each(&mut escape);
            }
        }
        for &(v, inst) in code {
            if let Inst::Read(list, ..) = inst
                && self.splits.iter().any(|&at| ssa.code[at].0 == list)
            {
                self.uses[v.index()].part = true;
                // What takes a part needs a copy, not a reference.
                self.uses[list.index()].updated = true;
            }
        }
    }

    /// Store the parts of a text with their list if the code may only look at some of
    /// them. Copy the others. A loop over the list often keeps every part.
    fn keep_parts(&mut self, ssa: &mut Ssa) {
        for split in std::mem::take(&mut self.splits) {
            let list = ssa.code[split].0;
            let part = |c: &(Val, Inst)| matches!(c.1, Inst::Read(x, ..) if x == list);
            let taken = |c: &(Val, Inst)| self.uses[c.0.index()].taken != usize::MAX;
            let fixed = |c: &(Val, Inst)| {
                let Inst::Read(_, at, _) = c.1 else {
                    return false;
                };
                let at = ssa.code.binary_search_by_key(&at, |c| c.0);
                at.is_ok_and(|at| matches!(ssa.code[at].1, Inst::Num(_)))
            };
            let mut parts = ssa.code[split..].iter().filter(|c| part(c));
            if parts.all(|c| taken(c) && !fixed(c)) {
                continue;
            }
            if let Inst::Host(op, _) = &mut ssa.code[split].1 {
                *op = Host::SplitTogether;
            }
            for at in split..ssa.code.len() {
                let c = ssa.code[at];
                if let Inst::Read(_, i, _) = c.1
                    && part(&c)
                    && taken(&c)
                {
                    ssa.code[at].1 = Inst::Host(Host::CopyItem, ssa.arguments([list, i]));
                }
            }
        }
    }

    fn read(&mut self, v: Val, mut at: usize) {
        // A loop needs what it captures until it ends.
        if let Some(&(.., end)) = self.loops.iter().find(|l| v.index() < l.1) {
            at = at.max(end);
        }
        let last = &mut self.uses[v.index()].last;
        *last = at.max(*last);
    }

    fn take(&mut self, v: Val, at: usize) {
        self.read(v, at);
        let next = self.next.max(at);
        let uses = &mut self.uses[v.index()];
        (uses.taken, uses.next) = (at, next.min(uses.next));
    }

    /// Find the loops around block `i`, which ends at `end`.
    fn enter(&mut self, ssa: &Ssa, i: usize, end: usize) {
        while self.loops.last().is_some_and(|l| l.0 > i) {
            self.loops.pop();
        }
        if let End::Jump(to, _) = ssa.blocks[i].end
            && to.index() <= i
        {
            let first = wide(ssa.blocks[to.index()].params.start);
            self.loops.push((to.index(), first, end));
        }
    }

    /// Go through a block backwards. Each instruction has an even place and the
    /// end of a block an odd one.
    fn uses(&mut self, ssa: &mut Ssa, i: usize, borrowed: &[Option<u64>]) {
        let (range, finish) = (ssa.blocks[i].range(), ssa.blocks[i].end);
        let end = 2 * range.end + 1;
        let start = |b: BlockId| 2 * ssa.blocks[b.index()].range().start;
        self.enter(ssa, i, end);
        self.next = match finish {
            End::Return(_) => usize::MAX,
            End::Jump(to, _) => start(to),
            End::Branch(_, yes, no) => start(yes).min(start(no)),
        };
        match finish {
            End::Return(args) => ssa.args(args).iter().for_each(|&x| self.take(x, end)),
            End::Jump(to, args) => self.jump(ssa, i, to.index(), ssa.args(args), end),
            End::Branch(_, yes, no) => {
                self.sources[yes.index() - 1] = i;
                self.sources[no.index() - 1] = i;
            }
        }
        for j in range.clone().rev() {
            let (v, inst) = ssa.code[j];
            if v != Val::NONE {
                self.uses[v.index()].block = narrow(i);
            }
            let at = 2 * j + 2;
            if j + 1 != range.end {
                self.next = 0;
            }
            if let Inst::Record(args) = inst
                && let Some((list, first)) = copied(ssa, range.start, j, args)
                // The list counts references to its items' words, but not to an item.
                && !self.uses[v.index()].passed
                && self.lendable(v, list, 0)
            {
                ssa.code[j].1 = Inst::Item(list, first);
                self.read(first, at);
                self.projection(ssa, v, list, at, 0);
            } else {
                self.instruction(ssa, (v, inst), at, borrowed);
            }
        }
    }

    #[inline]
    fn instruction(
        &mut self,
        ssa: &Ssa,
        (v, inst): (Val, Inst),
        at: usize,
        borrowed: &[Option<u64>],
    ) {
        match inst {
            Inst::Record(args) => {
                for &x in ssa.args(args) {
                    self.take(x, at);
                    self.uses[x.index()].passed = true;
                }
            }
            Inst::Store(to, _, x, _) | Inst::Replace(to, _, x, _) => {
                // It can release the number that it writes over.
                if ssa.repr[to.index()].packed() || mode(ssa, to) == 2 {
                    self.take(to, at);
                    self.uses[to.index()].updated = true;
                }
                self.read(to, at);
                self.take(x, at);
            }
            Inst::Call(f, args) => {
                let (own, mask) = self.own;
                let other = f.index() != own;
                let mask = if other {
                    known(borrowed, f.index())
                } else {
                    mask
                };
                self.arguments(ssa.args(args), at, !mask);
            }
            Inst::Host(op, args) => self.host(op, ssa.args(args), at),
            Inst::Read(base, ..) if owns(ssa, v) => self.projection(ssa, v, base, at, 0),
            Inst::Field(base, i) if owns(ssa, v) => {
                self.projection(ssa, v, base, at, 1 << i.min(63));
            }
            _ => inst.inputs(&ssa.operands, |x| self.read(x, at)),
        }
    }

    fn host(&mut self, op: Host, args: &[Val], at: usize) {
        self.arguments(args, at, takes(op));
        if !looks(op) {
            for &x in args {
                if self.uses[x.index()].part {
                    self.take(x, at);
                }
            }
        }
        if matches!(op, Host::Private | Host::SetWord | Host::Swap) {
            self.uses[args[0].index()].updated = true;
        }
    }

    fn arguments(&mut self, args: &[Val], at: usize, taken: u64) {
        for (i, &x) in args.iter().enumerate() {
            if taken & Val::new(i).parameter() == 0 {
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
            if to > from && uses.taken == usize::MAX && !self.uses[x.index()].part {
                self.read(x, uses.last.max(at));
                let passed = &mut self.uses[x.index()];
                passed.opened |= uses.opened;
                passed.passed = true;
            } else {
                self.take(x, at);
                self.take(p, at);
            }
        }
    }

    /// Whether `v` can borrow from `base`, which it comes from. The bit in `field`
    /// says which field it is. It's 0 for an item of a list.
    fn lendable(&self, v: Val, base: Val, field: u64) -> bool {
        let uses = self.uses[v.index()];
        let whole = self.uses[base.index()];
        // If `base` can give `v` away, `v` can give its own parts away in turn. A
        // record can't if something reads the same field again.
        let gives = if field == 0 {
            whole.taken != usize::MAX
        } else {
            whole.fields & field == 0
        };
        // A later update can only change `base` in place if nothing else needs it.
        uses.taken == usize::MAX && whole.taken > uses.last && !(uses.opened && gives)
    }

    /// Decide whether `v` borrows from `base`.
    fn projection(&mut self, ssa: &Ssa, v: Val, base: Val, at: usize, field: u64) {
        let uses = self.uses[v.index()];
        let whole = self.uses[base.index()];
        // If a list outlives an item, only what takes the item has to count it. But an
        // update can move the item out.
        let outlives = whole.last > uses.last || !owns(ssa, base);
        let apart =
            field == 0 && !uses.passed && !whole.updated && whole.next > uses.last && outlives;
        if apart || self.lendable(v, base, field) {
            self.given |= uses.taken != usize::MAX;
            self.uses[v.index()].taken = usize::MAX;
            self.read(base, uses.last);
        } else {
            self.uses[v.index()].taken = at;
            // A node of a tree has no storage that an update could reuse.
            let node = ssa.repr[v.index()].ty() == ssa.repr[base.index()].ty();
            self.uses[base.index()].opened |= !node || uses.opened;
        }
        self.uses[base.index()].fields |= field;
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
        if !counts(ssa, v) {
            return;
        }
        let uses = self.uses[v.index()];
        let taken = uses.taken != usize::MAX;
        let own = if owns(ssa, base) {
            Owner {
                value: base,
                fields,
            }
        } else {
            NOBODY
        };
        let owner = self.owner(base).unwrap_or(own);
        if owns(ssa, v) {
            if taken {
                return;
            }
        } else {
            // `share` covers a number in something that this function borrows.
            let Some(whole) = self.uses.get(owner.value.index()) else {
                return;
            };
            // Nothing should stay alive just for a number. A record that dies can
            // hand over the number in it.
            if whole.updated
                || whole.taken.min(whole.last) <= uses.last
                || taken && owner.fields != u64::MAX
            {
                return;
            }
            self.given |= taken;
        }
        self.uses[v.index()].loan = Loan::From(owner);
        ssa.repr[v.index()] = ssa.repr[v.index()].borrowed();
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

/// The list and the index of the item that a record copies, if it still has the item.
fn copied(ssa: &Ssa, start: usize, j: usize, args: Args) -> Option<(Val, Val)> {
    let args = ssa.args(args);
    let code = &ssa.code[start..j];
    let at = code.binary_search_by_key(args.first()?, |c| c.0).ok()?;
    let Inst::Read(list, first, 0) = code[at].1 else {
        return None;
    };
    let repr = ssa.repr[list.index()];
    let mut words = 0;
    for &(v, inst) in &code[at..] {
        match inst {
            Inst::Read(x, y, i) if (x, y, Some(&v)) == (list, first, args.get(wide(i.into()))) => {
                words += 1;
            }
            Inst::Store(to, ..) | Inst::Replace(to, ..) if to == list => return None,
            _ => {}
        }
    }
    (repr.packed() && usize::from(repr.stride() / 8) == args.len() && words == args.len())
        .then_some((list, first))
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
    /// The arguments of calls to itself that `Loans` decides on.
    own: u64,
}

impl Reads {
    #[inline]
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
                    if p != x && self.own & p.parameter() == 0 {
                        self.mask &= !(x.parameter() | p.parameter());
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
                    if mask & Val::new(i).parameter() == 0 {
                        self.mask &= !x.parameter();
                        self.reader &= !owns(ssa, x);
                    }
                }
            }
            Inst::Field(x, _) | Inst::Read(x, ..) | Inst::Item(x, _) if owns(ssa, v) => {
                self.mask &= !x.parameter();
            }
            Inst::Result(_) => self.reader &= !owns(ssa, v),
            Inst::Host(..) if !owns(ssa, v) => (),
            Inst::Host(..) | Inst::Record(..) | Inst::Store(..) | Inst::Replace(..) => {
                self.reader = false;
                inst.inputs(&ssa.operands, |x| self.mask &= !x.parameter());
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
                .any(|p| mask & p.parameter() != 0 && counts(ssa, p))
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
                inst.inputs(&ssa.operands, |x| *late |= x.parameter());
            }
        }
    }
}

/// The parameters to guess that a function can borrow when it calls itself. They get
/// values that it only reads, and it makes no record that could be part of one.
fn descends(ssa: &Ssa, id: usize) -> u64 {
    let (mut made, mut changed, mut fresh) = (0, 0, 0);
    for &(v, inst) in &ssa.code {
        match inst {
            Inst::Record(_) => made |= family(ssa.repr[v.index()]),
            Inst::Call(f, args) if f.index() == id => {
                for (p, &x) in ssa.blocks[0].params().zip(ssa.args(args)) {
                    if p != x && owns(ssa, p) {
                        changed |= p.parameter();
                        if !reads(ssa, x) {
                            fresh |= p.parameter();
                        }
                    }
                }
            }
            _ => {}
        }
    }
    if changed & !fresh == 0 {
        return 0;
    }
    let keeps = |p: &Val| owns(ssa, *p) && made & family(ssa.repr[p.index()]) == 0;
    let params = ssa.blocks[0].params().filter(keeps);
    let mask = params.fold(0, |all, p| all | p.parameter()) & !fresh;
    // One argument has to keep what comes out of it alive for another.
    if mask.count_ones() > 1 { mask } else { 0 }
}

/// Whether `x` comes out of a list or record, or from before its block.
fn reads(ssa: &Ssa, x: Val) -> bool {
    use Inst::{Field, Item, Literal, Num, Read};
    let Ok(at) = ssa.code.binary_search_by_key(&x, |c| c.0) else {
        return true;
    };
    matches!(
        ssa.code[at].1,
        Field(..) | Read(..) | Item(..) | Literal(..) | Num(_)
    )
}
