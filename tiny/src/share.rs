//! Place reference counts on physical records and buffers. A consuming use
//! takes the last reference. A read keeps its owner through the instruction.

use crate::{
    Emitter,
    check::item,
    check::{BYTES, EMPTY, END_PACKED, INT, NAT, PACKED, RECORD, ROWS, TEXT, TEXTS, Ty, payload},
    loans::{Loans, Owner, takes},
    range::{Range, bound},
    ssa::{Args, Bin, End, FunId, Host, Inst, Repr, Ssa, Val, fits, narrow, wide},
};

pub(crate) fn managed(t: Ty) -> bool {
    matches!(
        payload(t).unwrap_or(t),
        EMPTY | TEXT | TEXTS | RECORD..=ROWS | PACKED..=END_PACKED
    )
}

pub(crate) fn counts(ssa: &Ssa, v: Val) -> bool {
    v != Val::NONE && ssa.repr[v.index()].counted()
}

/// Whether a value is a list or a record with its own reference.
pub(crate) fn owns(ssa: &Ssa, v: Val) -> bool {
    counts(ssa, v) && ssa.repr[v.index()].pointer()
}

impl Repr {
    /// Whether this value owns a reference that needs a release.
    #[must_use]
    pub fn counted(self) -> bool {
        !self.is_borrowed() && (managed(self.ty()) || self.number())
    }

    /// Whether this is a list or a record.
    #[must_use]
    pub fn pointer(self) -> bool {
        managed(self.ty())
    }
}

// A string and its bytes share storage. Tag collisions only inhibit a borrow.
fn family(repr: Repr) -> u64 {
    let t = repr.ty();
    let t = payload(t).unwrap_or(t);
    1u64.wrapping_shl(if t == TEXT { BYTES } else { t })
}

fn returns(ssa: &Ssa, end: End, v: Val) -> bool {
    matches!(end, End::Jump(_, a) | End::Return(a) if ssa.args(a).first() == Some(&v))
}

pub(crate) fn pointers(ssa: &Ssa, v: Val) -> bool {
    let t = ssa.repr[v.index()].ty();
    item(payload(t).unwrap_or(t)).is_some_and(managed)
}

/// What a routine has to count when it adds items to a list: nothing, pointers
/// or numbers of any size.
pub(crate) fn mode(ssa: &Ssa, v: Val) -> u16 {
    let t = ssa.repr[v.index()].ty();
    match item(payload(t).unwrap_or(t)) {
        Some(t) if managed(t) => 1,
        Some(INT | NAT) => 2,
        _ => 0,
    }
}

/// Whether a conversion gives the same number as another type.
fn same_number(ssa: &Ssa, v: Val, from: Val) -> bool {
    v != Val::NONE && [v, from].iter().all(|x| ssa.repr[x.index()].number())
}

/// Make the result of a constant live until exit, so that nothing has to count
/// references to it.
fn pin(ssa: &mut Ssa) {
    let block = ssa.blocks.last_mut().unwrap();
    let End::Return(args) = block.end else {
        return;
    };
    debug_assert_eq!(wide(block.code.end), ssa.code.len());
    for i in args.range() {
        let v = ssa.operands[i];
        if ssa.repr[v.index()].counted() {
            ssa.code.push((Val::NONE, Inst::Effect(Host::Pin, v)));
        }
    }
    block.code.end = narrow(ssa.code.len());
}

/// The number that can't be large in each arm of the branch after a block,
/// because the block compares it with a small one.
fn tested(ssa: &Ssa, block: usize) -> [Val; 2] {
    let block = &ssa.blocks[block];
    let (End::Branch(test, ..), Some(&(v, Inst::Binary(op, a, b)))) =
        (block.end, ssa.code[block.range()].last())
    else {
        return [Val::NONE; 2];
    };
    // Below a small number an integer can still be large.
    let natural = ssa.repr[a.index()].ty() != INT;
    let small = ssa.ranges[b.index()].small() || ssa.repr[b.index()] == Repr::WORD;
    if v != test || !ssa.repr[a.index()].number() || !small {
        return [Val::NONE; 2];
    }
    match op {
        Bin::Eq => [a, Val::NONE],
        Bin::Ne => [Val::NONE, a],
        Bin::Lt | Bin::Le if natural => [a, Val::NONE],
        Bin::Gt | Bin::Ge if natural => [Val::NONE, a],
        _ => [Val::NONE; 2],
    }
}

/// Each live reference needs either the whole value (all bits set) or
/// specific fields. A list update also names the slot it will replace.
#[derive(Default)]
struct Live {
    values: Vec<(Val, u64)>,
    slot: Option<(Val, Val)>,
}

impl Live {
    fn insert(&mut self, v: Val, fields: u64) -> u64 {
        match self.values.binary_search_by_key(&v, |x| x.0) {
            Ok(i) => {
                let old = self.values[i].1;
                self.values[i].1 |= fields;
                old
            }
            Err(i) => {
                self.values.insert(i, (v, fields));
                0
            }
        }
    }

    fn has(&self, v: Val) -> bool {
        self.values.binary_search_by_key(&v, |x| x.0).is_ok()
    }

    fn remove(&mut self, v: Val) -> bool {
        if let Ok(i) = self.values.binary_search_by_key(&v, |x| x.0) {
            self.values.remove(i);
            return true;
        }
        false
    }
}

#[derive(Default)]
struct Plan {
    start: usize,
    live: Args,
    slot: Option<(Val, Val)>,
    /// What to do first, from `Program::sunk`.
    sunk: Args,
    dead: Args,
    unused: Args,
    /// Whether a jump back repeats this block.
    header: bool,
}

/// Where a value comes from, and what happens to it.
#[derive(Clone, Copy)]
struct Origin {
    /// The record that it's a field of, and the bit of that field.
    parent: Val,
    bit: u16,
    /// Whether a list starts fresh, and whether anything can share it.
    fresh: bool,
    shared: bool,
    /// The first instruction that reads a counted field from it.
    opened: u32,
    /// The first instruction that can take the value away.
    taken: u32,
    /// The same for the values of its fields.
    field_taken: u32,
}

/// Scratch storage for one function. The two arms of a branch each have
/// exactly one predecessor, so a release on an edge goes at the arm's start.
#[derive(Default)]
pub(crate) struct Program {
    borrowed: Vec<Option<u64>>,
    /// The bounds of what each function returns.
    results: Vec<Range>,
    constants: Vec<Range>,
    live: Live,
    saved: Vec<(Val, u64)>,
    edits: Vec<(usize, Inst)>,
    plan: Vec<Plan>,
    barrier: usize,
    origins: Vec<Origin>,
    moves: Vec<(Val, Val)>,
    updates: Vec<usize>,
    loans: Loans,
    /// What each arm of the current branch does first.
    first: [Vec<Inst>; 2],
    /// The same for all arms, for `Plan::sunk`.
    sunk: Vec<Inst>,
}

impl Program {
    pub(crate) fn add(&mut self, id: usize, ssa: &mut Ssa, small: u64, emitter: &mut dyn Emitter) {
        if ssa.constant {
            pin(ssa);
        }
        self.bound(id, ssa, small);
        let borrowed = &self.borrowed;
        self.loans.find(ssa, |inst, i| match inst {
            Inst::Call(f, _) => {
                let mask = borrowed.get(f.index()).copied().flatten().unwrap_or(0);
                mask & Val::new(i).bit() != 0
            }
            Inst::Host(op, _) => !takes(op, i),
            _ => false,
        });
        if ssa.repr.iter().copied().any(Repr::counted) {
            self.borrow_parameters(id, ssa);
        }
        if ssa.repr.iter().copied().any(Repr::counted) {
            self.plan.clear();
            self.plan.resize_with(ssa.blocks.len(), Plan::default);
            self.saved.clear();
            self.sunk.clear();
            self.origins(ssa);
            for i in (0..ssa.blocks.len()).rev() {
                self.block(ssa, i);
            }
            self.reuse(ssa);
            self.rebuild(ssa);
        }
        emitter.function(FunId::new(id), ssa);
    }

    /// A number that can't be large needs no count.
    fn bound(&mut self, id: usize, ssa: &mut Ssa, small: u64) {
        if self.results.len() <= id {
            self.results.resize(id + 1, Range::ANY);
        }
        self.results[id] = bound(ssa, id, small, &self.results, &mut self.constants);
        for (repr, range) in ssa.repr.iter_mut().zip(&ssa.ranges) {
            if range.small() && repr.number() {
                *repr = repr.borrowed();
            }
        }
    }

    fn mask(&mut self, id: usize) -> &mut Option<u64> {
        if self.borrowed.len() <= id {
            self.borrowed.resize(id + 1, None);
        }
        &mut self.borrowed[id]
    }

    /// Choose the parameters that this function borrows, unless a caller has
    /// already transferred its arguments.
    fn borrow_parameters(&mut self, id: usize, ssa: &mut Ssa) {
        if self.mask(id).is_some() || ssa.arity() > 64 {
            return;
        }
        let (reader, mut mask) = self.reads(id, ssa);
        let params = ssa.blocks[0].params();
        if reader {
            // It borrows every list and record, and only counts numbers.
            self.loans.clear();
            for repr in ssa.repr.iter_mut().filter(|r| r.pointer()) {
                *repr = repr.borrowed();
            }
        } else if params
            .clone()
            .any(|p| mask & p.bit() != 0 && counts(ssa, p))
        {
            mask &= Self::late(id, ssa);
        }
        // In grow(a, a), a read of the first list can finish before the
        // second grows. Borrowing the first would force a copy each time.
        let mut owned = 0;
        for p in params.clone() {
            if mask & p.bit() == 0 && owns(ssa, p) {
                owned |= family(ssa.repr[p.index()]);
            }
        }
        for p in params {
            let slot = &mut ssa.repr[p.index()];
            if !slot.counted() {
                mask |= p.bit();
            } else if slot.pointer() && owned & family(*slot) != 0 {
                mask &= !p.bit();
            } else if mask & p.bit() != 0 {
                *slot = slot.borrowed();
            }
        }
        self.borrowed[id] = Some(mask);
    }

    // The values that a function reads after its last allocation. It takes the
    // others, so that it can free them first. A recursive function borrows
    // everything instead of counting on each call.
    fn late(id: usize, ssa: &Ssa) -> u64 {
        let mut late = 0;
        let mut allocated = false;
        for block in ssa.blocks.iter().rev() {
            for &(v, inst) in ssa.code[block.range()].iter().rev() {
                if matches!(inst, Inst::Call(f, _) if f.index() == id) {
                    return u64::MAX;
                }
                if !allocated {
                    inst.inputs(&ssa.operands, |x| late |= x.bit());
                    allocated = matches!(inst, Inst::Call(..) | Inst::Host(..)) && owns(ssa, v);
                }
            }
        }
        if allocated { late } else { u64::MAX }
    }

    // A reader can borrow projections and joins too. In a mixed function
    // those still need their owner, so exclude the source from the mask.
    fn reads(&self, id: usize, ssa: &Ssa) -> (bool, u64) {
        let mut reader = true;
        let mut mask = u64::MAX;
        for block in &ssa.blocks {
            if let End::Return(a) | End::Jump(_, a) = block.end {
                for &x in ssa.args(a) {
                    mask &= !x.bit();
                    reader &= !matches!(block.end, End::Return(_)) || !owns(ssa, x);
                }
            }
            for &(v, inst) in &ssa.code[block.range()] {
                match inst {
                    Inst::Call(f, a) => {
                        let recurse = f.index() == id;
                        let known = self.borrowed.get(f.index()).copied().flatten().unwrap_or(0);
                        // A tail call to an unfinished callee can close a cycle.
                        // Releasing an argument afterwards would lose its tail jump.
                        if !recurse && known == 0 && returns(ssa, block.end, v) {
                            return (false, 0);
                        }
                        reader &= recurse || !owns(ssa, v);
                        for (i, &x) in ssa.args(a).iter().enumerate() {
                            let p = Val::new(i);
                            if recurse && p != x {
                                mask &= !(x.bit() | p.bit());
                            } else if !recurse && known & p.bit() == 0 {
                                mask &= !x.bit();
                                reader &= !owns(ssa, x);
                            }
                        }
                    }
                    Inst::Field(x, _) | Inst::Read(x, ..) if owns(ssa, v) => mask &= !x.bit(),
                    Inst::Result(_) => reader &= !owns(ssa, v),
                    Inst::Host(..) if !owns(ssa, v) => (),
                    Inst::Host(..) | Inst::Record(..) | Inst::Store(..) => {
                        reader = false;
                        inst.inputs(&ssa.operands, |x| mask &= !x.bit());
                    }
                    _ => {}
                }
            }
        }
        (reader, mask)
    }

    /// Find where the values of a function come from. A number in a record or a
    /// list that something else keeps alive needs no count of its own.
    fn origins(&mut self, ssa: &mut Ssa) {
        self.origins.clear();
        let unknown = Origin {
            parent: Val::NONE,
            bit: 0,
            fresh: false,
            shared: false,
            opened: u32::MAX,
            taken: u32::MAX,
            field_taken: u32::MAX,
        };
        self.origins.resize(ssa.repr.len(), unknown);
        for (at, &(v, inst)) in ssa.code.iter().enumerate() {
            if let Inst::Field(from, _) | Inst::Read(from, ..) | Inst::Binary(Bin::To, from, _) =
                inst
                && ssa.repr[v.index()].number()
                && (ssa.repr[from.index()].pointer() || ssa.repr[from.index()].number())
                && !ssa.repr[from.index()].counted()
                && self.loans.owner(from).is_none()
            {
                ssa.repr[v.index()] = ssa.repr[v.index()].borrowed();
            }
            match inst {
                Inst::Field(parent, i) if i < 16 && counts(ssa, v) => {
                    let origin = &mut self.origins[v.index()];
                    (origin.parent, origin.bit) = (parent, 1 << i);
                    let opened = &mut self.origins[parent.index()].opened;
                    *opened = narrow(at).min(*opened);
                }
                Inst::Host(Host::Private, args) => {
                    self.origins[v.index()].fresh = true;
                    self.updates.push(at);
                    self.take(narrow(at), ssa.args(args)[0]);
                }
                Inst::Record(args) | Inst::Call(_, args) | Inst::Host(_, args) => {
                    if matches!(
                        inst,
                        Inst::Host(
                            Host::Array
                                | Host::Append
                                | Host::RepeatWord
                                | Host::Flatten
                                | Host::Cons
                                | Host::Sublist,
                            _
                        )
                    ) {
                        self.origins[v.index()].fresh = true;
                    }
                    for &x in ssa.args(args) {
                        // A call, even one borrowing x, can return an alias.
                        self.origins[x.index()].shared = true;
                        self.take(narrow(at), x);
                    }
                }
                Inst::Store(_, _, x, _) | Inst::Replace(_, _, x, _) => self.take(narrow(at), x),
                _ => {}
            }
        }
    }

    /// Every path to a private parameter must transfer a fresh list.
    /// A shared input rules it out, including one from a later iteration.
    fn reuse(&mut self, ssa: &mut Ssa) {
        if self.updates.is_empty() {
            return;
        }
        let private = |o: &Origin| o.fresh && !o.shared;
        loop {
            let mut changed = false;
            for &(x, p) in self.moves.iter().rev() {
                if !private(&self.origins[x.index()]) {
                    let target = &mut self.origins[p.index()];
                    changed |= target.fresh;
                    target.fresh = false;
                }
            }
            if !changed {
                break;
            }
        }
        self.moves.clear();
        for at in self.updates.drain(..) {
            let Inst::Host(_, args) = ssa.code[at].1 else {
                unreachable!()
            };
            let x = ssa.args(args)[0];
            let origin = &self.origins[x.index()];
            if private(origin) {
                ssa.code[at].1 = Inst::Move(x);
            }
        }
    }

    /// The instruction at `at` can take `v` away.
    fn take(&mut self, at: u32, v: Val) {
        let origin = &mut self.origins[v.index()];
        origin.taken = at.min(origin.taken);
        if origin.parent != Val::NONE {
            let parent = origin.parent.index();
            let taken = &mut self.origins[parent].field_taken;
            *taken = at.min(*taken);
        }
    }

    /// Hold the fields that only one arm of a branch needs at the start of that
    /// arm. Until then their record keeps them.
    fn sink(&mut self, ssa: &Ssa, arms: [usize; 2], at: usize) {
        for (a, b) in [(0, 1), (1, 0)] {
            // What only arm `a` needs dies at the start of the other.
            for k in self.plan[arms[b]].dead.range() {
                let v = self.saved[k].0;
                if self.sink_field(ssa, arms, a, v, at) {
                    self.saved[k].0 = Val::NONE;
                    self.live.remove(v);
                }
            }
        }
        for (list, arm) in self.first.iter_mut().zip(arms) {
            let start = self.sunk.len();
            self.sunk.append(list);
            self.plan[arm].sunk = Args::new(start..self.sunk.len());
        }
    }

    /// Hold `v` at the start of arm `a`, if it's a field whose record can keep it
    /// until the branch at `at`.
    fn sink_field(&mut self, ssa: &Ssa, arms: [usize; 2], a: usize, v: Val, at: usize) -> bool {
        let Some(&origin) = self.origins.get(v.index()) else {
            return false;
        };
        let (parent, bit) = (origin.parent, origin.bit);
        if parent == Val::NONE || wide(origin.opened) < at || self.loans.owner(parent).is_some() {
            return false;
        }
        let Origin {
            taken, field_taken, ..
        } = self.origins[parent.index()];
        if wide(taken) < at {
            return false;
        }
        if !counts(ssa, parent) {
            self.first[a].push(Inst::Effect(Host::Hold, v));
            return true;
        }
        let live = &self.saved[self.plan[arms[a]].live.range()];
        match live.binary_search_by_key(&parent, |x| x.0) {
            Ok(i) if live[i].1 & u64::from(bit) == 0 => return false,
            Ok(_) => self.first[a].push(Inst::Effect(Host::Hold, v)),
            // Taking all fields out at once costs less than keeping the record
            // for this one.
            Err(_) if wide(field_taken) < at || self.needs_sibling(arms[1 - a], parent) => {
                return false;
            }
            Err(_) => {
                let number = if ssa.repr[v.index()].number() { bit } else { 0 };
                self.release(arms, a, parent, [bit, number]);
            }
        }
        self.live.insert(parent, bit.into());
        true
    }

    /// Whether a block needs a field of a record, but not the record.
    fn needs_sibling(&self, block: usize, parent: Val) -> bool {
        let mut live = self.saved[self.plan[block].live.range()].iter();
        live.clone().all(|x| x.0 != parent)
            && live.any(|x| self.origins[x.0.index()].parent == parent)
    }

    /// Release a record at the start of both arms. Arm `a` takes over the field
    /// with this bit, which the second mask repeats if it's a number.
    fn release(&mut self, arms: [usize; 2], a: usize, x: Val, [bit, number]: [u16; 2]) {
        for inst in &mut self.first[a] {
            match inst {
                Inst::ReleaseRest(y, bits, numbers) if *y == x => {
                    *bits |= bit;
                    *numbers |= number;
                    return;
                }
                Inst::Effect(Host::Drop, y) if *y == x => {
                    *inst = Inst::ReleaseRest(x, bit, number);
                    return;
                }
                _ => {}
            }
        }
        self.first[a].push(Inst::ReleaseRest(x, bit, number));
        for k in self.plan[arms[a]].dead.range() {
            if self.saved[k].0 == x {
                self.saved[k].0 = Val::NONE;
                return;
            }
        }
        self.first[1 - a].push(Inst::Effect(Host::Drop, x));
    }

    fn call(&mut self, ssa: &Ssa, j: usize, after: usize, id: usize, args: Args) {
        let mask = *self.mask(id).get_or_insert(0);
        // A call can borrow and take the same value. Keep the borrow live
        // while transferring ownership, and put releases after every result.
        for takes in [false, true] {
            for (i, arg) in args.range().enumerate() {
                if (mask & Val::new(i).bit() == 0) == takes {
                    let at = if takes { j } else { after - 1 };
                    self.use_value(ssa, ssa.operands[arg], at, takes);
                }
            }
        }
    }

    fn block(&mut self, ssa: &mut Ssa, i: usize) {
        self.plan[i].start = self.edits.len();
        let block = ssa.blocks[i].clone();
        let start = block.range().start;
        let end = wide(block.code.end);
        self.after(ssa, i, block.end, end);
        self.barrier = self.edits.len();
        let mut after = end;
        for j in (start..end).rev() {
            self.instruction(ssa, j, after);
            if !matches!(ssa.code[j].1, Inst::Result(_)) {
                after = j;
            }
        }
        self.parameters(ssa, i);
    }

    fn parameters(&mut self, ssa: &Ssa, i: usize) {
        let block = &ssa.blocks[i];
        let first = self.saved.len();
        for p in block.params() {
            if counts(ssa, p) && !self.live.remove(p) {
                self.saved.push((p, 0));
            }
        }
        // Both targets also emit the header test at the back edge. Keep it
        // alone by dropping unused parameters at the start of either arm.
        let unused = Args::new(first..self.saved.len());
        if let End::Branch(_, yes, no) = block.end {
            self.plan[yes.index()].unused = unused;
            self.plan[no.index()].unused = unused;
        } else {
            self.plan[i].unused = unused;
        }
        if i != 0 {
            let at = self.saved.len();
            self.saved.extend_from_slice(&self.live.values);
            self.plan[i].live = Args::new(at..self.saved.len());
            self.plan[i].slot = self.live.slot;
        }
    }

    fn after(&mut self, ssa: &Ssa, i: usize, end: End, at: usize) {
        self.live.values.clear();
        self.live.slot = None;
        let args = match end {
            End::Return(args) => args,
            End::Jump(to, args) => {
                let target = to.index();
                if target > i {
                    let plan = &self.plan[target];
                    self.live
                        .values
                        .extend_from_slice(&self.saved[plan.live.range()]);
                    self.live.slot = plan.slot;
                } else {
                    self.repeated(ssa, target, i, args);
                }
                args
            }
            End::Branch(_, yes, no) => {
                self.branch(ssa, i, [yes.index(), no.index()], at);
                return;
            }
        };
        if let End::Jump(to, args) = end {
            // The target has already used the owners of the values it borrows.
            let params = ssa.blocks[to.index()].params().rev();
            for (p, &x) in params.zip(ssa.args(args).iter().rev()) {
                if !ssa.repr[p.index()].is_borrowed() {
                    self.use_value(ssa, x, at, true);
                    if !self.updates.is_empty() && owns(ssa, p) {
                        self.origins[p.index()].fresh = true;
                        self.moves.push((x, p));
                    }
                }
            }
        } else {
            self.give_all(ssa, at, args);
        }
    }

    fn branch(&mut self, ssa: &Ssa, i: usize, [yes, no]: [usize; 2], at: usize) {
        let [yes_small, no_small] = tested(ssa, i);
        self.arm(yes, no, no_small);
        self.arm(no, yes, yes_small);
        if !self.plan[i].header {
            // Nothing needs a tested number any more, as in `n > 0`.
            for (v, arm) in [(yes_small, 1), (no_small, 0)] {
                if counts(ssa, v) && !self.live.has(v) {
                    self.live.insert(v, u64::MAX);
                    self.first[arm].push(Inst::Effect(Host::Drop, v));
                }
            }
            self.sink(ssa, [yes, no], at);
        }
        let slot = self.plan[yes].slot;
        if slot == self.plan[no].slot {
            self.live.slot = slot;
        }
    }

    /// Let the other arm release what only this one needs, except `small`.
    fn arm(&mut self, arm: usize, other: usize, small: Val) {
        let start = self.saved.len();
        for i in self.plan[arm].live.range() {
            let (v, mask) = self.saved[i];
            self.live.insert(v, mask);
            if v != small
                && self.saved[self.plan[other].live.range()]
                    .binary_search_by_key(&v, |x| x.0)
                    .is_err()
            {
                self.saved.push((v, mask));
            }
        }
        self.plan[other].dead = Args::new(start..self.saved.len());
    }

    /// A loop keeps what it captures until the exit, even on iterations
    /// that pass a capture to a consuming use.
    fn repeated(&mut self, ssa: &Ssa, header: usize, last: usize, args: Args) {
        let End::Branch(_, _, done) = ssa.blocks[header].end else {
            unreachable!("a loop starts with its test")
        };
        self.plan[header].header = true;
        let first = wide(ssa.blocks[header].params.start);
        for i in self.plan[done.index()].live.range() {
            let (x, fields) = self.saved[i];
            if x.index() < first {
                self.live.insert(x, fields);
            }
        }
        let mut read = |x: Val| {
            let whole = Owner {
                value: x,
                fields: u64::MAX,
            };
            let Owner { value, fields } = self.loans.owner(x).unwrap_or(whole);
            if value.index() < first && counts(ssa, value) {
                self.live.insert(value, fields);
            }
        };
        ssa.inputs(header, last, &mut read);
        ssa.args(args).iter().copied().for_each(read);
    }

    fn effect(&mut self, at: usize, op: Host, v: Val) {
        self.edits.push((at, Inst::Effect(op, v)));
    }

    fn use_value(&mut self, ssa: &Ssa, v: Val, before: usize, takes: bool) -> bool {
        if let Some(owner) = self.loans.owner(v) {
            self.use_owner(ssa, owner, before, takes);
            if takes {
                self.effect(before, Host::Hold, v);
            }
            return false;
        }
        if !counts(ssa, v) {
            // A number that something else keeps alive needs a reference here.
            if takes && ssa.repr[v.index()].number() && !ssa.ranges[v.index()].small() {
                self.effect(before, Host::Hold, v);
            }
            return false;
        }
        if self.live.slot.is_some_and(|(x, _)| x == v) {
            self.live.slot = None;
        }
        let last = self.live.insert(v, u64::MAX) == 0;
        if takes && last {
            self.barrier = self.edits.len();
        } else if takes {
            self.origins[v.index()].shared = true;
            self.effect(before, Host::Hold, v);
        } else if last {
            self.effect(before + 1, Host::Drop, v);
        }
        last
    }

    /// Keep the owner of a borrowed value alive for a use of that value. Before
    /// something takes the value, it gets its own reference.
    fn use_owner(&mut self, ssa: &Ssa, owner: Owner, before: usize, takes: bool) {
        let Owner { value, fields } = owner;
        if !counts(ssa, value) {
            return;
        }
        if self.live.slot.is_some_and(|(x, _)| x == value) {
            self.live.slot = None;
        }
        if self.live.insert(value, fields) == 0 {
            self.effect(before + usize::from(!takes), Host::Drop, value);
        }
    }

    fn give_all(&mut self, ssa: &Ssa, j: usize, args: Args) {
        for &x in ssa.args(args).iter().rev() {
            self.use_value(ssa, x, j, true);
        }
    }

    // If only reads separate a projection from its release, borrow it
    // from the parent. If the parent dies here, release it there instead.
    fn borrow(&mut self, ssa: &Ssa, v: Val, op: Inst) -> bool {
        let Some((_, Inst::Effect(Host::Drop, x))) = self.edits[self.barrier..].last_mut() else {
            return false;
        };
        if *x != v {
            return false;
        }
        match op {
            Inst::Read(base, ..) | Inst::Field(base, _) if counts(ssa, base) => {
                let fields = match op {
                    Inst::Field(_, i) => 1u64.checked_shl(i).unwrap_or(u64::MAX),
                    _ => u64::MAX,
                };
                if self.live.insert(base, fields) == 0 {
                    *x = base;
                    return true;
                }
            }
            Inst::Global(_) | Inst::Literal(..) | Inst::Num(_) => (),
            _ => return false,
        }
        self.edits.pop();
        true
    }

    fn result(&mut self, ssa: &Ssa, v: Val, op: Inst, after: usize) -> bool {
        if !counts(ssa, v) {
            return false;
        }
        if self.live.remove(v) {
            return !self.borrow(ssa, v, op);
        }
        if !matches!(
            op,
            Inst::Field(..)
                | Inst::Read(..)
                | Inst::Global(_)
                | Inst::Literal(..)
                | Inst::Num(_)
                | Inst::Binary(..)
        ) {
            self.effect(after, Host::Drop, v);
        }
        false
    }

    // Move a field out of a private record when only its siblings remain
    // live. A shared record supplies a new reference instead. If nothing can
    // use up the field before the release of the record, that does it.
    fn field(&mut self, ssa: &mut Ssa, j: usize, base: Val, i: u32, used: bool) {
        if !counts(ssa, base) {
            if self.loans.owner(base).is_some() {
                self.use_value(ssa, base, j, false);
                if used {
                    self.effect(j + 1, Host::Hold, ssa.code[j].0);
                }
            }
            return;
        }
        let bit = 1u64.checked_shl(i).unwrap_or(u64::MAX);
        let live = self.live.insert(base, bit);
        if live == 0 {
            self.effect(j + 1, Host::Drop, base);
        }
        if !used {
            return;
        }
        let number = ssa.repr[ssa.code[j].0.index()].number();
        if live & bit != 0 {
            self.effect(j + 1, Host::Hold, ssa.code[j].0);
        } else if self.unpack(base, bit, number) {
        } else if number {
            self.effect(j + 1, Host::Hold, ssa.code[j].0);
        } else {
            ssa.code[j].1 = Inst::TakeField(base, u8::try_from(i).unwrap());
            self.barrier = self.edits.len();
        }
    }

    /// Let the release of a record hand over its fields in `bits`.
    fn unpack(&mut self, base: Val, bits: u64, number: bool) -> bool {
        let Some((_, last)) = self.edits[self.barrier..].last_mut() else {
            return false;
        };
        let Ok(bits) = u16::try_from(bits) else {
            return false;
        };
        let numbers = if number { bits } else { 0 };
        match last {
            Inst::Effect(Host::Drop, x) if *x == base => {
                *last = Inst::ReleaseRest(base, bits, numbers);
            }
            Inst::ReleaseRest(x, taken, all) if *x == base => {
                *taken |= bits;
                *all |= numbers;
            }
            _ => return false,
        }
        true
    }

    fn instruction(&mut self, ssa: &mut Ssa, j: usize, after: usize) {
        let (v, op) = ssa.code[j];
        let used = self.result(ssa, v, op, after);
        match op {
            Inst::Read(base, at, _)
                if used && self.live.slot == Some((base, at)) && owns(ssa, v) =>
            {
                ssa.code[j].1 = Inst::TakeItem(base, at);
                self.barrier = self.edits.len();
                self.use_value(ssa, base, j, false);
            }
            Inst::Field(base, i) => self.field(ssa, j, base, i, used),
            Inst::Read(base, ..) => {
                self.use_value(ssa, base, j, false);
                if used {
                    self.effect(after, Host::Hold, v);
                }
            }
            Inst::Store(to, _, x, _) | Inst::Replace(to, _, x, _) => {
                self.use_value(ssa, to, j, false);
                self.use_value(ssa, x, j, true);
            }
            Inst::Record(args) => self.give_all(ssa, j, args),
            Inst::Call(f, args) => self.call(ssa, j, after, f.index(), args),
            Inst::Host(op, args) => self.host(ssa, j, v, op, args),
            Inst::Length(x) | Inst::MoveItem(x, _) => {
                self.use_value(ssa, x, j, false);
            }
            Inst::Binary(Bin::To, a, _) if same_number(ssa, v, a) => {
                self.use_value(ssa, a, j, used);
            }
            Inst::Binary(_, a, b) => {
                self.use_value(ssa, a, j, false);
                self.use_value(ssa, b, j, false);
            }
            _ => {}
        }
    }

    fn host(&mut self, ssa: &Ssa, j: usize, v: Val, op: Host, args: Args) {
        match (op, ssa.args(args)) {
            (Host::SetWord, &[list, at, value]) => {
                self.use_value(ssa, at, j, false);
                self.use_value(ssa, value, j, true);
                if self.use_value(ssa, list, j, true) && pointers(ssa, v) {
                    self.live.slot = Some((list, at));
                }
            }
            (
                Host::Cons
                | Host::Swap
                | Host::Append
                | Host::Suffix
                | Host::Sublist
                | Host::Private
                | Host::Concat
                | Host::SystemRead,
                &[list, ref rest @ ..],
            ) => {
                for &x in rest {
                    self.use_value(ssa, x, j, false);
                }
                if op == Host::Private && pointers(ssa, v) {
                    self.effect(j + 1, Host::Manage, v);
                }
                self.use_value(ssa, list, j, true);
            }
            (Host::Leave, &[_, value]) => {
                self.use_value(ssa, value, j, true);
            }
            (_, args) => {
                for &x in args {
                    self.use_value(ssa, x, j, false);
                }
                if matches!(op, Host::Array | Host::SplitText | Host::Arguments) && pointers(ssa, v)
                {
                    self.effect(j + 1, Host::Manage, v);
                }
            }
        }
    }

    fn rebuild(&mut self, ssa: &mut Ssa) {
        for (i, plan) in self.plan.iter().enumerate() {
            if plan.start == self.edits.len()
                && plan.dead.is_empty()
                && plan.unused.is_empty()
                && plan.sunk.is_empty()
            {
                continue;
            }
            let start = ssa.code.len();
            for &inst in &self.sunk[plan.sunk.range()] {
                ssa.code.push((Val::NONE, inst));
            }
            for k in plan.dead.range().chain(plan.unused.range()) {
                let x = self.saved[k].0;
                if x != Val::NONE {
                    ssa.code.push((Val::NONE, Inst::Effect(Host::Drop, x)));
                }
            }
            let block = &mut ssa.blocks[i];
            let mut from = block.range().start;
            for (at, inst) in self.edits.drain(plan.start..).rev() {
                ssa.code.extend_from_within(from..at);
                ssa.code.push((Val::NONE, inst));
                from = at;
            }
            ssa.code.extend_from_within(from..block.range().end);
            block.code = narrow(start)..narrow(ssa.code.len());
        }
        fits(ssa.code.len());
    }
}
