//! Place reference counts on physical records and buffers. A consuming use
//! takes the last reference. A read keeps its owner through the instruction.

use crate::{
    Emitter,
    check::{BYTES, EMPTY, RECORD, ROWS, TEXT, TEXTS, Ty, payload},
    front::loops::item,
    ssa::{Args, End, FunId, Host, Inst, Repr, Ssa, Val, fits, narrow, wide},
};

fn managed(t: Ty) -> bool {
    matches!(
        payload(t).unwrap_or(t),
        EMPTY | TEXT | TEXTS | RECORD..=ROWS
    )
}

fn counts(ssa: &Ssa, v: Val) -> bool {
    v != Val::NONE && counted(ssa.repr[v.index()])
}

fn counted(repr: Repr) -> bool {
    !repr.is_borrowed() && managed(repr.ty())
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

fn pointers(ssa: &Ssa, v: Val) -> bool {
    let t = ssa.repr[v.index()].ty();
    item(payload(t).unwrap_or(t)).is_some_and(managed)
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
    dead: Args,
    unused: Args,
}

/// Scratch storage for one function. The two arms of a branch each have
/// exactly one predecessor, so a release on an edge goes at the arm's start.
#[derive(Default)]
pub(crate) struct Program {
    borrowed: Vec<Option<u64>>,
    live: Live,
    saved: Vec<(Val, u64)>,
    edits: Vec<(usize, Val, Inst)>,
    plan: Vec<Plan>,
    barrier: usize,
}

impl Program {
    pub(crate) fn add(&mut self, id: usize, ssa: &mut Ssa, emitter: &mut dyn Emitter) {
        if ssa.repr.iter().copied().any(counted) && !self.reader(id, ssa) {
            self.plan.clear();
            self.plan.resize_with(ssa.blocks.len(), Plan::default);
            self.saved.clear();
            for i in (0..ssa.blocks.len()).rev() {
                self.block(ssa, i);
            }
            self.rebuild(ssa);
        }
        emitter.function(FunId::new(id), ssa);
    }

    fn mask(&mut self, id: usize) -> &mut Option<u64> {
        if self.borrowed.len() <= id {
            self.borrowed.resize(id + 1, None);
        }
        &mut self.borrowed[id]
    }

    // A caller that already transferred its arguments fixes the convention.
    fn reader(&mut self, id: usize, ssa: &mut Ssa) -> bool {
        if self.mask(id).is_some() || ssa.arity() > 64 {
            return false;
        }
        let (reader, mut mask) = self.reads(id, ssa);
        if reader {
            mask = u64::MAX;
        } else {
            // In grow(a, a), a read of the first list can finish before the
            // second grows. Borrowing the first would force a copy each time.
            let mut owned = 0;
            for p in ssa.blocks[0].params() {
                if mask & p.bit() == 0 && counts(ssa, p) {
                    owned |= family(ssa.repr[p.index()]);
                }
            }
            for p in ssa.blocks[0].params() {
                if mask & p.bit() != 0 && counts(ssa, p) {
                    let slot = &mut ssa.repr[p.index()];
                    if owned & family(*slot) != 0 {
                        mask &= !p.bit();
                    } else {
                        *slot = slot.borrowed();
                    }
                }
            }
        }
        self.borrowed[id] = Some(mask);
        reader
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
                    reader &= !matches!(block.end, End::Return(_)) || !counts(ssa, x);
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
                        reader &= recurse || !counts(ssa, v);
                        for (i, &x) in ssa.args(a).iter().enumerate() {
                            let p = Val::new(i);
                            if recurse && p != x {
                                mask &= !(x.bit() | p.bit());
                            } else if !recurse && known & p.bit() == 0 {
                                mask &= !x.bit();
                                reader &= !counts(ssa, x);
                            }
                        }
                    }
                    Inst::Field(x, _) | Inst::Read(x, _) if counts(ssa, v) => mask &= !x.bit(),
                    Inst::Second | Inst::Third => reader &= !counts(ssa, v),
                    Inst::Host(..) if !counts(ssa, v) => (),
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

    fn call(&mut self, ssa: &mut Ssa, j: usize, after: usize, id: usize, args: Args) {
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
            // A cached length refers to the old list.
            if let (_, Inst::Length(x)) = ssa.code[j]
                && let [
                    ..,
                    (_, Inst::Host(Host::Append | Host::Swap | Host::SetWord, a)),
                ] = ssa.code[start..j]
                && ssa.args(a)[0] == x
            {
                ssa.code.swap(j - 1, j);
            }
            self.instruction(ssa, j, after);
            if !matches!(ssa.code[j].1, Inst::Second | Inst::Third) {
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

    fn after(&mut self, ssa: &mut Ssa, i: usize, end: End, at: usize) {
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
                let a = &self.saved[self.plan[yes.index()].live.range()];
                let b = &self.saved[self.plan[no.index()].live.range()];
                if a == b {
                    self.live.values.extend_from_slice(a);
                } else {
                    self.arm(yes.index(), no.index());
                    self.arm(no.index(), yes.index());
                }
                let slot = self.plan[yes.index()].slot;
                if slot == self.plan[no.index()].slot {
                    self.live.slot = slot;
                }
                return;
            }
        };
        self.give_all(ssa, at, args);
    }

    fn arm(&mut self, arm: usize, other: usize) {
        let start = self.saved.len();
        for i in self.plan[arm].live.range() {
            let (v, mask) = self.saved[i];
            self.live.insert(v, mask);
            if self.saved[self.plan[other].live.range()]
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
        let first = wide(ssa.blocks[header].params.start);
        let mut read = |x: Val| {
            if x.index() < first && counts(ssa, x) {
                self.live.insert(x, u64::MAX);
            }
        };
        for i in self.plan[done.index()].live.range() {
            read(self.saved[i].0);
        }
        ssa.inputs(header, last, &mut read);
        ssa.args(args).iter().copied().for_each(read);
    }

    fn effect(&mut self, ssa: &mut Ssa, at: usize, op: Host, v: Val) {
        let args = ssa.arguments([v]);
        self.edits.push((at, Val::NONE, Inst::Host(op, args)));
    }

    fn use_value(&mut self, ssa: &mut Ssa, v: Val, before: usize, takes: bool) -> bool {
        if !counts(ssa, v) {
            return false;
        }
        if self.live.slot.is_some_and(|(x, _)| x == v) {
            self.live.slot = None;
        }
        let last = self.live.insert(v, u64::MAX) == 0;
        if takes && last {
            self.barrier = self.edits.len();
        } else if takes {
            self.effect(ssa, before, Host::Hold, v);
        } else if last {
            self.effect(ssa, before + 1, Host::Drop, v);
        }
        last
    }

    fn give_all(&mut self, ssa: &mut Ssa, j: usize, args: Args) {
        for i in args.range().rev() {
            self.use_value(ssa, ssa.operands[i], j, true);
        }
    }

    // If only reads separate a projection from its release, borrow it
    // from the parent. If the parent dies here, release it there instead.
    fn borrow(&mut self, ssa: &mut Ssa, v: Val, op: Inst) -> bool {
        let Some(&(_, _, Inst::Host(Host::Drop, a))) = self.edits[self.barrier..].last() else {
            return false;
        };
        let at = a.range().start;
        if ssa.operands[at] != v {
            return false;
        }
        match op {
            Inst::Read(base, _) | Inst::Field(base, _) if counts(ssa, base) => {
                if self.live.insert(base, u64::MAX) == 0 {
                    ssa.operands[at] = base;
                    return true;
                }
            }
            Inst::Global(_) | Inst::Literal(..) | Inst::Num(_) => (),
            _ => return false,
        }
        self.edits.pop();
        true
    }

    fn result(&mut self, ssa: &mut Ssa, v: Val, op: Inst, after: usize) -> bool {
        if !counts(ssa, v) {
            return false;
        }
        if self.live.remove(v) {
            return !self.borrow(ssa, v, op);
        }
        if !matches!(
            op,
            Inst::Field(..) | Inst::Read(..) | Inst::Global(_) | Inst::Literal(..) | Inst::Num(_)
        ) {
            self.effect(ssa, after, Host::Drop, v);
        }
        false
    }

    // Move a field out of a private record when only its siblings remain
    // live. A shared record supplies a new reference instead.
    fn field(&mut self, ssa: &mut Ssa, j: usize, base: Val, i: u32, used: bool) {
        if !counts(ssa, base) {
            return;
        }
        let bit = 1u64.checked_shl(i).unwrap_or(u64::MAX);
        let live = self.live.insert(base, bit);
        if live == 0 {
            self.effect(ssa, j + 1, Host::Drop, base);
        }
        if !used {
            return;
        }
        if live != 0 && live & bit == 0 {
            let index = Val::new(ssa.repr.len());
            ssa.repr.push(Repr::WORD);
            self.edits.push((j, index, Inst::Num(i64::from(i))));
            let args = ssa.arguments([base, index]);
            ssa.code[j].1 = Inst::Host(Host::TakeItem, args);
        } else {
            self.effect(ssa, j + 1, Host::Hold, ssa.code[j].0);
        }
    }

    fn instruction(&mut self, ssa: &mut Ssa, j: usize, after: usize) {
        let (v, op) = ssa.code[j];
        let used = self.result(ssa, v, op, after);
        match op {
            Inst::Read(base, at) if used && self.live.slot == Some((base, at)) => {
                let args = ssa.arguments([base, at]);
                ssa.code[j].1 = Inst::Host(Host::TakeItem, args);
                self.barrier = self.edits.len();
                self.use_value(ssa, base, j, false);
            }
            Inst::Field(base, i) => self.field(ssa, j, base, i, used),
            Inst::Read(base, _) => {
                self.use_value(ssa, base, j, false);
                if used {
                    self.effect(ssa, after, Host::Hold, v);
                }
            }
            Inst::Global(_) if used => self.effect(ssa, after, Host::Hold, v),
            Inst::Store(to, _, x) => {
                self.use_value(ssa, to, j, false);
                self.use_value(ssa, x, j, true);
            }
            Inst::Record(args, mask) => {
                ssa.literals[wide(mask)] = ssa
                    .args(args)
                    .iter()
                    .rev()
                    .fold(0, |m, &x| (m << 1) | i64::from(counts(ssa, x)));
                self.give_all(ssa, j, args);
            }
            Inst::Call(f, args) => self.call(ssa, j, after, f.index(), args),
            Inst::Host(op, args) => self.host(ssa, j, v, op, args),
            Inst::Length(x) => {
                self.use_value(ssa, x, j, false);
            }
            Inst::Binary(_, a, b) => {
                self.use_value(ssa, a, j, false);
                self.use_value(ssa, b, j, false);
            }
            _ => {}
        }
    }

    fn update(&mut self, ssa: &mut Ssa, j: usize, v: Val, op: Host, args: Args) {
        let a = ssa.args(args);
        let (list, at, mode) = (a[0], a[1], a[a.len() - 1]);
        let n = i64::from(pointers(ssa, v)) * 2;
        let flag = ssa.code[..j]
            .iter_mut()
            .rev()
            .find(|c| c.0 == mode)
            .unwrap();
        flag.1 = Inst::Num(n);
        if op != Host::Swap {
            let value = ssa.args(args)[args.len() - 2];
            self.use_value(ssa, value, j, true);
        }
        let consumed = self.use_value(ssa, list, j, true);
        if op == Host::SetWord && n != 0 && consumed {
            self.live.slot = Some((list, at));
        }
    }

    fn host(&mut self, ssa: &mut Ssa, j: usize, v: Val, op: Host, args: Args) {
        match op {
            Host::SetWord | Host::Swap | Host::Append => {
                self.update(ssa, j, v, op, args);
                return;
            }
            Host::Suffix | Host::Sublist => return self.give_all(ssa, j, args),
            Host::Concat if !pointers(ssa, v) => {
                let [a, b] = *ssa.args(args) else {
                    unreachable!()
                };
                self.use_value(ssa, b, j, false);
                self.use_value(ssa, a, j, true);
                ssa.code[j].1 = Inst::Host(Host::Extend, args);
                return;
            }
            _ => {}
        }
        for i in args.range() {
            self.use_value(ssa, ssa.operands[i], j, false);
        }
        if pointers(ssa, v) {
            let mark = match op {
                Host::Array | Host::SplitText => Host::Manage,
                _ => Host::ShareItems,
            };
            self.effect(ssa, j + 1, mark, v);
        }
    }

    fn rebuild(&mut self, ssa: &mut Ssa) {
        for (i, plan) in self.plan.iter().enumerate() {
            if plan.start == self.edits.len() && plan.dead.is_empty() && plan.unused.is_empty() {
                continue;
            }
            let start = ssa.code.len();
            for k in plan.dead.range().chain(plan.unused.range()) {
                let x = self.saved[k].0;
                let args = ssa.arguments([x]);
                ssa.code.push((Val::NONE, Inst::Host(Host::Drop, args)));
            }
            let block = &mut ssa.blocks[i];
            let mut from = block.range().start;
            for (at, value, inst) in self.edits.drain(plan.start..).rev() {
                ssa.code.extend_from_within(from..at);
                ssa.code.push((value, inst));
                from = at;
            }
            ssa.code.extend_from_within(from..block.range().end);
            block.code = narrow(start)..narrow(ssa.code.len());
        }
        fits(ssa.operands.len());
        fits(ssa.code.len());
    }
}
