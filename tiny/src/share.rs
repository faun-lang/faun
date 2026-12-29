//! Place reference counts on physical records and buffers. A consuming use
//! takes the last reference. A read keeps its owner through the instruction.

use crate::{
    Emitter,
    check::{EMPTY, RECORD, ROWS, TEXT, TEXTS, Ty, payload},
    front::loops::item,
    ssa::{Args, End, FunId, Host, Inst, Ssa, Val, fits, narrow, wide},
};

fn managed(t: Ty) -> bool {
    matches!(
        payload(t).unwrap_or(t),
        EMPTY | TEXT | TEXTS | RECORD..=ROWS
    )
}

fn counts(ssa: &Ssa, v: Val) -> bool {
    v != Val::NONE && managed(ssa.repr[v.index()].ty())
}

fn pointers(ssa: &Ssa, v: Val) -> bool {
    let t = ssa.repr[v.index()].ty();
    item(payload(t).unwrap_or(t)).is_some_and(managed)
}

/// A set of live owners and the slot the next write will replace.
#[derive(Default)]
struct Live {
    values: Vec<Val>,
    slot: Option<(Val, Val)>,
}

impl Live {
    fn insert(&mut self, v: Val) -> bool {
        if let Err(i) = self.values.binary_search(&v) {
            self.values.insert(i, v);
            return true;
        }
        false
    }

    fn remove(&mut self, v: Val) -> bool {
        if let Ok(i) = self.values.binary_search(&v) {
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
}

/// Scratch storage for one function. The two arms of a branch each have
/// exactly one predecessor, so a release on an edge goes at the arm's start.
#[derive(Default)]
pub(crate) struct Program {
    live: Live,
    saved: Vec<Val>,
    edits: Vec<(usize, Inst)>,
    plan: Vec<Plan>,
}

impl Program {
    pub(crate) fn add(&mut self, id: usize, ssa: &mut Ssa, emitter: &mut dyn Emitter) {
        if ssa.repr.iter().any(|r| managed(r.ty())) {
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

    fn block(&mut self, ssa: &mut Ssa, i: usize) {
        self.plan[i].start = self.edits.len();
        let block = ssa.blocks[i].clone();
        let start = block.range().start;
        let end = wide(block.code.end);
        self.after(ssa, i, block.end, end);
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
        for p in block.params() {
            if counts(ssa, p) && !self.live.remove(p) {
                self.effect(ssa, start, Host::Drop, p);
            }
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
                self.arm(yes.index(), no.index());
                self.arm(no.index(), yes.index());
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
            let v = self.saved[i];
            self.live.insert(v);
            if self.saved[self.plan[other].live.range()]
                .binary_search(&v)
                .is_err()
            {
                self.saved.push(v);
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
                self.live.insert(x);
            }
        };
        for i in self.plan[done.index()].live.range() {
            read(self.saved[i]);
        }
        ssa.inputs(header, last, &mut read);
        ssa.args(args).iter().copied().for_each(read);
    }

    fn effect(&mut self, ssa: &mut Ssa, at: usize, op: Host, v: Val) {
        let args = ssa.arguments([v]);
        self.edits.push((at, Inst::Host(op, args)));
    }

    fn use_value(&mut self, ssa: &mut Ssa, v: Val, before: usize, takes: bool) -> bool {
        if !counts(ssa, v) {
            return false;
        }
        if self.live.slot.is_some_and(|(x, _)| x == v) {
            self.live.slot = None;
        }
        let last = self.live.insert(v);
        if takes && !last {
            self.effect(ssa, before, Host::Hold, v);
        } else if !takes && last {
            self.effect(ssa, before + 1, Host::Drop, v);
        }
        last
    }

    fn give_all(&mut self, ssa: &mut Ssa, j: usize, args: Args) {
        for i in args.range().rev() {
            self.use_value(ssa, ssa.operands[i], j, true);
        }
    }

    fn instruction(&mut self, ssa: &mut Ssa, j: usize, after: usize) {
        let (v, op) = ssa.code[j];
        let used = counts(ssa, v) && self.live.remove(v);
        if counts(ssa, v)
            && !used
            && !matches!(
                op,
                Inst::Field(..)
                    | Inst::Read(..)
                    | Inst::Global(_)
                    | Inst::Literal(..)
                    | Inst::Num(_)
            )
        {
            self.effect(ssa, after, Host::Drop, v);
        }
        match op {
            Inst::Read(base, at) if used && self.live.slot == Some((base, at)) => {
                let args = ssa.arguments([base, at]);
                ssa.code[j].1 = Inst::Host(Host::TakeItem, args);
                self.use_value(ssa, base, j, false);
            }
            Inst::Field(base, _) | Inst::Read(base, _) => {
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
            Inst::Call(_, args) => self.give_all(ssa, j, args),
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

    fn host(&mut self, ssa: &mut Ssa, j: usize, v: Val, op: Host, args: Args) {
        match op {
            Host::SetWord | Host::Swap | Host::Append => {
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
                let last = self.use_value(ssa, list, j, true);
                if op == Host::SetWord && n != 0 && last {
                    self.live.slot = Some((list, at));
                }
                return;
            }
            Host::Suffix => return self.give_all(ssa, j, args),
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
            if plan.start == self.edits.len() && plan.dead.is_empty() {
                continue;
            }
            let start = ssa.code.len();
            for &x in &self.saved[plan.dead.range()] {
                let args = ssa.arguments([x]);
                ssa.code.push((Val::NONE, Inst::Host(Host::Drop, args)));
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
        fits(ssa.operands.len());
        fits(ssa.code.len());
    }
}
