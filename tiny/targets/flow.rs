//! Emit blocks from last to first. Each target provides its own branches,
//! stack frame and register moves.
use super::{
    ARGS, Code, DOUBLES, FRAMED, Homes, Insts, LESS, Loc, Mask, REGS, RESULTS, SPARE, WORDS,
    argument,
};
use crate::runtime::{Callee, Op};
use faun_tiny::ssa::{Bin, BlockId, End, Host, Inst, Ssa, Val};

/// A loop, from its last block until its header is written.
pub(super) struct Loop {
    header: usize,
    body: usize,
    /// The jump back to its body.
    back: usize,
    /// Where its parameters start in `Code::arrivals`.
    arrivals: usize,
}

impl Code {
    /// An unfinished function can change any register.
    pub(super) fn changes(&self, target: Callee) -> Mask {
        if let Some(id) = target.routine() {
            return self.helpers[id].changes;
        }
        self.functions
            .get(target.0)
            .map_or(WORDS | DOUBLES, |&(_, changed)| changed)
    }

    /// The registers that an instruction changes if it's a call, including those
    /// of its arguments.
    fn across(&self, f: &Ssa, homes: &Homes, inst: Inst) -> Mask {
        let (callee, args) = match inst {
            Inst::Call(to, args) => (Callee(to.index()), f.args(args).len()),
            // The last three only call after the function.
            Inst::Host(
                Host::Floor
                | Host::RotateRight
                | Host::Frame
                | Host::Enter
                | Host::Leave
                | Host::Append
                | Host::SetWord
                | Host::Private,
                _,
            ) => return 0,
            Inst::Effect(_, x) if homes.ty(x).number() => return 0,
            Inst::Host(routine, args) => (routine.into(), f.args(args).len()),
            Inst::Effect(routine, _) => (routine.into(), 1),
            Inst::ReleaseRest(..) => (Host::ReleaseRest.into(), 2),
            Inst::TakeField(..) | Inst::TakeItem(..) => (Host::TakeItem.into(), 2),
            Inst::Record(_) => (Host::Record.into(), 2),
            Inst::Binary(op, _, b) => {
                return Self::fixed(Op::Binary(op), matches!(homes.loc(b), Loc::Num(_)));
            }
            _ => return 0,
        };
        let arguments = REGS[..args.min(ARGS)].iter().fold(0, |all, r| all | 1 << r);
        self.changes(callee) | arguments
    }

    /// Write a function. Give up and return false if it turns out to need a frame.
    pub(super) fn body(&mut self, f: &Ssa) -> bool {
        let mut homes = std::mem::take(&mut self.homes);
        homes.begin(f, |homes, inst| self.across(f, homes, inst));
        self.homes = homes;
        self.frame |= FRAMED && f.repr.len() > REGS.len() && self.homes.calls();
        self.labels.resize(f.blocks.len(), 0);
        self.needs.resize(f.blocks.len(), 0);
        for (index, block) in f.blocks.iter().enumerate().rev() {
            if index > 0 && self.skips(f, index) {
                self.labels[index] = self.position();
                if let End::Jump(to, _) = block.end {
                    self.needs[index] = self.needs[destination(f, to).index()];
                }
                continue;
            }
            self.block(f, index);
            if self.homes.frame != 0 && !self.frame {
                return false;
            }
            if self.loops.last().is_some_and(|l| l.body == index) {
                self.enter(f);
            }
            // Nothing needs a register above the entry block.
            if index > 0 {
                for p in block.params() {
                    self.homes.release(self.homes.loc(p));
                }
            }
            if let Some(l) = self.loops.pop_if(|l| l.header == index) {
                self.arrivals.truncate(l.arrivals);
            }
            self.labels[index] = self.position();
            self.needs[index] = self.homes.live;
        }
        for (i, p) in f.blocks[0].params().enumerate() {
            self.queue(self.homes.loc(p), argument(i, self.homes.double(p)));
        }
        self.shuffle();
        if self.frame {
            self.prologue();
        }
        true
    }

    /// The length of everything that writing a function adds to.
    pub(super) const fn mark(&self) -> [usize; 4] {
        [
            self.position(),
            self.calls.len(),
            self.data.len(),
            self.literals.len(),
        ]
    }

    pub(super) fn rewind(&mut self, [position, calls, data, literals]: [usize; 4]) {
        self.out.truncate(position);
        self.calls.truncate(calls);
        self.data.truncate(data);
        self.literals.truncate(literals);
        self.slow.clear();
        self.loops.clear();
        self.arrivals.clear();
        self.takes = 0;
        self.paired = false;
    }

    /// Whether jumps skip a block, because it only forwards its values.
    fn skips(&self, f: &Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        f.forwards(block)
            && match block.end {
                // Only a branch can go to a block without parameters. The code
                // that follows then has to be what the block jumps to.
                End::Jump(to, _) => {
                    to.index() > index
                        && (!block.params.is_empty() || self.falls_through(destination(f, to)))
                }
                _ => true,
            }
    }

    // Emit the terminator first. A branch can consume a comparison, and
    // a return can consume a call. Emit the instructions that remain.
    fn block(&mut self, f: &Ssa, index: usize) {
        let block = &f.blocks[index];
        let code = &f.code[block.range()];
        self.homes.live = match block.end {
            End::Return(_) => 0,
            End::Branch(_, yes, no) => {
                self.needs[yes.index()] | self.needs[destination(f, no).index()]
            }
            End::Jump(to, _) if to.index() < index => match f.blocks[to.index()].end {
                End::Branch(_, _, exit) => self.needs[destination(f, exit).index()],
                _ => unreachable!("expected a counted loop"),
            },
            End::Jump(to, _) => self.needs[destination(f, to).index()],
        };
        let code = match block.end {
            End::Return(args) => self.leave(f, block.range().start, code, f.args(args)),
            End::Branch(test, yes, no) => self.branch(index, code, test, yes, destination(f, no)),
            End::Jump(to, args) => {
                let to = destination(f, to);
                let target = &f.blocks[to.index()];
                if matches!(target.end, End::Return(_)) && f.forwards(target) {
                    self.leave(f, block.range().start, code, f.args(args))
                } else {
                    self.edge(f, index, to, f.args(args));
                    code
                }
            }
        };
        for i in (0..code.len()).rev() {
            self.homes.reach(block.range().start + i);
            self.instruction(f, code, i);
        }
    }

    fn branch<'a>(
        &mut self,
        index: usize,
        code: Insts<'a>,
        test: Val,
        yes: BlockId,
        no: BlockId,
    ) -> Insts<'a> {
        let here = self.position();
        if [yes, no].iter().all(|to| self.labels[to.index()] == here) {
            return code; // Both ways lead to the code that follows.
        }
        if yes.index() != index + 1 {
            self.jump(None, self.labels[yes.index()]);
        }
        // Use the flags directly when nothing else needs the result.
        if let Some((&(v, Inst::Binary(op, a, b)), before)) = code.split_last()
            && v == test
            && self.homes.loc(v) == Loc::None
            && let Some(cc) = self.condition(op, a, b)
        {
            self.jump(Some(cc ^ 1), self.labels[no.index()]);
            if let Some(before) = self.compare_in_place(before, a, b) {
                return before;
            }
            self.homes.read(a, 0);
            self.homes.read(b, 0);
            self.compare(a, b);
            return before;
        }
        self.jump_if_zero(test, self.labels[no.index()]);
        code
    }

    /// Whether the code written last, which runs next, belongs to a block.
    fn falls_through(&self, to: BlockId) -> bool {
        self.labels[to.index()] == self.position()
    }

    fn edge(&mut self, f: &Ssa, index: usize, to: BlockId, values: &[Val]) {
        let target = &f.blocks[to.index()];
        if to.index() < index {
            return self.repeat(f, index, to.index(), values);
        }
        if !self.falls_through(to) {
            self.jump(None, self.labels[to.index()]);
        }
        for (p, &v) in target.params().zip(values) {
            let to = self.homes.loc(p);
            if to != Loc::None {
                let from = self.homes.read(v, to.register().unwrap_or(0));
                self.queue(to, from);
            }
        }
        self.shuffle();
    }

    // End a loop by testing for its next step. The exit follows this block.
    fn repeat(&mut self, f: &Ssa, index: usize, header: usize, values: &[Val]) {
        let target = &f.blocks[header];
        let (&[(_, Inst::Binary(Bin::Lt, count, bound))], End::Branch(_, body, _)) =
            (&f.code[target.range()], target.end)
        else {
            unreachable!("expected a counted loop");
        };
        let first = target.params().next().unwrap();
        let used = self.loop_inputs(f, header, index, first);
        let arrivals = self.arrivals.len();
        arrive(&mut self.homes, first, values, used, &mut self.arrivals);
        let back = self.back(Some(LESS));
        self.loops.push(Loop {
            header,
            body: body.index(),
            back,
            arrivals,
        });
        let [count, bound] = [count, bound].map(|v| {
            if v < first {
                self.homes.loc(v)
            } else {
                self.arrivals[arrivals + v.index() - first.index()]
            }
        });
        self.compare_words(count, bound);
        for (i, &v) in values.iter().enumerate() {
            self.queue(self.arrivals[arrivals + i], self.homes.loc(v));
        }
        self.shuffle();
    }

    fn loop_inputs(&mut self, f: &Ssa, header: usize, index: usize, first: Val) -> u32 {
        let params = f.blocks[header].params.len();
        // Values from outside need the same register in the whole loop.
        // Parameters that nothing reads need none.
        let mut used = 0_u32;
        let homes = &mut self.homes;
        f.inputs(header, index, |v| {
            match v.index().checked_sub(first.index()) {
                None => homes.outside(v, SPARE),
                Some(p) if p < params => used |= 1 << p.min(31),
                Some(_) => {}
            }
        });
        used
    }

    // At the top of a loop's body, move its parameters from where they arrive.
    fn enter(&mut self, f: &Ssa) {
        let l = self.loops.last().unwrap();
        let (header, back, start) = (l.header, l.back, l.arrivals);
        for (i, p) in (start..).zip(f.blocks[header].params()) {
            let home = self.homes.loc(p);
            self.homes.release(home);
            self.queue(home, self.arrivals[i]);
        }
        for (i, p) in (start..).zip(f.blocks[header].params()) {
            self.homes.occupy(self.arrivals[i]);
            self.homes.set(p, self.arrivals[i]);
        }
        self.shuffle();
        self.patch(back, self.position());
    }
}

// Choose where jumps back put the parameters from `first`, if they're used.
fn arrive(homes: &mut Homes, first: Val, values: &[Val], mut used: u32, arrivals: &mut Vec<Loc>) {
    let start = arrivals.len();
    let reads = |homes: &Homes, used: u32, i: usize| {
        used >> i.min(31) & 1 != 0 || homes.loc(first + i) != Loc::None
    };
    // In `(a, b) -> (n, a)`, using `b` also uses `a`, one step earlier.
    loop {
        let before = used;
        for (i, &v) in values.iter().enumerate() {
            let from = v.index().wrapping_sub(first.index());
            if from < values.len() && reads(homes, used, i) {
                used |= 1 << from.min(31);
            }
        }
        if used == before {
            break;
        }
    }
    for (i, &v) in values.iter().enumerate() {
        let p = first + i;
        let to = if reads(homes, used, i) {
            homes.arrive(p, v, v >= first + values.len(), &arrivals[start..])
        } else {
            Loc::None
        };
        arrivals.push(to);
    }
}

// Follow joins that only forward their values.
fn destination(f: &Ssa, mut target: BlockId) -> BlockId {
    loop {
        let block = &f.blocks[target.index()];
        match block.end {
            End::Jump(next, _) if next > target && f.forwards(block) => target = next,
            _ => return target,
        }
    }
}

impl Code {
    /// Add a copy to those that `shuffle` carries out together.
    #[inline]
    pub(crate) fn queue(&mut self, to: Loc, from: Loc) {
        if to != from && to != Loc::None {
            self.moves.push((to, from));
        }
    }

    /// Carry out the queued copies as if they all happened at once.
    #[inline]
    pub(crate) fn shuffle(&mut self) {
        while !self.moves.is_empty() {
            // We emit backwards, so first write the move that must run
            // last. Its source cannot be overwritten by any earlier move.
            let ready = self
                .moves
                .iter()
                .position(|&(_, src)| self.moves.iter().all(|&(dst, _)| dst != src));
            if let Some(i) = ready {
                let (to, from) = self.moves.swap_remove(i);
                self.copy(to, from);
            } else {
                // Every source is the target of another move. Following them
                // back leaves any side branch and ends up on a cycle.
                let source = |i: usize| {
                    let from = self.moves[i].1;
                    self.moves.iter().position(|m| m.0 == from).unwrap()
                };
                let i = (0..self.moves.len()).fold(0, |i, _| source(i));
                // Break the cycle by sending one result through the second result register.
                let to = std::mem::replace(&mut self.moves[i].0, RESULTS[1]);
                self.copy(to, RESULTS[1]);
            }
        }
    }
}
