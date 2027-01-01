//! Emit blocks from last to first. Each target provides its own branches,
//! stack frame and register moves.
use super::{
    ARGS, Code, DOUBLES, FRAMED, Homes, Insts, LESS, Loc, Mask, REGS, RESULTS, WORDS, argument,
};
use crate::runtime::{Callee, Op};
use faun_tiny::ssa::{Bin, BlockId, End, Host, Inst, Repr, Ssa, Val, narrow, wide};

/// A loop, from its last block until its header is written.
pub(super) struct Loop {
    header: usize,
    body: usize,
    /// The jump back to its body.
    back: usize,
    /// Where its parameters start in `Code::arrivals`.
    arrivals: usize,
}

/// Code for an index past the end of a list, after the function.
pub(super) struct Miss {
    /// The jump to it.
    pub(super) test: usize,
    pub(super) end: usize,
    pub(super) to: Loc,
    pub(super) from: Loc,
}

/// The label of a block that is a `Miss` or an arm of a `Choice`.
pub(super) const AWAY: usize = usize::MAX;

impl Code {
    /// An unfinished function can change any register.
    pub(super) fn changes(&self, target: Callee) -> Mask {
        if let Some(id) = target.routine() {
            return self.helpers[id].changes;
        }
        self.functions
            .get(target.0)
            .map_or(WORDS | DOUBLES, |&(_, changed, _)| changed)
    }

    /// The registers that an instruction changes if it's a call, including those
    /// of its arguments.
    fn across(&self, f: &Ssa, homes: &Homes, inst: Inst) -> Mask {
        let (callee, args) = match inst {
            Inst::Call(to, args) => (Callee(to.index()), f.args(args).len()),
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
            Inst::Host(routine, args) => (routine.into(), f.args(args).len()),
            Inst::Binary(op, _, b) => {
                return Self::fixed(Op::Binary(op), matches!(homes.loc(b), Loc::Num(_)));
            }
            _ => return 0,
        };
        let registers = match self.functions.get(callee.0) {
            Some((_, _, Some(rs))) if rs[0] != 0 => &rs[..],
            _ => &REGS[..ARGS],
        };
        let arguments = registers.iter().take(args).fold(0, |all, r| all | 1 << r);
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
            if self.chooses(f, index) {
                continue;
            }
            // Even an empty loop entrance needs the jump back to it patched.
            if index > 0
                && self.loops.last().is_none_or(|l| l.body != index)
                && (self.passes(f, index) || self.misses(f, index))
            {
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
                    self.homes.finish(p);
                }
            }
            if let Some(l) = self.loops.pop_if(|l| l.header == index) {
                self.arrivals.truncate(l.arrivals);
            }
            self.labels[index] = self.position();
            self.needs[index] = self.homes.live;
        }
        self.entry(f);
        true
    }

    fn entry(&mut self, f: &Ssa) {
        if let Some(registers) = self.incoming(f) {
            self.functions[self.caller].2 = Some(registers);
        } else {
            for (i, p) in f.blocks[0].params().enumerate() {
                self.queue(self.homes.loc(p), argument(i, self.homes.double(p)));
            }
            self.shuffle();
        }
        // Tail calls to this function keep its frame. Their jumps follow
        // the block labels and land just before the argument moves.
        while self.labels.len() > f.blocks.len() {
            let back = self.labels.pop().unwrap();
            self.patch(back, self.position());
        }
        if self.frame {
            self.prologue();
        }
    }

    /// Ask callers to put arguments directly in their homes. A call already
    /// emitted, including a recursive one, has fixed the convention instead.
    fn incoming(&self, f: &Ssa) -> Option<[u8; ARGS]> {
        if self.caller == 0 || self.functions[self.caller].2.is_some() {
            return None;
        }
        let mut registers = [0; ARGS];
        for (r, p) in registers.iter_mut().zip(f.blocks[0].params()) {
            *r = self.homes.loc(p).register()?;
        }
        Some(registers)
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
        self.misses.clear();
        self.dead.clear();
        self.loops.clear();
        self.arrivals.clear();
        self.takes = 0;
        self.paired = false;
        self.choice = None;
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

    /// Whether a block needs no code.
    fn passes(&mut self, f: &Ssa, index: usize) -> bool {
        let passes = self.skips(f, index);
        if passes {
            self.labels[index] = self.position();
            if let End::Jump(to, _) = f.blocks[index].end {
                self.needs[index] = self.needs[destination(f, to).index()];
            } else {
                self.needs[index] = 0;
            }
            return true;
        }
        self.answered(f, index)
    }

    /// Whether jumps to a block take its branch themselves.
    fn answered(&mut self, f: &Ssa, index: usize) -> bool {
        let Some((test, yes, no)) = question(f, index) else {
            return false;
        };
        let [yes, no] = [yes, no].map(BlockId::index);
        let skip = self.homes.loc(test) == Loc::None
            && ![yes, no].iter().any(|&to| self.labels[to] == AWAY);
        if skip {
            self.labels[index] = self.position();
            self.needs[index] = self.needs[yes] | self.needs[no];
        }
        skip
    }

    /// Leave a block for later if it only gives a constant in place of an item
    /// that is past the end of a list. Reading an item then takes no jump.
    fn misses(&mut self, f: &Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        let before = &f.blocks[index - 1];
        // A number compared with a word is an index, and the word a length.
        if let End::Jump(to, args) = block.end
            && let to = destination(f, to)
            && to.index() > index
            && let Some(p) = f.blocks[to.index()].params().next()
            && self.homes.loc(p) != Loc::None
            && let &[item] = f.args(args)
            && let from @ (Loc::Num(_) | Loc::Wide(_)) = self.homes.loc(item)
            && let [(_, Inst::Num(_))] | [] = f.code[block.range()]
            && let End::Branch(test, yes, _) = before.end
            && yes.index() == index
            && let Some(&(v, Inst::Binary(Bin::Ge, _, length))) = f.code[before.range()].last()
            && v == test
            && self.homes.loc(v) == Loc::None
            && self.homes.ty(length) == Repr::WORD
        {
            self.labels[index] = AWAY;
            self.needs[index] = self.needs[to.index()];
            self.misses.push(Miss {
                test: 0,
                end: self.labels[to.index()],
                to: self.homes.loc(p),
                from,
            });
            return true;
        }
        false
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
            End::Jump(to, _) if to.index() < index => {
                self.needs[destination(f, BlockId::new(index + 1)).index()]
            }
            End::Jump(to, _) => self.needs[destination(f, to).index()],
        };
        self.homes.bound(narrow(index));
        let vector = |c: &(Val, Inst)| c.0 != Val::NONE && self.homes.vector(c.0);
        self.vectors = f.vectors && code.iter().any(vector);
        if self.vectors && matches!(block.end, End::Jump(to, _) if to.index() < index) {
            // A loop of such steps has one block. This runs when it ends.
            self.end_vectors();
        }
        let code = match block.end {
            End::Return(args) => self.leave(f, block.range().start, code, f.args(args)),
            End::Branch(test, ..) if let Some(choice) = self.choice.take() => {
                self.choose(f, code, test, choice)
            }
            End::Branch(test, yes, no) => self.branch(code, test, yes, destination(f, no)),
            End::Jump(to, args) => self.leap(f, index, code, destination(f, to), f.args(args)),
        };
        for i in (0..code.len()).rev() {
            self.homes.reach(block.range().start + i);
            self.instruction(f, code, i);
        }
        self.vectors = false;
    }

    fn leap<'a>(
        &mut self,
        f: &'a Ssa,
        index: usize,
        code: Insts<'a>,
        to: BlockId,
        values: &[Val],
    ) -> Insts<'a> {
        let target = &f.blocks[to.index()];
        if matches!(target.end, End::Return(_)) && f.forwards(target) {
            return self.leave(f, f.blocks[index].range().start, code, values);
        }
        if to.index() > index
            && let Some((test, yes, no)) = question(f, to.index())
            && self.homes.loc(test) == Loc::None
            && !matches!(self.homes.loc(values[0]), Loc::Num(_))
            && self.labels[yes.index()] != AWAY
        {
            return self.branch(code, values[0], yes, no);
        }
        self.edge(f, index, to, values);
        code
    }

    fn branch<'a>(&mut self, code: Insts<'a>, test: Val, yes: BlockId, no: BlockId) -> Insts<'a> {
        let here = self.position();
        if [yes, no].iter().all(|to| self.labels[to.index()] == here) {
            return code; // Both ways lead to the code that follows.
        }
        let away = self.labels[yes.index()] == AWAY;
        if away {
            if !self.falls_through(no) {
                self.jump(None, self.labels[no.index()]);
            }
        } else if !self.falls_through(yes) {
            self.jump(None, self.labels[yes.index()]);
        }
        if let Some((cc, [a, b], before)) = self.fused(code, test) {
            if away {
                let test = self.back(Some(cc));
                self.misses.last_mut().unwrap().test = test;
            } else {
                self.jump(Some(cc ^ 1), self.labels[no.index()]);
            }
            return self.set_flags(before, a, b);
        }
        self.jump_if_zero(test, self.labels[no.index()]);
        code
    }

    /// The condition that a branch can take from the flags of the comparison before it,
    /// if nothing else needs the result, with its operands and the code above.
    pub(super) fn fused<'a>(
        &self,
        code: Insts<'a>,
        test: Val,
    ) -> Option<(u8, [Val; 2], Insts<'a>)> {
        let (&(v, inst), before) = code.split_last()?;
        let Inst::Binary(op, a, b) = inst else {
            return None;
        };
        if v != test || self.homes.loc(v) != Loc::None {
            return None;
        }
        let (cc, a, b) = self.condition(op, a, b)?;
        Some((cc, [a, b], before))
    }

    /// Compare for `fused`. Give back the code that comes before.
    pub(super) fn set_flags<'a>(&mut self, before: Insts<'a>, a: Val, b: Val) -> Insts<'a> {
        if let Some(before) = self.compare_in_place(before, a, b) {
            return before;
        }
        self.homes.read(a, 0);
        self.homes.read(b, 0);
        self.compare(a, b);
        before
    }

    /// Whether the code written last, which runs next, belongs to a block.
    pub(super) fn falls_through(&self, to: BlockId) -> bool {
        self.labels[to.index()] == self.position()
    }

    /// A jump can supply the answer to the next test. Go straight to
    /// that arm, still moving the other parameters to their places.
    pub(super) fn arm(&self, f: &Ssa, to: BlockId, values: &[Val]) -> Option<BlockId> {
        let block = &f.blocks[to.index()];
        let End::Branch(test, yes, no) = block.end else {
            return None;
        };
        let first = block.params().next()?.index();
        let passed = |p: Val| values.get(p.index().checked_sub(first)?).copied();
        let number = |v: Val| match self.homes.loc(v) {
            Loc::Num(n) => Some(n),
            _ => None,
        };
        // An operand of the instruction itself needs no code.
        let mut code = &f.code[block.range()];
        while let [(v, Inst::Num(_)), rest @ ..] = code
            && matches!(self.homes.loc(*v), Loc::Num(_) | Loc::None)
        {
            code = rest;
        }
        let taken = match *code {
            [] => number(passed(test)?)? != 0,
            [(v, Inst::Binary(op @ (Bin::Eq | Bin::Ne | Bin::Ge | Bin::Lt), x, y))]
                if v == test && self.homes.loc(v) == Loc::None && !self.homes.double(x) =>
            {
                let (x, y) = (passed(x)?, number(y)?);
                let ty = self.homes.ty(x);
                let x = match number(x) {
                    Some(x) if x >= 0 && y >= 0 || !ty.wraps() => x,
                    // An address is no error.
                    None if y == 0 && ty.pointer() && !ty.can_fail() => 1,
                    _ => return None,
                };
                match op {
                    Bin::Eq => x == y,
                    Bin::Ne => x != y,
                    Bin::Ge => x >= y,
                    _ => x < y,
                }
            }
            _ => return None,
        };
        let dest = if taken { yes } else { destination(f, no) };
        (self.labels[dest.index()] != AWAY).then_some(dest)
    }

    fn edge(&mut self, f: &Ssa, index: usize, to: BlockId, values: &[Val]) {
        let target = &f.blocks[to.index()];
        if to.index() < index {
            return self.repeat(f, index, to.index(), values);
        }
        let dest = self.arm(f, to, values).unwrap_or(to);
        if !self.falls_through(dest) {
            self.jump(None, self.labels[dest.index()]);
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
        let (body, test) = step(f, header);
        let first = f.blocks[header].params().next().unwrap();
        // Values from outside need the same register in the whole loop.
        // Parameters that nothing reads need none.
        let used = self.homes.outside(f, header, index, first);
        let arrivals = self.arrivals.len();
        let until = if self.homes.replaces(first, values) {
            needed(f, header, index)
        } else {
            [Val::NONE; REGS.len()]
        };
        arrive(
            &mut self.homes,
            first,
            values,
            &until,
            used,
            &mut self.arrivals,
        );
        let back = self.back(test.map(|_| LESS));
        self.loops.push(Loop {
            header,
            body: body.index(),
            back,
            arrivals,
        });
        if let Some(pair) = test {
            let [count, bound] = pair.map(|v| {
                if v < first {
                    self.homes.loc(v)
                } else {
                    self.arrivals[arrivals + v.index() - first.index()]
                }
            });
            self.compare_words(count, bound);
        }
        for (i, &v) in values.iter().enumerate() {
            self.queue(self.arrivals[arrivals + i], self.homes.loc(v));
        }
        self.shuffle();
    }

    // At the top of a loop's body, move its parameters from where they arrive.
    fn enter(&mut self, f: &Ssa) {
        let l = self.loops.last().unwrap();
        let (header, back, start) = (l.header, l.back, l.arrivals);
        for (i, p) in (start..).zip(f.blocks[header].params()) {
            let home = self.homes.loc(p);
            self.homes.finish(p);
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
fn arrive(
    homes: &mut Homes,
    first: Val,
    values: &[Val],
    until: &[Val],
    mut used: u32,
    arrivals: &mut Vec<Loc>,
) {
    let start = arrivals.len();
    let wanted = |homes: &Homes, used: u32, i: usize| {
        used >> i.min(31) & 1 != 0 || homes.loc(first + i) != Loc::None
    };
    // In `(a, b) -> (n, a)`, using `b` also uses `a`, one step earlier.
    loop {
        let before = used;
        for (i, &v) in values.iter().enumerate() {
            let from = v.index().wrapping_sub(first.index());
            if from < values.len() && wanted(homes, used, i) {
                used |= 1 << from.min(31);
            }
        }
        if used == before {
            break;
        }
    }
    for (i, &v) in values.iter().enumerate() {
        let p = first + i;
        let to = if wanted(homes, used, i) {
            let until = until.get(i).copied().unwrap_or(Val::NONE);
            homes.arrive(p, v, first + values.len(), until, &arrivals[start..])
        } else {
            Loc::None
        };
        arrivals.push(to);
    }
}

// Find how far a loop needs the old value of each parameter. A next value computed
// after that can replace it.
fn needed(f: &Ssa, header: usize, last: usize) -> [Val; REGS.len()] {
    let start = |i: usize| Val::new(wide(f.blocks[i].params.start));
    let first = start(header);
    let mut next = first + f.blocks[header].params.len();
    let mut needed = [next; REGS.len()];
    for (at, block) in (header..=last).zip(&f.blocks[header..]) {
        next = next.max(Val::new(wide(block.params.end)));
        let mut read = |x: Val, next: Val| {
            if let Some(n) = needed.get_mut(x.index().wrapping_sub(first.index())) {
                *n = next;
            }
        };
        for &(v, inst) in &f.code[block.range()] {
            next = if v == Val::NONE { next } else { v };
            inst.inputs(&f.operands, |x| read(x, next));
            next = next + usize::from(v != Val::NONE);
        }
        // Each step of an inner loop reads the same ones. The code after this
        // loop can read any of them.
        let again = match block.end {
            End::Jump(to, args) => {
                f.args(args).iter().for_each(|&x| read(x, next));
                (to.index() <= at && at != last).then(|| start(to.index()))
            }
            End::Branch(_, yes, no) => {
                (at != header && yes.max(no).index() > last).then_some(first)
            }
            End::Return(_) => None,
        };
        if let Some(from) = again {
            (needed.iter_mut().filter(|n| **n >= from)).for_each(|n| *n = next);
        }
    }
    needed
}

// Find what follows a loop's header, and the two numbers that it compares.
fn step(f: &Ssa, header: usize) -> (BlockId, Option<[Val; 2]>) {
    let block = &f.blocks[header];
    match (&f.code[block.range()], block.end) {
        (&[(_, Inst::Binary(Bin::Lt, count, bound))], End::Branch(_, body, _)) => {
            (body, Some([count, bound]))
        }
        (_, End::Jump(body, _)) => (body, None),
        _ => unreachable!(),
    }
}

/// The branch of a block that does nothing else, like the one after `a | b`.
fn question(f: &Ssa, index: usize) -> Option<(Val, BlockId, BlockId)> {
    let block = &f.blocks[index];
    match block.end {
        End::Branch(test, yes, no) if block.code.is_empty() && block.params().eq([test]) => {
            Some((test, yes, destination(f, no)))
        }
        _ => None,
    }
}

/// Whether a block only branches on its parameter.
pub(super) fn asks(f: &Ssa, block: BlockId) -> bool {
    question(f, block.index()).is_some()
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
