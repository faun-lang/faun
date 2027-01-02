//! Emit blocks from last to first. Each target provides its own branches,
//! stack frame and register moves.
use super::{
    ARGS, Code, DOUBLES, EQUAL, FRAMED, Homes, Insts, Loc, Mask, REGS, RESULTS, ROOM, WORDS,
};
use crate::runtime::{Callee, Op};
use faun_tiny::ssa::{Bin, Block, BlockId, End, Host, Inst, Repr, Ssa, Val, narrow, wide};

/// A comparison of two words at the start of a function, and the jump after it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Test {
    pub(crate) cc: u8,
    /// Where the jump goes, unless that code comes after the function.
    pub(crate) to: Option<usize>,
    /// The positions around the jump.
    pub(crate) start: usize,
    pub(crate) end: usize,
}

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
        let registers = self.functions.get(callee.0).and_then(|f| f.2.as_ref());
        let mut arguments = 0;
        for (i, &usual) in REGS[..ARGS].iter().take(args).enumerate() {
            let r = registers.map_or(0, |rs| rs[i]);
            arguments |= 1 << if r == 0 { usual } else { r };
        }
        self.changes(callee) | arguments
    }

    /// Write a function. Give up and return false if it turns out to need a frame.
    pub(super) fn body(&mut self, f: &Ssa, split: bool) -> bool {
        let mut homes = std::mem::take(&mut self.homes);
        homes.begin(f, |homes, inst| self.across(f, homes, inst));
        self.homes = homes;
        self.frame |= FRAMED && f.repr.len() > REGS.len() && self.homes.calls();
        let arm = split.then(|| large_arm(f, self.caller)).flatten();
        self.blocks(f, arm.unwrap_or((usize::MAX, 0)))
    }

    fn blocks(&mut self, f: &Ssa, (push, end): (usize, usize)) -> bool {
        self.frame &= end == 0;
        self.labels.resize(f.blocks.len(), 0);
        self.needs.resize(f.blocks.len(), 0);
        self.room = if repeats(f, &self.homes) { ROOM } else { 0 };
        for (index, block) in f.blocks.iter().enumerate().rev() {
            self.frame |= end == index + 1;
            self.test = None;
            if self.chooses(f, index) {
                continue;
            }
            // Even an empty loop entrance needs the jump back to it patched.
            if index > 0
                && index != push
                && self.loops.last().is_none_or(|l| l.body != index)
                && self.omits(f, index)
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
            if index == push && !self.arm_frame(f, push) {
                return false;
            }
            self.labels[index] = self.position();
            self.needs[index] = self.homes.live;
        }
        self.entry(f);
        true
    }

    /// Every value from outside the arm must be in a register or a constant.
    /// Otherwise try again with a frame for the whole function.
    fn arm_frame(&mut self, f: &Ssa, push: usize) -> bool {
        // Sinking a record moves its definition without changing its number.
        let spilled = |v| v != Val::NONE && matches!(self.homes.loc(v), Loc::Slot(_));
        if f.blocks[..push]
            .iter()
            .any(|b| b.params().any(spilled) || f.code[b.range()].iter().any(|c| spilled(c.0)))
        {
            return false;
        }
        self.prologue();
        self.homes.frame = 0;
        self.frame = false;
        true
    }

    fn entry(&mut self, f: &Ssa) {
        let params = || f.blocks[0].params();
        let mut places = std::mem::take(&mut self.steps);
        if places.is_empty() {
            places.extend(params().map(|p| self.homes.loc(p)));
        }
        for (p, &from) in params().zip(&places) {
            self.queue(self.homes.loc(p), from);
        }
        self.shuffle();
        // Tail calls to this function keep its frame. Their jumps follow the block labels.
        while self.labels.len() > f.blocks.len() {
            let back = self.labels.pop().unwrap();
            self.patch(back, self.position());
            if let Some(test) = self.test
                && self.position() - test.start <= self.room
            {
                self.repeat_test(back, test);
            }
        }
        if let Some(registers) = self.incoming(&places) {
            self.functions[self.caller].2 = Some(registers);
        } else {
            for (i, (p, &to)) in params().zip(&places).enumerate() {
                self.queue(to, self.parameter(Callee(self.caller), i, p));
            }
            self.shuffle();
        }
        places.clear();
        self.steps = places;
        if self.frame {
            self.prologue();
        }
    }

    /// Ask callers to put arguments directly in their homes. A call already
    /// emitted, including a recursive one, has fixed the convention instead.
    fn incoming(&self, places: &[Loc]) -> Option<[u8; ARGS]> {
        if self.caller == 0 || self.functions[self.caller].2.is_some() {
            return None;
        }
        let mut registers = [0; ARGS];
        for (r, to) in registers.iter_mut().zip(places) {
            *r = to.register()?;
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
        self.steps.clear();
        self.takes = 0;
        self.paired = false;
        self.choice = None;
    }

    /// Whether a block only forwards its values. Code after the next block can
    /// still read one of them, which then has a register already.
    fn forwards(&self, f: &Ssa, block: &Block) -> bool {
        f.forwards(block) && block.params().all(|p| self.homes.loc(p) == Loc::None)
    }

    /// Follow joins that only forward their values.
    fn past_joins(&self, f: &Ssa, mut target: BlockId) -> BlockId {
        loop {
            let block = &f.blocks[target.index()];
            match block.end {
                End::Jump(next, _) if next > target && self.forwards(f, block) => target = next,
                _ => return target,
            }
        }
    }

    /// Whether jumps skip a block, because it only forwards its values.
    fn skips(&self, f: &Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        self.forwards(f, block) && !matches!(block.end, End::Jump(to, _) if to.index() <= index)
    }

    /// Whether to write no code for a block here.
    fn omits(&mut self, f: &Ssa, index: usize) -> bool {
        self.passes(f, index)
            || self.misses(f, index)
            || self.stops(f, index)
            || self.relays(f, index)
    }

    /// Whether a block needs no code.
    fn passes(&mut self, f: &Ssa, index: usize) -> bool {
        if f.unreached(index) {
            (self.labels[index], self.needs[index]) = (self.position(), 0);
            return true;
        }
        let passes = self.skips(f, index);
        if passes {
            (self.labels[index], self.needs[index]) = (self.position(), 0);
            if let End::Jump(to, _) = f.blocks[index].end {
                let to = self.past_joins(f, to).index();
                (self.labels[index], self.needs[index]) = (self.labels[to], self.needs[to]);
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
        let [yes, no] = [yes, self.past_joins(f, no)].map(BlockId::index);
        let skip = self.homes.loc(test) == Loc::None
            && ![yes, no].iter().any(|&to| self.labels[to] == AWAY);
        if skip {
            self.labels[index] = self.position();
            self.needs[index] = self.needs[yes] | self.needs[no];
        }
        skip
    }

    /// Whether a block would only jump, because what it passes on is already in its
    /// place. Branches to it then go where it jumps.
    fn relays(&mut self, f: &Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        let End::Jump(to, values) = block.end else {
            return false;
        };
        let (to, values) = (self.past_joins(f, to), f.args(values));
        let constant = |c: &(Val, Inst)| {
            matches!(c.1, Inst::Num(_)) && self.homes.loc(c.0).register().is_none()
        };
        let target = &f.blocks[to.index()];
        if to.index() <= index
            || !block.params.is_empty()
            || !f.code[block.range()].iter().all(constant)
            || matches!(target.end, End::Return(_)) && f.forwards(target)
        {
            return false;
        }
        let arm = self.arm(f, to, values);
        if arm.is_none() && question(f, to.index()).is_some() {
            return false; // The jump itself has to test the value.
        }
        let used = self.jump_needs(to, arm);
        let in_place = |(p, &v)| {
            let [home, from] = [p, v].map(|v| self.homes.loc(v));
            !used(home) || from == home || from == Loc::None && home.register().is_some()
        };
        if !target.params().zip(values).all(in_place) {
            return false;
        }
        for (p, &v) in target.params().zip(values) {
            // A value without a home can still get this one.
            if let home @ (Loc::Reg(_) | Loc::Double(_)) = self.homes.loc(p)
                && used(home)
                && self.homes.read(v, home.register().unwrap()) != home
            {
                return false;
            }
        }
        self.labels[index] = self.labels[arm.unwrap_or(to).index()];
        self.needs[index] = self.homes.live;
        true
    }

    /// Leave a block for later if it only gives a constant in place of an item
    /// that is past the end of a list. Reading an item then takes no jump.
    fn misses(&mut self, f: &Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        let before = &f.blocks[index - 1];
        // A number compared with a word is an index, and the word a length.
        if let End::Jump(to, args) = block.end
            && let to = self.past_joins(f, to)
            && to.index() > index
            && let Some(p) = f.blocks[to.index()].params().next()
            && self.homes.loc(p) != Loc::None
            && let &[item] = f.args(args)
            && let from @ (Loc::Num(_) | Loc::Wide(_)) = self.homes.loc(item)
            && let [(_, Inst::Num(_))] | [] = f.code[block.range()]
            && let End::Branch(test, yes, no) = before.end
            && yes.index() == index
            && self.labels[no.index()] != AWAY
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

    /// Leave a block for later if it only ends the loop around it, as a search does
    /// when it finds its answer. The loop then goes on without a jump.
    fn stops(&mut self, f: &Ssa, index: usize) -> bool {
        let Some(miss) = self.stop(f, index) else {
            return false;
        };
        self.labels[index] = AWAY;
        self.needs[index] = self.homes.live;
        self.misses.push(miss);
        true
    }

    fn stop(&mut self, f: &Ssa, index: usize) -> Option<Miss> {
        let header = self.loops.last()?.header;
        let values = self.ending(f, index, header)?;
        let (_, Some([count, bound])) = step(f, header) else {
            return None;
        };
        let End::Branch(_, _, exit) = f.blocks[header].end else {
            return None;
        };
        let exit = self.past_joins(f, exit).index();
        let mut params = f.blocks[header].params();
        let ends = values[params.position(|p| p == count)?] == bound;
        if !ends || self.labels[exit] == AWAY {
            return None;
        }
        // The code after the loop reads these registers.
        let needs = self.needs[exit];
        let read = |to: Loc| to.register().is_none_or(|r| needs >> r & 1 != 0);
        let arrivals = &self.arrivals[self.loops.last()?.arrivals..];
        let mut copies = (arrivals.iter().zip(values))
            .filter(|&(&to, v)| to != Loc::None && read(to) && self.homes.loc(v) != to);
        let (moved, None) = (copies.next(), copies.next()) else {
            return None;
        };
        self.homes.live = needs;
        let (to, from) = moved.map_or((Loc::None, Loc::None), |(&to, v)| {
            let near = to.register();
            self.homes.live &= !near.map_or(0, |r| 1 << r);
            (to, self.homes.read(v, near.unwrap_or(0)))
        });
        Some(Miss {
            test: 0,
            end: self.labels[exit],
            to,
            from,
        })
    }

    /// What a block passes to the header of the loop, if it does nothing else and is an
    /// arm of the test just above it or above the other arm.
    fn ending(&self, f: &Ssa, index: usize, header: usize) -> Option<Vec<Val>> {
        let block = &f.blocks[index];
        let End::Jump(to, args) = block.end else {
            return None;
        };
        let join = &f.blocks[to.index()];
        let End::Jump(next, values) = join.end else {
            return None;
        };
        let arm = |head: usize| match f.blocks[head].end {
            End::Branch(_, yes, no) => {
                no.index() == index || yes.index() == index && self.labels[no.index()] != AWAY
            }
            _ => false,
        };
        let constant = |c: &(Val, Inst)| matches!(c.1, Inst::Num(_));
        let ends = next.index() == header
            && (header + 2..to.index()).contains(&index)
            && join.code.is_empty()
            && f.code[block.range()].iter().all(constant)
            && (arm(index - 1) || arm(index - 2));
        ends.then(|| {
            let passed = |&v: &Val| {
                let i = join.params().position(|p| p == v);
                i.map_or(v, |i| f.args(args)[i])
            };
            f.args(values).iter().map(passed).collect()
        })
    }

    // Emit the terminator first. A branch can consume a comparison, and
    // a return can consume a call. Emit the instructions that remain.
    fn block(&mut self, f: &Ssa, index: usize) {
        let block = &f.blocks[index];
        let code = &f.code[block.range()];
        self.homes.live = match block.end {
            End::Return(_) => 0,
            End::Branch(_, yes, no) => {
                self.needs[yes.index()] | self.needs[self.past_joins(f, no).index()]
            }
            End::Jump(to, _) if to.index() < index => {
                self.needs[self.past_joins(f, BlockId::new(index + 1)).index()]
            }
            End::Jump(to, _) => self.needs[self.past_joins(f, to).index()],
        };
        self.homes.bound(narrow(index));
        let vector = |c: &(Val, Inst)| c.0 != Val::NONE && self.homes.vector(c.0);
        self.vectors = f.vectors && code.iter().any(vector);
        if matches!(block.end, End::Jump(to, _) if to.index() < index) {
            self.go_on(BlockId::new(index + 1));
            if self.vectors {
                // A loop of such steps has one block. This runs when it ends.
                self.end_vectors();
            }
        }
        let code = match block.end {
            End::Return(args) => self.leave(f, index, code, f.args(args)),
            End::Branch(test, ..) if let Some(choice) = self.choice.take() => {
                self.choose(f, code, test, choice)
            }
            End::Branch(test, yes, no) => self
                .compare_fields(f, code, test, yes, no)
                .unwrap_or_else(|| self.branch(code, test, yes, self.past_joins(f, no))),
            End::Jump(to, args) => self.leap(f, index, code, self.past_joins(f, to), f.args(args)),
        };
        for i in (0..code.len()).rev() {
            self.homes.reach(block.range().start + i);
            self.instruction(f, index, code, i);
            self.homes.lent = 0;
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
            return self.leave(f, index, code, values);
        }
        if to.index() > index
            && let Some((test, yes, no)) = question(f, to.index())
            && self.homes.loc(test) == Loc::None
            && !matches!(self.homes.loc(values[0]), Loc::Num(_))
            && self.labels[yes.index()] != AWAY
        {
            return self.branch(code, values[0], yes, self.past_joins(f, no));
        }
        self.edge(f, index, to, values);
        code
    }

    /// A lexicographic comparison passes the first unequal order to a join.
    /// If the join only tests it, go directly to the arm for Lt or Gt.
    fn compare_fields<'a>(
        &mut self,
        f: &Ssa,
        code: Insts<'a>,
        test: Val,
        yes: BlockId,
        no: BlockId,
    ) -> Option<Insts<'a>> {
        let &[
            ref before @ ..,
            (order, Inst::Binary(Bin::Order, a, b)),
            (one, Inst::Num(1)),
            (equal, Inst::Binary(Bin::Eq, first, expected)),
        ] = code
        else {
            return None;
        };
        if test != equal
            || order != first
            || one != expected
            || !self.falls_through(yes)
            || [a, b]
                .iter()
                .any(|&operand| self.homes.double(operand) || !self.homes.small(operand))
            || self.homes.loc(equal) != Loc::None
        {
            return None;
        }
        let other = &f.blocks[no.index()];
        let End::Jump(join, args) = other.end else {
            return None;
        };
        if !other.code.is_empty() || f.args(args) != [order] || join <= no {
            return None;
        }
        let param = f.blocks[join.index()].params().next()?;
        let (less, greater) = self.order_arms(f, join, param)?;

        if !Self::only_tests_order(f, order, param) {
            return None;
        }
        let (lt, left, right) = self.condition(Bin::Lt, a, b)?;
        let (gt, ..) = self.condition(Bin::Gt, a, b)?;
        self.homes.release(self.homes.loc(order));
        self.jump(Some(gt), greater);
        self.jump(Some(lt), less);
        Some(self.set_flags(before, left, right))
    }

    /// Only the equality test and the jump read the order. Only the two
    /// tests at the join read its parameter. `inputs` omits a final jump.
    fn only_tests_order(f: &Ssa, order: Val, param: Val) -> bool {
        if matches!(f.blocks.last().unwrap().end, End::Jump(..)) {
            return false;
        }
        let mut uses = 0;
        f.inputs(0, f.blocks.len() - 1, |left| {
            uses += usize::from(left == order || left == param);
        });
        uses == 4
    }

    /// Follow two tests of an order in any sequence.
    fn order_arms(&self, f: &Ssa, join: BlockId, param: Val) -> Option<(usize, usize)> {
        let arm = |id: BlockId| {
            let block = &f.blocks[id.index()];
            let End::Branch(condition, yes, no) = block.end else {
                return None;
            };
            let &[
                ref constants @ ..,
                (test, Inst::Binary(Bin::Eq, value, number)),
            ] = &f.code[block.range()]
            else {
                return None;
            };
            let Loc::Num(i) = self.homes.loc(number) else {
                return None;
            };
            (value == param
                && test == condition
                && self.homes.loc(condition) == Loc::None
                && constants.iter().all(|c| matches!(c.1, Inst::Num(_)))
                && yes > id
                && no > id)
                .then_some((i, yes, no))
        };
        let (i, first, rest) = arm(join)?;
        let (j, second, last) = arm(rest)?;
        let target = |order| {
            let to = if order == i {
                first
            } else if order == j {
                second
            } else {
                last
            };
            let label = self.labels[to.index()];
            (label != AWAY).then_some(label)
        };
        Some((target(0)?, target(2)?))
    }

    fn branch<'a>(&mut self, code: Insts<'a>, test: Val, yes: BlockId, no: BlockId) -> Insts<'a> {
        let to = self.labels[yes.index()];
        if to == self.labels[no.index()] && to != AWAY {
            self.go_on(yes);
            return code; // Both ways lead to the same code.
        }
        // One arm can come after the function. Jump there, or else past the first arm.
        let away = [yes, no].map(|to| self.labels[to.index()] == AWAY);
        // An arm that is only a jump has no code. Jump to where it goes.
        let over = away == [false; 2] && self.falls_through(no);
        let [next, other] = if away[0] || over {
            [no, yes]
        } else {
            [yes, no]
        };
        self.go_on(next);
        let skip = u8::from(next == yes);
        if let Some((cc, [a, b], before)) = self.fused(code, test) {
            let end = self.position();
            self.skip(away != [false; 2], cc ^ skip, other);
            // Numbers in the image have an address that depends on the place of the code.
            let fixed = |v| matches!(self.homes.loc(v), Loc::Num(_) | Loc::Wide(_));
            if !self.homes.double(a) || !fixed(a) && !fixed(b) {
                self.test = Some(Test {
                    cc: cc ^ skip,
                    to: (away == [false; 2]).then(|| self.labels[other.index()]),
                    start: self.position(),
                    end,
                });
            }
            return self.set_flags(before, a, b);
        }
        if away == [false; 2] && next == yes {
            self.jump_if_zero(test, self.labels[no.index()]);
        } else {
            self.skip(away != [false; 2], EQUAL ^ 1 ^ skip, other);
            let test = self.homes.read(test, 0);
            self.compare_words(test, Loc::Num(0));
        }
        code
    }

    /// Jump to the code of the last `Miss`, or to a block.
    fn skip(&mut self, away: bool, cc: u8, no: BlockId) {
        if away {
            let test = self.back(Some(cc));
            self.misses.last_mut().unwrap().test = test;
        } else {
            self.jump(Some(cc), self.labels[no.index()]);
        }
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
        let dest = if taken { yes } else { self.past_joins(f, no) };
        (self.labels[dest.index()] != AWAY).then_some(dest)
    }

    /// When a jump passes a known tag, only the chosen arm needs its
    /// arguments. A call before the jump needn't save the other registers.
    fn jump_needs(&mut self, to: BlockId, arm: Option<BlockId>) -> impl Fn(Loc) -> bool + use<> {
        let read = arm.map_or(Mask::MAX, |dest| self.needs[dest.index()]);
        self.homes.live = self.needs[to.index()] & read;
        move |home| home != Loc::None && home.register().is_none_or(|r| read >> r & 1 != 0)
    }

    fn edge(&mut self, f: &Ssa, index: usize, to: BlockId, values: &[Val]) {
        let target = &f.blocks[to.index()];
        if to.index() < index {
            return self.repeat(f, index, to.index(), values);
        }
        let arm = self.arm(f, to, values);
        let used = self.jump_needs(to, arm);
        self.go_on(arm.unwrap_or(to));
        let last = f.code[f.blocks[index].range()].last().map(|c| c.0);
        let own = |v| last == Some(v);
        let moves = || target.params().zip(values.iter().copied());
        for (p, v) in moves()
            .filter(|m| !own(m.1))
            .chain(moves().filter(|m| own(m.1)))
        {
            let to = self.homes.loc(p);
            if used(to) {
                if own(v) {
                    self.homes.borrow(v, to);
                }
                let from = self.homes.read(v, to.register().unwrap_or(0));
                self.queue(to, from);
            }
        }
        self.shuffle();
    }

    /// Jump to a block unless its code follows.
    fn go_on(&mut self, to: BlockId) {
        debug_assert_ne!(self.labels[to.index()], AWAY);
        if !self.falls_through(to) {
            self.jump(None, self.labels[to.index()]);
        }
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
        let back = self.back(test.map(|[a, b]| self.better(Bin::Lt, a, b)));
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
// after that can replace it. A function that calls itself last is a loop from block 0.
pub(super) fn needed(f: &Ssa, header: usize, last: usize) -> [Val; REGS.len()] {
    let start = |i: usize| Val::new(wide(f.blocks[i].params.start));
    let first = start(header);
    let mut next = first + f.blocks[header].params.len();
    let mut needed = [next; REGS.len()];
    let later = later(f, header, last);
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
            End::Branch(..) | End::Return(_) => None,
        };
        if let Some(from) = again {
            (needed.iter_mut().filter(|n| **n >= from)).for_each(|n| *n = next);
        }
        // A loop's header has only its test.
        let exit = if at == header && header > 0 {
            usize::MAX
        } else {
            exit(block, last)
        };
        let later = needed.iter_mut().zip(&later).filter(|n| *n.1 >= exit);
        later.for_each(|n| *n.0 = next);
    }
    needed
}

// The first block after `last` that this one goes to.
fn exit(block: &Block, last: usize) -> usize {
    let to = match block.end {
        End::Jump(to, _) => [to, to],
        End::Branch(_, yes, no) => [yes, no],
        End::Return(_) => return usize::MAX,
    };
    let after = to.map(BlockId::index).into_iter().filter(|&b| b > last);
    after.min().unwrap_or(usize::MAX)
}

// The last block after `last` that reads each parameter of a function. That block can
// be anywhere for a loop, or if the code goes back from there.
fn later(f: &Ssa, header: usize, last: usize) -> [usize; REGS.len()] {
    let rest = || f.blocks.iter().enumerate().skip(last + 1);
    let back = |b: &Block| matches!(b.end, End::Jump(to, _) if to.index() <= last);
    if header > 0 || rest().any(|b| back(b.1)) {
        return [usize::MAX - 1; REGS.len()];
    }
    let mut later = [0; REGS.len()];
    for (at, block) in rest() {
        let mut read = |x: Val| {
            if let Some(n) = later.get_mut(x.index()) {
                *n = at;
            }
        };
        for (_, inst) in &f.code[block.range()] {
            inst.inputs(&f.operands, &mut read);
        }
        if let End::Jump(_, args) | End::Return(args) = block.end {
            f.args(args).iter().copied().for_each(read);
        }
    }
    later
}

/// Whether a function starts with only a comparison, and the values it needs. A tail
/// call to this function can then repeat that code.
fn repeats(f: &Ssa, homes: &Homes) -> bool {
    let block = &f.blocks[0];
    let [before @ .., (_, Inst::Binary(..))] = &f.code[block.range()] else {
        return false;
    };
    let simple = |&(v, inst): &(Val, Inst)| match inst {
        Inst::Num(_) | Inst::Length(_) | Inst::Field(..) => true,
        Inst::Binary(Bin::Add | Bin::Sub, ..) => !homes.ty(v).exact() && !homes.double(v),
        _ => false,
    };
    matches!(block.end, End::Branch(..)) && before.iter().all(simple)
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
            Some((test, yes, no))
        }
        _ => None,
    }
}

/// Whether a block only branches on its parameter.
pub(super) fn asks(f: &Ssa, block: BlockId) -> bool {
    question(f, block.index()).is_some()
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

/// If most of the function is in one arm, try keeping the frame there.
/// For instance, balancing a tree may need slots only for a rotation.
/// Only the test can enter the arm. Each way out has its own return.
fn large_arm(f: &Ssa, id: usize) -> Option<(usize, usize)> {
    let n = f.blocks.len();
    let last = f.blocks.last()?;
    let End::Return(_) = last.end else {
        return None;
    };
    if n < 10 || f.arity() > ARGS || f.framed || !f.forwards(last) {
        return None;
    }
    let (start, no) = f.blocks[..n / 2]
        .iter()
        .enumerate()
        .rev()
        .find_map(|(i, b)| {
            let End::Branch(_, yes, no) = b.end else {
                return None;
            };
            (yes.index() == i + 1 && no.index() > i + 1 + n / 2).then_some((i + 1, no.index()))
        })?;
    // Some empty jumps to the other arm can precede its first block.
    let returns = |b: &Block| matches!(b.end, End::Jump(t,_) if t.index() + 1 == n);
    let end = start + f.blocks[start..no].iter().rposition(returns)? + 1;
    let arm = start..end;
    if f.code
        .iter()
        .any(|c| matches!(c.1, Inst::Call(to, _) if to.index() == id))
    {
        return None;
    }
    let ok = f.blocks.iter().enumerate().all(|(i, b)| {
        let edge = |t: BlockId| t.index() > i && arm.contains(&i) == arm.contains(&t.index());
        match b.end {
            End::Branch(_, a, b) => (i + 1 == start || edge(a)) && edge(b),
            End::Jump(to, _) => edge(to) || returns(b),
            End::Return(_) => true,
        }
    });
    ok.then_some((start, end))
}

#[test]
fn a_call_before_a_jump_saves_only_what_its_arm_reads() {
    let [left, right, argument] = [REGS[0], REGS[1], REGS[2]];
    // The join itself needs both outer values. Its parameter gets a
    // register from the jump, so that register isn't live before it.
    let mut code = Code {
        frame: true,
        needs: vec![1 << left | 1 << right, 1 << left | 1 << argument],
        ..Code::default()
    };
    let join = BlockId::new(0);
    let used = code.jump_needs(join, Some(BlockId::new(1)));
    assert!(used(Loc::Reg(argument)));
    assert!(!used(Loc::Reg(right)));
    assert!(used(Loc::Slot(-8)));
    assert_eq!(code.saved(WORDS), 1 << left);
    let used = code.jump_needs(join, None);
    assert!(used(Loc::Reg(argument)));
    assert_eq!(code.saved(WORDS), 1 << left | 1 << right);
}
