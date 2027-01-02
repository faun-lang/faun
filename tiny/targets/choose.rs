//! Choose between two values with a conditional move in place of a branch. A
//! branch that depends on the data, as in `if a == b then n else n + 1`, costs
//! more than both values when the processor guesses wrong.

use super::flow::{AWAY, asks};
use super::{Code, EQUAL, Insts, Loc, RESULTS};
use faun_tiny::ssa::{Bin, BlockId, End, Inst, Ssa, Val};

/// A block whose two arms only give a different value to one parameter.
#[derive(Clone, Copy)]
pub(super) struct Choice {
    pub(super) head: usize,
    to: BlockId,
    result: Val,
    values: [Val; 2],
    /// Whether the function then returns the result.
    returns: bool,
}

impl Code {
    /// Leave out an arm and the one before it if the block above them can choose.
    pub(super) fn chooses(&mut self, f: &Ssa, index: usize) -> bool {
        if self.choice.is_some_and(|c| index > c.head) {
            return true;
        }
        let Some(choice) = index.checked_sub(2).and_then(|head| self.choice(f, head)) else {
            return false;
        };
        for arm in [index - 1, index] {
            self.labels[arm] = AWAY;
            self.needs[arm] = if choice.returns {
                0
            } else {
                self.needs[choice.to.index()]
            };
        }
        self.choice = Some(choice);
        true
    }

    fn choice(&self, f: &Ssa, head: usize) -> Option<Choice> {
        let End::Branch(_, yes, no) = f.blocks[head].end else {
            return None;
        };
        let arms = [yes, no].map(BlockId::index);
        let [End::Jump(to, a), End::Jump(other, b)] = arms.map(|arm| f.blocks[arm].end) else {
            return None;
        };
        if arms != [head + 1, head + 2] || to != other || to.index() <= arms[1] {
            return None;
        }
        let target = &f.blocks[to.index()];
        let args = [a, b].map(|args| f.args(args));
        let returns = matches!(target.end, End::Return(_)) && f.forwards(target);
        // The result is the only parameter that anything reads.
        let mut read = target
            .params()
            .enumerate()
            .filter(|&(_, p)| returns || self.homes.loc(p) != Loc::None);
        let ((i, result), None) = (read.next()?, read.next()) else {
            return None;
        };
        // Reading memory can start before a predicted branch is over, but has to
        // wait for a conditional move. The index of a loop is for its next item.
        let index = match target.end {
            End::Jump(header, next) if header < to => f.args(next).first() == Some(&result),
            _ => false,
        };
        let fits = !self.homes.double(result)
            && !self.homes.vector(result)
            && !self.homes.locates(result)
            && !index
            && !asks(f, to)
            && args.iter().all(|args| self.arm(f, to, args).is_none());
        (fits && arms.iter().all(|&arm| self.short(f, arm))).then(|| Choice {
            head,
            to,
            result,
            values: args.map(|args| args[i]),
            returns,
        })
    }

    /// Whether an arm has at most one instruction, which is cheap.
    fn short(&self, f: &Ssa, arm: usize) -> bool {
        let code = f.code[f.blocks[arm].range()].iter();
        let mut code = code.filter(|c| !matches!(c.1, Inst::Num(_)));
        code.next().is_none_or(|&(v, inst)| self.cheap(f, v, inst)) && code.next().is_none()
    }

    /// Whether an instruction takes about a cycle and can run when nothing needs it.
    fn cheap(&self, f: &Ssa, v: Val, inst: Inst) -> bool {
        let Inst::Binary(op, a, b) = inst else {
            return false;
        };
        // A bound can depend on the branch, so use those that always hold.
        let small = |v: Val| !self.homes.ty(v).number() || f.ranges[v.index()].small();
        // A three-way comparison can be the next field of a lexicographic
        // order. Only compare it when the previous fields agree.
        !matches!(op, Bin::Mul | Bin::Div | Bin::Rem | Bin::Order)
            && [v, a, b]
                .iter()
                .all(|&v| !self.homes.double(v) && !self.homes.vector(v) && small(v))
    }

    /// Load the operands of a comparison that an arm also reads. They can't stay in memory.
    fn share_items(&mut self, f: &Ssa, head: usize, operands: [Val; 2]) {
        let arms = [head + 1, head + 2].map(|arm| f.blocks[arm].range());
        for &(_, inst) in arms.iter().flat_map(|arm| &f.code[arm.clone()]) {
            inst.inputs(&f.operands, |v| {
                if operands.contains(&v) {
                    self.homes.read(v, 0);
                }
            });
        }
    }

    /// End a block by choosing. Give back the code that comes before.
    pub(super) fn choose<'a>(
        &mut self,
        f: &'a Ssa,
        code: Insts<'a>,
        test: Val,
        choice: Choice,
    ) -> Insts<'a> {
        let Choice {
            head, to, result, ..
        } = choice;
        if choice.returns {
            self.homes.set(result, RESULTS[0]);
            self.leave(f, 0, &[], &[result]);
            self.homes.finish(result); // No call before this has to save it.
        } else if !self.falls_through(to) {
            self.jump(None, self.labels[to.index()]);
        }
        let near = self.homes.loc(result).register().unwrap_or(0);
        // Both values are there before the comparison, so neither can replace a variable of
        // a loop that the comparison reads or that is the other value.
        let operands = self.fused(code, test).map_or([test; 2], |(_, vs, _)| vs);
        for v in operands.into_iter().chain(choice.values) {
            self.homes.occupy(self.homes.loc(v));
        }
        let [a, b] = choice.values.map(|v| self.homes.read(v, near));
        let r = self.output(result);
        self.give(result, r);
        let before = if let Some((cc, [x, y], before)) = self.fused(code, test) {
            self.pick(cc, r, a, b);
            self.share_items(f, head, [x, y]);
            self.set_flags(before, x, y)
        } else {
            self.pick(EQUAL ^ 1, r, a, b);
            let test = self.homes.read(test, 0);
            self.compare_words(test, Loc::Num(0));
            code
        };
        for arm in [head + 2, head + 1] {
            let range = f.blocks[arm].range();
            let code = &f.code[range.clone()];
            for i in (0..code.len()).rev() {
                self.homes.reach(range.start + i);
                self.instruction(f, arm, code, i);
            }
        }
        before
    }
}
