//! A function that combines earlier terms of a sequence can carry them
//! in a loop. Each call must read a fixed distance back.

use super::{Bin, End, Inst, Repr, Ssa, Val, Writer};

const HISTORY: usize = 8;

fn number(f: &Ssa, x: Val) -> Option<usize> {
    let Inst::Num(n) = f.earlier(x)? else {
        return None;
    };
    usize::try_from(n).ok()
}

/// Beyond the last small test, every index follows the same path.
fn width(f: &Ssa) -> Option<usize> {
    if f.arity() != 1
        || f.repr[0] != Repr::WORD
        || f.code.len() > super::LARGE
        || !f.literals.is_empty()
    {
        return None;
    }
    let mut first = 0;
    for b in &f.blocks {
        if let End::Branch(..) = b.end {
            let (op, a, b, ..) = b.test(&f.code)?;
            let n = number(f, b)?;
            if a.index() != 0 || n > HISTORY {
                return None;
            }
            first = first.max(match op {
                Bin::Lt | Bin::Ge => n,
                Bin::Le | Bin::Gt | Bin::Eq | Bin::Ne => n + 1,
                _ => return None,
            });
        }
    }
    (1..=HISTORY).contains(&first).then_some(first)
}

impl Writer {
    pub(super) fn recurrence(&mut self, id: usize, spare: &mut Ssa) -> bool {
        let Some(first) = width(&self.ssa) else {
            return false;
        };
        std::mem::swap(&mut self.ssa, spare);
        self.clear();
        self.names.resize(spare.repr.len(), Val::NONE);
        if self.sequence(spare, id, first).is_some() {
            return true;
        }
        std::mem::swap(&mut self.ssa, spare);
        false
    }

    fn sequence(&mut self, f: &Ssa, id: usize, first: usize) -> Option<()> {
        let goal = self.start(std::iter::once(Repr::WORD));
        let mut history = vec![];
        let mut index = goal;
        let mut exits = vec![];
        for n in 0..first {
            index = self.push(Inst::Num(i64::try_from(n).ok()?), Repr::WORD);
            let value = self.term(f, id, index, &history, false)?;
            history.push(value);
            if n + 1 < first {
                let test = self.push(Inst::Binary(Bin::Eq, goal, index), Repr::BOOL);
                let from = self.block();
                self.start(std::iter::empty());
                let leave = self.block();
                exits.push((leave, value));
                self.start(std::iter::empty());
                self.ssa.blocks[from.index()].end = End::Branch(test, leave, self.block());
            }
        }
        let final_term = self.steps(f, id, goal, index, history)?;
        exits.push((self.block(), final_term));
        let result = self.start(std::iter::once(Repr::WORD));
        for (b, v) in exits {
            self.ssa.blocks[b.index()].end = End::Jump(self.block(), self.ssa.arguments([v]));
        }
        let answer = self.ssa.arguments([result]);
        self.finish(answer);
        Some(())
    }

    // The loop tests before incrementing so it can reach the largest word.
    fn steps(
        &mut self,
        f: &Ssa,
        id: usize,
        goal: Val,
        index: Val,
        history: Vec<Val>,
    ) -> Option<Val> {
        let first = history.len();
        let initial = self.ssa.arguments(std::iter::once(index).chain(history));
        let from = self.block();
        let pos = self.start(std::iter::repeat_n(Repr::WORD, first + 1));
        let header = self.block();
        self.ssa.blocks[from.index()].end = End::Jump(header, initial);
        let test = self.push(Inst::Binary(Bin::Lt, pos, goal), Repr::BOOL);
        self.start(std::iter::empty());
        let step = self.block();
        let one = self.push(Inst::Num(1), Repr::WORD);
        let next = self.push(Inst::Binary(Bin::Add, pos, one), Repr::WORD);
        let terms: Vec<_> = (1..=first).map(|i| pos + i).collect();
        let value = self.term(f, id, next, &terms, true)?;
        let args = self.ssa.arguments(
            std::iter::once(next)
                .chain(terms.into_iter().skip(1))
                .chain([value]),
        );
        self.end(End::Jump(header, args), false);
        self.start(std::iter::empty());
        self.ssa.blocks[header.index()].end = End::Branch(test, step, self.block());
        Some(pos + first)
    }

    /// Follow each path with a concrete index for its tests. In the loop,
    /// arithmetic uses the running index and the tests use the first index
    /// that passes the same tests as all greater ones.
    fn term(&mut self, f: &Ssa, id: usize, index: Val, history: &[Val], step: bool) -> Option<Val> {
        self.names[0] = index;
        let mut i = 0;
        let mut calls = 0;
        loop {
            let block = &f.blocks[i];
            for &(v, inst) in &f.code[block.range()] {
                if v == Val::NONE {
                    return None;
                }
                calls += usize::from(matches!(inst, Inst::Call(..)));
                self.names[v.index()] = self.next_term(f, id, history, v, inst, block.end)?;
            }
            let to = match block.end {
                End::Return(args) => {
                    let &[v] = f.args(args) else { return None };
                    return (f.repr[v.index()] == Repr::WORD && (!step || calls >= 2))
                        .then_some(self.names[v.index()]);
                }
                End::Jump(to, args) => {
                    for (p, x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        self.names[p.index()] = self.names[x.index()];
                    }
                    to
                }
                End::Branch(test, yes, no) => {
                    if self.number(self.names[test.index()])? == 0 {
                        no
                    } else {
                        yes
                    }
                }
            };
            if to.index() <= i {
                return None;
            }
            i = to.index();
        }
    }

    fn next_term(
        &mut self,
        f: &Ssa,
        id: usize,
        history: &[Val],
        v: Val,
        inst: Inst,
        end: End,
    ) -> Option<Val> {
        let ty = f.repr[v.index()];
        Some(match inst {
            Inst::Num(_) if matches!(ty, Repr::WORD | Repr::NUMERAL) => self.push(inst, ty),
            Inst::Binary(
                op @ (Bin::Add | Bin::Sub | Bin::Mul | Bin::Xor | Bin::Or | Bin::And),
                a,
                b,
            ) if ty == Repr::WORD => {
                let op = Inst::Binary(op, self.names[a.index()], self.names[b.index()]);
                let op = self.evaluate(op, ty);
                self.push(op, ty)
            }
            Inst::Binary(op, a, b)
                if op.compares()
                    && a.index() == 0
                    && matches!(end, End::Branch(test, ..) if test == v) =>
            {
                let sample = self.push(Inst::Num(i64::try_from(history.len()).ok()?), Repr::WORD);
                let test =
                    self.evaluate(Inst::Binary(op, sample, self.names[b.index()]), Repr::BOOL);
                self.push(test, Repr::BOOL)
            }
            Inst::Call(fun, args) if fun.index() == id && ty == Repr::WORD => {
                let &[arg] = f.args(args) else { return None };
                let Inst::Binary(Bin::Sub, a, b) = f.earlier(arg)? else {
                    return None;
                };
                if a.index() != 0 {
                    return None;
                }
                *history.get(history.len().checked_sub(number(f, b)?)?)?
            }
            _ => return None,
        })
    }
}
