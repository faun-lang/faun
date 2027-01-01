//! After copying a getter into a caller, its bounds check may be the
//! guard that brought us to it.
use super::Writer;
use crate::ssa::{Args, Bin, BlockId, End, Inst, Repr, Ssa, Val, narrow};

impl Writer {
    /// Forward edges reach every live block. Mark them as we go and
    /// close the gaps left by any branches we removed.
    pub(super) fn guards(&mut self) -> bool {
        let count = self.ssa.blocks.len();
        if count < 3 {
            return false;
        }
        self.answered();
        self.starts.clear();
        self.starts.resize(count, BlockId::default());
        self.names.clear();
        self.passed.clear();
        let mut next = 0;
        let mut code = 0;
        for i in 0..count {
            if i != 0 && self.starts[i].index() == 0 {
                continue;
            }
            if let End::Branch(_, yes, no) = self.ssa.blocks[i].end {
                self.arm(i, yes.index(), true);
                self.arm(i, no.index(), false);
            }
            code = self.keep(i, next, code);
            next += 1;
        }
        if next < count {
            self.ssa.code.truncate(code);
            self.ssa.blocks.truncate(next);
            for b in &mut self.ssa.blocks {
                b.end.each_target(|t| *t = self.starts[t.index()]);
            }
        }
        self.starts.clear();
        next < count
    }

    /// Skip a test that an earlier one already answered. In `xs.get(i)`, then
    /// some work, then `xs.set(i, x)`, the update then always happens, so the work
    /// can take the item out of the list.
    fn answered(&mut self) {
        let ssa = &self.ssa;
        let tests = ssa.blocks.iter().enumerate().filter_map(|(i, block)| {
            let (op, a, b, ..) = block.test(&ssa.code)?;
            (op == Bin::Lt).then_some((a, i, b))
        });
        self.tests.clear();
        self.tests.extend(tests);
        self.tests.sort_unstable();
        let mut first = 0;
        for i in 1..self.tests.len() {
            let [(a, before, b), (x, block, y)] = [first, i].map(|i| self.tests[i]);
            if a == x
                && self.ssa.same_bound(b, y)
                && let Some(answer) = self.ssa.answer(before, block)
                && let End::Branch(_, yes, no) = self.ssa.blocks[block].end
            {
                let to = if answer { yes } else { no };
                self.ssa.blocks[block].end = End::Jump(to, Args::default());
            } else {
                first = i;
            }
        }
    }

    fn keep(&mut self, i: usize, next: usize, code: usize) -> usize {
        let f = &mut self.ssa;
        let b = &mut f.blocks[i];
        b.end.each_target(|t| {
            if t.index() > i {
                self.starts[t.index()] = BlockId::new(1);
            }
        });
        self.starts[i] = BlockId::new(next);
        if i != next {
            let end = code + b.range().len();
            f.code.copy_within(b.range(), code);
            b.code = narrow(code)..narrow(end);
            f.blocks.swap(i, next);
        }
        f.blocks[next].range().end
    }

    /// The arm has only this predecessor, so we know how the test went.
    fn arm(&mut self, from: usize, arm: usize, taken: bool) {
        if let End::Branch(_, yes, no) = self.ssa.blocks[arm].end
            && let Some(same) = self.repeat(from, arm)
        {
            self.ssa.blocks[arm].end =
                End::Jump(if taken == same { yes } else { no }, Args::default());
        }
    }

    fn repeat(&mut self, from: usize, arm: usize) -> Option<bool> {
        let test = |i: usize| {
            let block = &self.ssa.blocks[i];
            let (op, a, b, ..) = block.test(&self.ssa.code)?;
            let mut code = block.range();
            code.next_back();
            Some((op, a, b, code))
        };
        let (op, a, b, first) = test(from)?;
        let (other, x, y, second) = test(arm)?;
        let floats = [a, b]
            .iter()
            .any(|v| self.ssa.repr[v.index()].ty() == Repr::DOUBLE.ty());
        let same = match (op, other) {
            (Bin::Ge, Bin::Lt) | (Bin::Lt, Bin::Ge) | (Bin::Le, Bin::Gt) | (Bin::Gt, Bin::Le)
                if !floats =>
            {
                false
            }
            (Bin::Eq, Bin::Ne) | (Bin::Ne, Bin::Eq) => false,
            _ if op == other && op.compares() => true,
            _ => return None,
        };
        self.number_edge(first.chain(second))?;
        let operands = |a: Val, b: Val| [self.names[a.index()], self.names[b.index()]];
        (operands(a, b) == operands(x, y)).then_some(same)
    }

    /// Give equal expressions along this edge the same name. Only a few
    /// values change names, so undo just those before the next edge.
    fn number_edge(&mut self, code: impl Iterator<Item = usize>) -> Option<()> {
        if self.names.is_empty() {
            self.names.extend((0..self.ssa.repr.len()).map(Val::new));
        }
        for v in self.passed.drain(..) {
            self.names[v.index()] = v;
        }
        self.seen.clear();
        for i in code {
            let (v, mut inst) = self.ssa.code[i];
            if v == Val::NONE
                || matches!(
                    inst,
                    Inst::Store(..)
                        | Inst::StoreBytes(..)
                        | Inst::Replace(..)
                        | Inst::MoveItem(..)
                        | Inst::Host(..)
                )
            {
                return None;
            }
            inst.rename(|x| self.names[x.index()]);
            if let Some(old) = self.seen.previous(v, inst, self.ssa.repr[v.index()]) {
                self.names[v.index()] = self.names[old.index()];
                self.passed.push(v);
            }
        }
        Some(())
    }
}

impl Ssa {
    /// Whether two values are the same number, or the length of the same list. A
    /// function can change the length of a list that it makes.
    fn same_bound(&self, a: Val, b: Val) -> bool {
        let fills = |list: Val| {
            let writes = |c: &(Val, Inst)| matches!(c.1, Inst::Store(to, ..) if to == list);
            self.code.iter().any(writes)
        };
        match (self.earlier(a), self.earlier(b)) {
            (Some(Inst::Num(m)), Some(Inst::Num(n))) => m == n,
            (Some(Inst::Length(x)), Some(Inst::Length(y))) => x == y && !fills(x),
            _ => a == b,
        }
    }

    /// The answer to the test of one block on every path from it to another.
    fn answer(&self, first: usize, second: usize) -> Option<bool> {
        const YES: u8 = 1;
        const NO: u8 = 2;
        let End::Branch(_, yes, no) = self.blocks[first].end else {
            return None;
        };
        // What the paths to each block say. Those around the first test say both.
        let mut paths = vec![0; second + 1];
        for (i, block) in self.blocks[..second].iter().enumerate() {
            let here = if i <= first { YES | NO } else { paths[i] };
            let mut end = block.end;
            end.each_target(|to| {
                if let Some(path) = paths.get_mut(to.index()) {
                    *path |= match (i == first, *to == yes, *to == no) {
                        (true, true, false) => YES,
                        (true, false, true) => NO,
                        _ => here,
                    };
                }
            });
        }
        match paths[second] {
            YES => Some(true),
            NO => Some(false),
            _ => None,
        }
    }
}

#[test]
fn a_write_can_change_the_length() {
    let mut out = Writer::default();
    let list = Val::new(0);
    let index = Val::new(1);
    out.ssa.repr.resize(6, Repr::WORD);
    out.ssa.code.extend([
        (Val::new(2), Inst::Length(list)),
        (Val::new(3), Inst::Length(list)),
        (Val::new(4), Inst::Store(list, index, index, 0)),
        (Val::new(5), Inst::Length(list)),
    ]);
    assert!(out.number_edge(0..2).is_some());
    assert_eq!(out.names[3], Val::new(2));
    assert!(out.number_edge(1..4).is_none());
    assert_eq!(out.names[3], Val::new(3));
}
