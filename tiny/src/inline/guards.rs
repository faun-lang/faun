//! After copying a getter into a caller, its bounds check may be the
//! guard that brought us to it.
use super::Writer;
use crate::ssa::{Args, Bin, BlockId, End, Inst, Repr, Val, narrow};

impl Writer {
    /// Forward edges reach every live block. Mark them as we go and
    /// close the gaps left by any branches we removed.
    pub(super) fn guards(&mut self) -> bool {
        let count = self.ssa.blocks.len();
        if count < 3 {
            return false;
        }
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
            let End::Branch(test, ..) = block.end else {
                return None;
            };
            let mut code = block.range();
            let (v, Inst::Binary(op, a, b)) = self.ssa.code[code.next_back()?] else {
                return None;
            };
            (v == test).then_some((op, a, b, code))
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
                    Inst::Store(..) | Inst::Replace(..) | Inst::MoveItem(..) | Inst::Host(..)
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
