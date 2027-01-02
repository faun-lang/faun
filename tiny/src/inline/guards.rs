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
        self.ssa.start_paths();
        self.names.clear();
        self.passed.clear();
        let mut trim = false;
        for i in 0..count {
            if self.ssa.unreached(i) {
                trim = true;
                continue;
            }
            if let End::Branch(_, yes, no) = self.ssa.blocks[i].end {
                if let Some(answer) = self.ssa.answer(i) {
                    let to = if answer { yes } else { no };
                    self.ssa.blocks[i].end = End::Jump(to, Args::default());
                } else {
                    self.arm(i, yes.index(), true);
                    self.arm(i, no.index(), false);
                }
            }
            let mut end = self.ssa.blocks[i].end;
            end.each_target(|to| self.ssa.edge(i, to.index()));
        }
        if trim {
            self.compact_blocks();
        }
        trim
    }

    fn compact_blocks(&mut self) {
        let f = &mut self.ssa;
        self.starts.clear();
        let (mut next, mut code) = (0, 0);
        for i in 0..f.blocks.len() {
            self.starts.push(BlockId::new(next));
            if f.unreached(i) {
                continue;
            }
            if i != next {
                let end = code + f.blocks[i].range().len();
                f.code.copy_within(f.blocks[i].range(), code);
                f.blocks[i].code = narrow(code)..narrow(end);
                f.blocks.swap(i, next);
            }
            code = f.blocks[next].range().end;
            next += 1;
        }
        f.code.truncate(code);
        f.blocks.truncate(next);
        for b in &mut f.blocks {
            b.end.each_target(|t| *t = self.starts[t.index()]);
        }
        self.starts.clear();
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

    /// The check in `xs.set(i, x)` can have been answered by `xs.get(i)`.
    fn answer(&self, i: usize) -> Option<bool> {
        let (Bin::Lt, index, bound, ..) = self.blocks[i].test(&self.code)? else {
            return None;
        };
        self.path(i).find_map(|(from, to)| {
            let (Bin::Lt, x, y, yes, no) = self.blocks[from].test(&self.code)? else {
                return None;
            };
            (yes != no && x == index && self.same_bound(y, bound)).then_some(yes.index() == to)
        })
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
