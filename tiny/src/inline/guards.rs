//! After copying a getter into a caller, its bounds check may be the
//! guard that brought us to it.
use super::Writer;
use crate::ssa::{Args, Bin, BlockId, End, Inst, Repr, Ssa, Val, narrow};

impl Writer {
    /// Each arm of a branch has exactly one predecessor. The test is
    /// therefore known in that block, even when the arm calls a getter.
    pub(super) fn guards(&mut self) -> bool {
        let f = &mut self.ssa;
        let mut changed = false;
        for i in 0..f.blocks.len() {
            let End::Branch(_, yes, no) = f.blocks[i].end else {
                continue;
            };
            for (arm, taken) in [(yes, true), (no, false)] {
                let j = arm.index();
                if let End::Branch(_, a, b) = f.blocks[j].end
                    && let Some(same) = repeat(f, i, j)
                {
                    f.blocks[j].end = End::Jump(if taken == same { a } else { b }, Args::default());
                    changed = true;
                }
            }
        }
        if changed {
            self.reachable();
        }
        changed
    }

    /// Forward edges alone reach every block that can run.
    fn reachable(&mut self) {
        let f = &mut self.ssa;
        let starts = &mut self.starts;
        starts.clear();
        starts.resize(f.blocks.len(), BlockId::default());
        let mut next = 0;
        let mut code = 0;
        for i in 0..f.blocks.len() {
            if i != 0 && starts[i].index() == 0 {
                continue;
            }
            let b = &mut f.blocks[i];
            b.end.each_target(|t| {
                if t.index() > i {
                    starts[t.index()] = BlockId::new(1);
                }
            });
            starts[i] = BlockId::new(next);
            let end = code + b.range().len();
            f.code.copy_within(b.range(), code);
            b.code = narrow(code)..narrow(end);
            code = end;
            f.blocks.swap(i, next);
            next += 1;
        }
        f.code.truncate(code);
        f.blocks.truncate(next);
        for b in &mut f.blocks {
            b.end.each_target(|t| *t = starts[t.index()]);
        }
        starts.clear();
    }
}

fn repeat(ssa: &Ssa, before: usize, arm: usize) -> Option<bool> {
    let test = |i: usize| {
        let block = &ssa.blocks[i];
        let End::Branch(test, ..) = block.end else {
            return None;
        };
        let (&(v, Inst::Binary(op, a, b)), code) = ssa.code[block.range()].split_last()? else {
            return None;
        };
        (v == test).then_some((op, a, b, code))
    };
    let (op, a, b, first) = test(before)?;
    let (other, x, y, second) = test(arm)?;
    let floats = [a, b]
        .iter()
        .any(|v| ssa.repr[v.index()].ty() == Repr::DOUBLE.ty());
    let same = match (op, other) {
        (Bin::Ge, Bin::Lt) | (Bin::Lt, Bin::Ge) if !floats => false,
        (Bin::Eq, Bin::Ne) | (Bin::Ne, Bin::Eq) => false,
        _ if op == other && op.compares() => true,
        _ => return None,
    };
    if first.len() > 24
        || second.len() > 16
        || first.iter().chain(second).any(|c| {
            matches!(
                c.1,
                Inst::Store(..) | Inst::Replace(..) | Inst::MoveItem(..) | Inst::Host(..)
            )
        })
    {
        return None;
    }
    let equal = |a, b| equivalent(ssa, (a, first), (b, second), 3);
    (equal(a, x) && equal(b, y)).then_some(same)
}

type Value<'a> = (Val, &'a [(Val, Inst)]);

/// Compare short chains of projections and index arithmetic.
fn equivalent(ssa: &Ssa, (a, left): Value<'_>, (b, right): Value<'_>, depth: u8) -> bool {
    if a == b {
        return true;
    }
    if depth == 0 || ssa.repr[a.index()] != ssa.repr[b.index()] {
        return false;
    }
    let find = |(v, code): Value<'_>| code.iter().rev().find(|c| c.0 == v).map(|c| c.1);
    let equal = |x, y| equivalent(ssa, (x, left), (y, right), depth - 1);
    match (find((a, left)), find((b, right))) {
        (Some(Inst::Length(x)), Some(Inst::Length(y))) => equal(x, y),
        (Some(Inst::Field(x, field)), Some(Inst::Field(y, other))) => field == other && x == y,
        (Some(Inst::Num(i)), Some(Inst::Num(j))) => i == j,
        (Some(Inst::Binary(op, a, b)), Some(Inst::Binary(other, x, y))) => {
            op == other && equal(a, x) && equal(b, y)
        }
        _ => false,
    }
}
