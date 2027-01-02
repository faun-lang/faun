//! After copying a getter into a caller, its bounds check may be the
//! guard that brought us to it.
use super::Writer;
use crate::ssa::{Args, Bin, BlockId, End, Inst, Ssa, Val, narrow};

impl Bin {
    /// The possible orderings of two integers, one bit for each of less,
    /// equal and greater. A test holds if it accepts every possibility.
    const fn outcomes(self) -> u8 {
        match self {
            Self::Lt => 1,
            Self::Eq => 2,
            Self::Gt => 4,
            Self::Le => 3,
            Self::Ne => 5,
            Self::Ge => 6,
            _ => 0,
        }
    }

    const fn given(self, fact: Self) -> Option<bool> {
        let (test, possible) = (self.outcomes(), fact.outcomes());
        if test == 0 || possible == 0 {
            return None;
        }
        match test & possible {
            0 => Some(false),
            accepted if accepted == possible => Some(true),
            _ => None,
        }
    }
}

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
        let mut compared = 0;
        let mut trim = false;
        for i in 0..count {
            if self.ssa.unreached(i) {
                trim = true;
                continue;
            }
            if let End::Branch(_, yes, no) = self.ssa.blocks[i].end {
                if let Some(answer) = self.ssa.answer(i, &mut compared) {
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
            && let Some(answer) = self.repeat(from, arm, taken)
        {
            self.ssa.blocks[arm].end = End::Jump(if answer { yes } else { no }, Args::default());
        }
    }

    fn repeat(&mut self, from: usize, arm: usize, taken: bool) -> Option<bool> {
        let test = |i: usize| {
            let block = &self.ssa.blocks[i];
            let (op, a, b, ..) = block.test(&self.ssa.code)?;
            let mut code = block.range();
            code.next_back();
            Some((op, a, b, code))
        };
        let (op, a, b, first) = test(from)?;
        let (other, x, y, second) = test(arm)?;
        // A NaN can make both disjoint inequalities false.
        let answer = if [a, b].iter().any(|v| self.ssa.repr[v.index()].float()) {
            match (op, other) {
                (Bin::Eq, Bin::Ne) | (Bin::Ne, Bin::Eq) => !taken,
                _ if op == other => taken,
                _ => return None,
            }
        } else {
            other.given(op.on_edge(taken))?
        };
        self.number_edge(first.chain(second))?;
        let operands = |a: Val, b: Val| [self.names[a.index()], self.names[b.index()]];
        (operands(a, b) == operands(x, y)).then_some(answer)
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
    fn answer(&self, block: usize, compared: &mut u64) -> Option<bool> {
        let (test, a, b, ..) = self.blocks[block].test(&self.code)?;
        let seen = *compared & a.bit() != 0;
        *compared |= a.bit() | b.bit();
        if !seen || self.repr[a.index()].float() || self.repr[b.index()].float() {
            return None;
        }
        self.path(block).find_map(|(from, to)| {
            let (op, x, y, yes, no) = self.blocks[from].test(&self.code)?;
            if yes == no || x != a && y != a {
                return None;
            }
            let other = if a == x { y } else { x };
            let fact = op.on_edge(yes.index() == to).swap_if(x != a);
            let result = test.given(fact)?;
            (b == other
                || self.repr[b.index()] == self.repr[other.index()] && self.same_bound(b, other))
            .then_some(result)
        })
    }
}

#[test]
fn a_write_can_change_the_length() {
    let mut out = Writer::default();
    let list = Val::new(0);
    let index = Val::new(1);
    out.ssa.repr.resize(6, crate::ssa::Repr::WORD);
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

#[test]
fn comparisons_on_both_arms() {
    use Bin::{Eq, Ge, Gt, Le, Lt, Ne};
    let tests = [Eq, Ne, Lt, Le, Gt, Ge];
    let holds = |op, x| match op {
        Eq => x == 0,
        Ne => x != 0,
        Lt => x < 0,
        Le => x <= 0,
        Gt => x > 0,
        Ge => x >= 0,
        _ => unreachable!(),
    };
    for guard in tests {
        for (taken, swapped) in [(true, true), (true, false), (false, true), (false, false)] {
            let fact = guard.on_edge(taken).swap_if(swapped);
            for test in tests {
                let mut possible = (-1_i32..=1).filter(|&x| holds(guard, x) == taken);
                let answer = |x: i32| holds(test, if swapped { -x } else { x });
                let first = answer(possible.next().unwrap());
                let known = possible.all(|x| answer(x) == first);
                assert_eq!(test.given(fact), known.then_some(first));
            }
        }
    }
}
