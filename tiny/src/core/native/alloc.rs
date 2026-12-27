//! Linear-scan register allocation. Blocks are in program order, so one
//! position numbers each instruction, and a value needs its location from its
//! definition to its last use. A use inside a loop of a value from outside it
//! counts until the loop ends. Each value has one location for its whole life.
use super::x86::{RAX, Rm};
use super::{ARGS, Code, FRAME, REGS, host};
use crate::Bin;
use crate::ssa::{Block, End, Inst, NONE, Ssa, Word, ix};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Loc {
    /// Nothing reads the value, or the block's branch computes it.
    None,
    Reg(u8),
    Xmm(u8),
    Slot(i32), // offset from rbp
    Const(Word),
}

impl Loc {
    pub(super) const fn rm(self) -> Rm {
        match self {
            Self::Reg(r) => Rm::Reg(r),
            Self::Slot(n) => Rm::Mem(super::x86::RBP, n),
            _ => panic!("expected a register or a frame slot"),
        }
    }
}

const FREE: u8 = u8::MAX;

#[derive(Clone, Copy)]
pub(super) struct Life {
    start: u32,
    pub(super) end: u32,
    weight: u32,
    pub(super) uses: u32,
    /// The block parameter that takes this value on an edge.
    to: u32,
    want: u8,
    float: bool,
}

const UNUSED: Life = Life {
    start: 0,
    end: 0,
    weight: 0,
    uses: 0,
    to: NONE,
    want: FREE,
    float: false,
};

/// The working state of the allocator, reused by the next function.
#[derive(Default)]
pub(super) struct Lives {
    pub(super) values: Vec<Life>,
    pub(super) locs: Vec<Loc>,
    /// The value in each register: 16 general registers, then 16 for doubles.
    owners: Vec<u32>,
    loops: Vec<(u32, u32)>,
    calls: Vec<Crossing>,
    /// Bytes of the frame below rbp.
    pub(super) frame: i32,
}

/// The total weight of the calls up to a position.
#[derive(Clone, Copy, Default)]
struct Crossing {
    at: u32,
    all: u32,
    user: u32,
}

/// Positions leave room between blocks for the moves on an edge.
pub(super) fn position(op: usize, block: usize) -> u32 {
    crate::ssa::id(op + 2 * block + 1)
}

impl Code {
    pub(super) fn allocate(&mut self, f: &Ssa) {
        self.measure(f);
        let lives = &mut self.lives;
        lives.locs.clear();
        lives.locs.resize(ix(f.values), Loc::None);
        lives.owners.clear();
        lives.owners.resize(32, NONE);
        lives.frame = 0;
        lives.params(f);
        for (i, block) in f.blocks.iter().enumerate() {
            for p in block.params() {
                lives.place(p, None);
            }
            let range = f.range(i);
            let last = self.last[i];
            for (at, &(v, inst)) in range.zip(f.code(i)) {
                if v == NONE || lives.values[ix(v)].uses == 0 {
                    continue;
                }
                if let Inst::Num(n) = inst {
                    lives.locs[ix(v)] = Loc::Const(n);
                } else if at == last && lives.values[ix(v)].uses == 1 && v == block.end.operand() {
                    // The end of the block reads a flag or rax directly.
                    if self.returns[i]
                        || matches!(block.end, End::Branch(..)) && !fused(inst, block)
                    {
                        lives.locs[ix(v)] = Loc::Reg(RAX);
                    } else if !fused(inst, block) {
                        lives.place(v, Some(inst));
                    }
                } else {
                    lives.place(v, Some(inst));
                }
            }
        }
    }

    fn measure(&mut self, f: &Ssa) {
        let lives = &mut self.lives;
        lives.values.clear();
        lives.values.resize(ix(f.values), UNUSED);
        lives.loops.clear();
        lives.calls.clear();
        lives.calls.push(Crossing::default());
        self.last.clear();
        for (i, block) in f.blocks.iter().enumerate() {
            let range = f.range(i);
            let start = position(range.start, i) - 1;
            if block.latch != 0 {
                let latch = ix(block.latch);
                lives
                    .loops
                    .push((start, position(f.range(latch).end, latch)));
            }
            for p in block.params() {
                lives.values[ix(p)].start = start;
            }
            let mut last = usize::MAX;
            for (at, &(v, inst)) in range.clone().zip(f.code(i)) {
                let pos = position(at, i);
                if v != NONE {
                    lives.values[ix(v)].start = pos;
                }
                if matches!(inst, Inst::Num(_)) {
                    continue;
                }
                last = at;
                lives.read(f, v, inst, pos);
            }
            self.last.push(last);
            let end = position(range.end, i);
            lives.leave(f, block, end);
            if lives.loops.last().is_some_and(|l| l.1 == end) {
                lives.loops.pop();
            }
        }
    }
}

/// Whether the branch at the end can use the flags of this comparison.
pub(super) fn fused(inst: Inst, block: &Block) -> bool {
    matches!(block.end, End::Branch(..))
        && matches!(inst, Inst::Binary(op, ..)
            if op.compares() || matches!(op, Bin::FCompare(1 | 2 | 5 | 6)))
}

impl Lives {
    fn weight(&self) -> u32 {
        1 << (3 * self.loops.len().min(5))
    }

    fn mark(&mut self, v: u32, pos: u32) {
        let weight = self.weight();
        let life = &mut self.values[ix(v)];
        life.uses += 1;
        life.weight = life.weight.saturating_add(weight);
        let end = self
            .loops
            .iter()
            .find(|l| l.0 > life.start)
            .map_or(pos, |l| l.1);
        life.end = life.end.max(end);
    }

    fn read(&mut self, f: &Ssa, v: u32, inst: Inst, pos: u32) {
        f.inputs(inst, |x| self.mark(x, pos));
        match inst {
            Inst::Call(target, run) => {
                let weight = self.weight();
                let mut sum = *self.calls.last().unwrap();
                sum.at = pos;
                let clobbers = host::clobbers(ix(target));
                if clobbers.count_ones() > 6 {
                    sum.all = sum.all.saturating_add(weight);
                }
                if clobbers >> 16 != 0 {
                    sum.user = sum.user.saturating_add(weight);
                }
                self.calls.push(sum);
                for (&x, &r) in f.operands(run).iter().zip(&REGS[..ARGS]) {
                    self.values[ix(x)].want = r;
                }
            }
            Inst::Binary(op, a, b) if op.floating() => {
                if op != Bin::Float {
                    self.values[ix(a)].float = true;
                    self.values[ix(b)].float = true;
                }
                if !matches!(op, Bin::FCompare(_)) {
                    self.values[ix(v)].float = true;
                }
            }
            _ => {}
        }
    }

    fn leave(&mut self, f: &Ssa, block: &Block, pos: u32) {
        let (to, values) = match block.end {
            End::Return(v) | End::Branch(v, ..) => return self.mark(v, pos),
            End::ReturnPair(a, b) => {
                self.mark(a, pos);
                return self.mark(b, pos);
            }
            End::Jump(to, a) => (to, [a, NONE, NONE]),
            End::Pair(to, a, b) => (to, [a, b, NONE]),
            End::Triple(to, a, b, c) => (to, [a, b, c]),
        };
        for (p, v) in f.blocks[ix(to)].params().zip(values) {
            self.mark(v, pos);
            let float = self.values[ix(v)].float;
            self.values[ix(v)].to = p;
            self.values[ix(p)].float |= float;
        }
    }

    fn crossings(&self, life: Life) -> Crossing {
        let before = |pos| self.calls[self.calls.partition_point(|c| c.at < pos).max(1) - 1];
        let (a, b) = (before(life.start + 1), before(life.end));
        Crossing {
            at: 0,
            all: b.all.saturating_sub(a.all),
            user: b.user.saturating_sub(a.user),
        }
    }

    fn params(&mut self, f: &Ssa) {
        for p in 0..f.arity {
            let i = ix(p);
            let life = self.values[i];
            if life.uses == 0 {
                continue;
            }
            if i < ARGS {
                self.values[i].want = REGS[i];
            } else {
                self.locs[i] = Loc::Slot(incoming(i));
            }
            self.place(p, None);
        }
    }

    fn place(&mut self, v: u32, inst: Option<Inst>) {
        let life = self.values[ix(v)];
        if life.uses == 0 {
            return;
        }
        let crossed = self.crossings(life);
        let float = life.float && crossed.user == 0;
        // Saving a register around every call can cost more than a frame slot.
        if !float && 2 * u64::from(crossed.all) > u64::from(life.weight) + 4 {
            return self.spill(v);
        }
        let taken = |lives: &Self, r: u8| {
            let owner = lives.owners[usize::from(r)];
            owner != NONE && lives.values[ix(owner)].end > life.start
        };
        let mut hints = [life.want, FREE, FREE, FREE];
        if life.to != NONE {
            hints[1] = self.values[ix(life.to)].want;
            hints[2] = self.home(life.to);
        }
        if let Some(Inst::Binary(_, a, _) | Inst::Read(a, _)) = inst {
            hints[3] = self.home(a);
        }
        let class = match (float, crossed.all) {
            (true, _) => DOUBLES,
            (_, 0) => ORDER,
            _ => CROSSING,
        };
        let hint = hints
            .into_iter()
            .find(|&r| r != FREE && (r >= 16) == float && !taken(self, r));
        let found = hint.or_else(|| class.iter().copied().find(|&r| !taken(self, r)));
        let r = if let Some(r) = found {
            r
        } else {
            let (weight, r) = class
                .iter()
                .map(|&r| (self.values[ix(self.owners[usize::from(r)])].weight, r))
                .min()
                .unwrap();
            if weight >= life.weight {
                return self.spill(v);
            }
            self.spill(self.owners[usize::from(r)]);
            r
        };
        self.owners[usize::from(r)] = v;
        self.locs[ix(v)] = if float { Loc::Xmm(r - 16) } else { Loc::Reg(r) };
        if life.to != NONE && self.values[ix(life.to)].want == FREE {
            self.values[ix(life.to)].want = r;
        }
    }

    fn home(&self, v: u32) -> u8 {
        match self.locs[ix(v)] {
            Loc::Reg(r) if r != RAX => r,
            Loc::Xmm(r) => r + 16,
            _ => FREE,
        }
    }

    fn spill(&mut self, v: u32) {
        if matches!(self.locs[ix(v)], Loc::Slot(_)) {
            return; // a parameter can stay where the caller put it
        }
        self.frame += 8;
        self.locs[ix(v)] = Loc::Slot(-self.frame);
    }
}

/// Where the caller leaves parameter `i` when the registers run out.
pub(super) fn incoming(i: usize) -> i32 {
    FRAME + 8 * i32::try_from(i - ARGS).unwrap()
}

// Argument registers come last, so that values headed for a call find them free.
const ORDER: &[u8] = &[8, 9, 10, 11, 3, 12, 13, 1, 2, 6, 7];
// Host helpers leave the first three alone more often than the others.
const CROSSING: &[u8] = &[3, 12, 13, 8, 9, 10, 11, 1, 2, 6, 7];
const DOUBLES: &[u8] = &[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31];
