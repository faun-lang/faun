//! Linear-scan register allocation. Blocks are in program order and control
//! only moves forward, so a value needs its location from its definition to
//! its last use. It has one location for its whole life. Calls between
//! functions preserve nothing, so a value that lives across one has a frame
//! slot. Calls into the runtime preserve every register given out here.
use crate::ssa::{Bin, End, Inst, Kind, NONE, Run, Ssa, id, ix};
use crate::x86::{RAX, RSP, Rm};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Loc {
    /// Nothing reads the value.
    None,
    Reg(u8),
    Xmm(u8),
    /// An offset from rsp.
    Slot(i32),
    /// An index in the constants.
    Const(u64),
    /// Where arguments go when the registers run out.
    Spill(u32),
}

/// Arguments and results.
pub(crate) const ARGS: [u8; 8] = [7, 6, 2, 1, 8, 9, 10, 11];
// Argument registers come last, so that values headed for a call find them free.
const WORDS: &[u8] = &[3, 5, 12, 13, 11, 10, 9, 8, 1, 2, 6, 7];
const DOUBLES: &[u8] = &[18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31];
const FREE: u8 = u8::MAX;

#[derive(Clone, Copy)]
struct Life {
    start: u32,
    end: u32,
    uses: u32,
    /// The block parameter that takes this value on an edge.
    to: u32,
    want: u8,
    float: bool,
}

const UNUSED: Life = Life {
    start: 0,
    end: 0,
    uses: 0,
    to: NONE,
    want: FREE,
    float: false,
};

/// The working state of the allocator, reused by the next function.
#[derive(Default)]
pub(crate) struct Alloc {
    values: Vec<Life>,
    pub(crate) locs: Vec<Loc>,
    /// The value in each register: 16 general registers, then 16 for doubles.
    owners: Vec<u32>,
    calls: Vec<u32>,
    /// Bytes of the frame. The first ones hold arguments for the runtime.
    pub(crate) frame: i32,
}

pub(crate) fn argument(i: usize) -> Loc {
    ARGS.get(i).map_or_else(
        || Loc::Spill(crate::runtime::SPILL + 8 * id(i - ARGS.len())),
        |&r| Loc::Reg(r),
    )
}

impl Loc {
    pub(crate) fn rm(self) -> Rm {
        match self {
            Self::Reg(r) => Rm::Reg(r),
            Self::Slot(n) => Rm::Mem(RSP, n),
            Self::Spill(at) => Rm::At(at),
            _ => panic!("expected a register or memory"),
        }
    }
}

// Two positions for each instruction: operands are read at the even one, and
// results appear at the odd one. Each block has a position of its own.
fn position(op: usize, block: usize) -> u32 {
    id(2 * (op + block))
}

/// The most words that a runtime call needs in memory.
fn area(f: &Ssa, inst: Inst) -> u32 {
    match inst {
        Inst::Host(_, run, n) => run.len.max(n),
        Inst::List(_, run, _) => run.len + 1,
        _ => 0,
    }
    .max(u32::from(f.arity == NONE))
}

/// Whether the code for an instruction reads operands after it has started to
/// write results.
const fn late(inst: Inst) -> bool {
    matches!(inst, Inst::List(..) | Inst::Host(..))
}

impl Alloc {
    pub(crate) fn run(&mut self, f: &Ssa) {
        self.measure(f);
        self.locs.clear();
        self.locs.resize(f.kinds.len(), Loc::None);
        self.owners.clear();
        self.owners.resize(32, NONE);
        for p in 0..f.arity {
            if ix(p) < ARGS.len() {
                self.values[ix(p)].want = ARGS[ix(p)];
            }
            self.place(p, NONE);
        }
        for (i, block) in f.blocks.iter().enumerate() {
            for p in block.params() {
                self.place(p, NONE);
            }
            for &(v, inst) in &f.code[f.range(i)] {
                if let Inst::Num(n) = inst {
                    self.locs[ix(v)] = Loc::Const(f.words[ix(n)]);
                    continue;
                }
                let near = match inst {
                    Inst::Bin(_, a, _) | Inst::Nat(_, a, _) | Inst::ToNat(a) | Inst::Low(a) => a,
                    _ => NONE,
                };
                for v in v..v.wrapping_add(Ssa::results(v, inst)) {
                    self.place(v, near);
                }
            }
        }
    }

    fn measure(&mut self, f: &Ssa) {
        self.values.clear();
        self.values.resize(f.kinds.len(), UNUSED);
        self.calls.clear();
        let mut words = 0;
        for (i, block) in f.blocks.iter().enumerate() {
            let range = f.range(i);
            let start = position(range.start, i);
            for p in block.params() {
                self.values[ix(p)].start = start;
            }
            for at in range.clone() {
                let (v, inst) = f.code[at];
                let pos = position(at, i) + 2;
                for v in v..v.wrapping_add(Ssa::results(v, inst)) {
                    self.values[ix(v)].start = pos + 1;
                }
                let read = if late(inst) { pos + 2 } else { pos };
                f.inputs(inst, |v, _| self.mark(v, read));
                match inst {
                    Inst::Call(_, run, n) => {
                        self.calls.push(pos);
                        self.wants(f, run);
                        for (v, &r) in (v..v + n).zip(&ARGS) {
                            self.values[ix(v)].want = r;
                        }
                    }
                    Inst::Bin(op, a, b) => self.float(op, v, a, b),
                    _ => words = words.max(area(f, inst)),
                }
            }
            self.leave(f, block.end, position(range.end, i) + 2);
        }
        self.frame = 8 * i32::try_from(words).unwrap();
    }

    fn mark(&mut self, v: u32, pos: u32) {
        let life = &mut self.values[ix(v)];
        life.uses += 1;
        life.end = life.end.max(pos);
    }

    fn wants(&mut self, f: &Ssa, run: Run) {
        for (&v, &r) in f.args(run).iter().zip(&ARGS) {
            self.values[ix(v)].want = r;
        }
    }

    fn float(&mut self, op: Bin, v: u32, a: u32, b: u32) {
        if op.floats() {
            self.values[ix(a)].float = true;
            self.values[ix(b)].float = true;
        }
        if op == Bin::Float || op.floats() && op != Bin::Canon {
            self.values[ix(v)].float = true;
        }
    }

    fn leave(&mut self, f: &Ssa, end: End, pos: u32) {
        match end {
            End::Open | End::Stop => {}
            End::Branch(cond, ..) => {
                self.mark(cond.a, pos);
                self.mark(cond.b, pos);
            }
            End::Return(run) | End::Tail(_, run) => {
                f.args(run).iter().for_each(|&v| self.mark(v, pos));
                self.wants(f, run);
            }
            End::Again(run) => {
                for (p, &v) in (0..).zip(f.args(run)) {
                    self.mark(v, pos);
                    self.values[ix(v)].to = p;
                }
            }
            End::Jump(to, run) => {
                for (p, &v) in f.blocks[ix(to)].params().zip(f.args(run)) {
                    self.mark(v, pos);
                    self.values[ix(v)].to = p;
                    let float = self.values[ix(v)].float;
                    self.values[ix(p)].float |= float;
                }
            }
        }
    }

    fn crosses(&self, life: Life) -> bool {
        let next = self.calls.partition_point(|&c| c < life.start);
        self.calls.get(next).is_some_and(|&c| c < life.end)
    }

    fn place(&mut self, v: u32, near: u32) {
        let life = self.values[ix(v)];
        if life.uses == 0 {
            return;
        }
        if self.crosses(life) {
            return self.spill(v);
        }
        let taken = |s: &Self, r: u8| {
            let owner = s.owners[usize::from(r)];
            owner != NONE && s.values[ix(owner)].end > life.start
        };
        let mut hints = [life.want, FREE, FREE, FREE];
        if life.to != NONE {
            hints[1] = self.home(life.to);
            hints[2] = self.values[ix(life.to)].want;
        }
        if near != NONE {
            hints[3] = self.home(near);
        }
        let class = if life.float { DOUBLES } else { WORDS };
        let usable = |r: u8| r != FREE && (r >= 16) == life.float && !taken(self, r);
        let found = (hints.into_iter().find(|&r| usable(r)))
            .or_else(|| class.iter().copied().find(|&r| usable(r)));
        let r = found.unwrap_or_else(|| {
            // Whatever is needed last gives way.
            let last = |&r: &u8| self.values[ix(self.owners[usize::from(r)])].end;
            class.iter().copied().max_by_key(last).unwrap()
        });
        if found.is_none() {
            let owner = self.owners[usize::from(r)];
            if self.values[ix(owner)].end <= life.end {
                return self.spill(v);
            }
            self.spill(owner);
        }
        self.owners[usize::from(r)] = v;
        self.locs[ix(v)] = if life.float {
            Loc::Xmm(r - 16)
        } else {
            Loc::Reg(r)
        };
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
        self.locs[ix(v)] = Loc::Slot(self.frame);
        self.frame += 8;
    }
}

/// Whether a value is a natural that may be large.
pub(crate) fn large(f: &Ssa, v: u32) -> bool {
    f.kinds[ix(v)] == Kind::Nat || f.constant(v).is_some_and(|n| n >> 63 == 1)
}
