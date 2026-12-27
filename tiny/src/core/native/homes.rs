//! Give each value one home for its whole life in a single backward walk.
//! The first use met is the last to run, so a register is taken there and
//! is free again above the definition. A bit mask holds the free registers.
use super::{ARG_NAT, ARGS, COUNT, End, Inst, REGS, Ssa, returning, wide};
use crate::Bin;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Loc {
    /// Nothing reads the value.
    #[default]
    None,
    Reg(u8),
    Xmm(u8),
    /// An offset from rbp.
    Slot(i32),
    /// A constant that fits an instruction.
    Num(i32),
    /// An index in the larger constants.
    Wide(u32),
}
const _: () = assert!(size_of::<Loc>() == 8);

/// Masks and owners number 16 general registers, then 16 for doubles.
impl Loc {
    fn register(self) -> Option<u8> {
        match self {
            Self::Reg(r) => Some(r),
            Self::Xmm(x) => Some(x + 16),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Home {
    loc: Loc,
    uses: u32,
    /// Registers of other values that live across this call.
    live: u32,
    hint: u8,
    double: bool,
}

struct Loop {
    /// Values below the header's first parameter come from outside.
    first: usize,
    header: usize,
    /// Registers used since the end of the loop.
    touched: u32,
    /// How many calls come after the loop.
    calls: usize,
}

#[derive(Default)]
pub(super) struct Homes {
    values: Vec<Home>,
    pub(super) wide: Vec<i64>,
    owners: [usize; 32],
    free: u32,
    loops: Vec<Loop>,
    calls: Vec<usize>,
    pub(super) frame: i32,
}

const DOUBLES: u32 = 0xfffc << 16; // xmm0 and xmm1 are scratch
const WORDS: u32 = {
    let (mut mask, mut i) = (0, 0);
    while i < REGS.len() {
        mask |= 1 << REGS[i];
        i += 1;
    }
    mask
};

/// Where the caller puts an argument.
pub(super) fn argument(i: usize) -> Loc {
    REGS[..ARGS].get(i).map_or_else(
        || Loc::Slot(16 + 8 * i32::try_from(i - ARGS).unwrap()),
        |&r| Loc::Reg(r),
    )
}

impl Homes {
    pub(super) fn loc(&self, v: usize) -> Loc {
        self.values[v].loc
    }

    pub(super) fn uses(&self, v: usize) -> u32 {
        self.values[v].uses
    }

    pub(super) fn live(&self, call: usize) -> u32 {
        self.values[call].live
    }

    /// Put the first values in the registers that arguments use.
    pub(super) fn fixed(&mut self) {
        self.values.clear();
        self.values.extend(REGS.map(|r| Home {
            loc: Loc::Reg(r),
            ..Home::default()
        }));
    }

    /// Also find the blocks that return. Return how many times to expand recursive calls in place.
    pub(super) fn assign(&mut self, id: usize, f: &Ssa, returns: &mut [bool]) -> usize {
        self.values.clear();
        self.values.resize(f.values, Home::default());
        self.free = WORDS | DOUBLES;
        self.frame = 0;
        self.wide.clear();
        self.calls.clear();
        for i in 0..f.arity {
            match argument(i) {
                Loc::Reg(r) => self.values[i].hint = r,
                slot => self.values[i].loc = slot,
            }
        }
        for &(v, inst) in &f.code {
            if let Inst::Num(n) = inst {
                self.values[v].loc = if let Ok(n) = i32::try_from(n) {
                    Loc::Num(n)
                } else {
                    self.wide.push(n);
                    Loc::Wide(u32::try_from(self.wide.len() - 1).unwrap())
                };
            } else if let Inst::Binary(op, a, b) = inst
                && op.floating()
            {
                if op != Bin::Float {
                    self.values[wide(a)].double = true;
                    self.values[wide(b)].double = true;
                }
                self.values[v].double = !matches!(op, Bin::FCompare(_));
            }
        }
        // Expanding a recursive constructor would duplicate the allocation path.
        let (mut copies, mut calls) = (4, 0);
        // Parameters are numbered just before the values that follow them.
        let mut first = f.values;
        for (i, block) in f.blocks.iter().enumerate().rev() {
            returns[i] = returning(f, i, returns);
            self.leave(f, &block.end, i, returns[i]);
            for &(v, inst) in f.code[block.range()].iter().rev() {
                if let Inst::Num(_) = inst {
                    first = v;
                    continue;
                }
                if v != usize::MAX {
                    self.release(v);
                    first = v;
                }
                if let Inst::Binary(_, a, b) = inst {
                    self.read(wide(a), self.register(v));
                    self.read(wide(b), 0);
                    continue;
                }
                if let Inst::Call(target, args) = inst {
                    calls += usize::from(target == id);
                    if target < ARG_NAT || target == COUNT {
                        self.keep_doubles();
                    }
                    self.values[v].live = !self.free & WORDS;
                    self.calls.push(v);
                    for (i, &x) in args.get(&f.operands).iter().enumerate() {
                        if let Some(&r) = REGS[..ARGS].get(i) {
                            self.want(x, r);
                        }
                        self.read(x, 0);
                    }
                    continue;
                }
                if matches!(inst, Inst::Field(..) | Inst::Alloc(..)) {
                    copies = 0;
                }
                inst.inputs(&f.operands, |x| self.read(x, 0));
            }
            if let Some(p) = block.param {
                (p..first).for_each(|p| self.release(p));
                first = p;
            }
            if self.loops.last().is_some_and(|l| l.header == i) {
                self.loops.pop();
            }
        }
        if calls > 2 { copies.min(1) } else { copies }
    }

    // Values passed to a parameter try to share its register.
    fn leave(&mut self, f: &Ssa, end: &End, index: usize, returns: bool) {
        // The last instruction can leave its result in rax for the return.
        if returns
            && let Some(&(v, inst)) = f.code[f.blocks[index].range()].last()
            && v == end.operand()
            && !matches!(inst, Inst::Num(_))
        {
            self.values[v].loc = Loc::Reg(0);
        }
        let (to, values) = match *end {
            End::Return(v) | End::Branch(v, ..) => return self.read(v, 0),
            End::ReturnPair(a, b) => {
                self.read(a, 0);
                return self.read(b, 0);
            }
            End::Jump(to, a) => (to, [a, usize::MAX, usize::MAX]),
            End::Pair(to, a, b) => (to, [a, b, usize::MAX]),
            End::Triple(to, a, b, c) => (to, [a, b, c]),
        };
        let first = f.blocks[to].param.unwrap();
        if to < index {
            self.loops.push(Loop {
                first,
                header: to,
                touched: !self.free,
                calls: self.calls.len(),
            });
        }
        for (p, v) in (first..).zip(values).take_while(|x| x.1 != usize::MAX) {
            if returns {
                self.read(v, 0);
                continue;
            }
            let double = self.values[p].double | self.values[v].double;
            self.values[p].double = double;
            self.values[v].double = double;
            self.read(v, self.register(p));
            if self.values[p].loc == Loc::None {
                self.want(p, self.register(v));
            }
        }
    }

    fn register(&self, v: usize) -> u8 {
        self.values[v].loc.register().unwrap_or(0)
    }

    fn want(&mut self, v: usize, r: u8) {
        if self.values[v].hint == 0 {
            self.values[v].hint = r;
        }
    }

    fn release(&mut self, v: usize) {
        if let Some(r) = self.values[v].loc.register() {
            self.free |= 1 << r;
        }
    }

    #[inline]
    fn read(&mut self, v: usize, near: u8) {
        let home = &mut self.values[v];
        home.uses += 1;
        if home.loc == Loc::None {
            self.take(v, near);
        }
    }

    fn take(&mut self, v: usize, near: u8) {
        let Home { hint, double, .. } = self.values[v];
        let class = if double { DOUBLES } else { WORDS };
        // A value from outside a loop stays in its register until the loop
        // ends, so nothing later in the loop can have used that register.
        let outside = self.loops.iter().find(|l| v < l.first);
        let open = class & self.free & !outside.map_or(0, |l| l.touched);
        let calls = outside.map_or(self.calls.len(), |l| l.calls);
        let r = if open >> near & 1 != 0 {
            near
        } else if open >> hint & 1 != 0 {
            hint
        } else if open != 0 {
            31 - u8::try_from(open.leading_zeros()).unwrap()
        } else {
            return self.spill(v);
        };
        self.values[v].loc = if r < 16 {
            Loc::Reg(r)
        } else {
            Loc::Xmm(r - 16)
        };
        self.owners[usize::from(r)] = v;
        self.free &= !(1 << r);
        for &call in &self.calls[calls..] {
            self.values[call].live |= (1 << r) & WORDS;
        }
        for l in &mut self.loops {
            l.touched |= 1 << r;
        }
    }

    fn spill(&mut self, v: usize) {
        self.frame += 8;
        self.values[v].loc = Loc::Slot(-self.frame);
    }

    // Faun functions can change every register for doubles.
    fn keep_doubles(&mut self) {
        let mut held = DOUBLES & !self.free;
        while held != 0 {
            let r = held.trailing_zeros();
            self.spill(self.owners[r as usize]);
            held &= held - 1;
        }
        self.free |= DOUBLES;
        for l in &mut self.loops {
            l.touched |= DOUBLES;
        }
    }
}
