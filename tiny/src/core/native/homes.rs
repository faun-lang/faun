//! Give each value one home for its whole life in a single backward walk.
//! The first use met is the last to run, so a register is taken there and
//! is free again above the definition. A bit mask holds the free registers.
use super::{ARGS, REGS, returning};
use crate::ssa::{End, Host, Inst, Repr, Ssa, Val, wide};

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
    const fn register(self) -> Option<u8> {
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
    live: u16,
    hint: u8,
    double: bool,
}

const _: () = assert!(size_of::<Home>() == 16);

struct Loop {
    /// Values below the header's first parameter come from outside.
    first: Val,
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
    owners: [Val; 32],
    free: u32,
    loops: Vec<Loop>,
    calls: Vec<Val>,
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
    pub(super) fn loc(&self, v: Val) -> Loc {
        self.values[v.index()].loc
    }

    pub(super) fn double(&self, v: Val) -> bool {
        self.values[v.index()].double
    }

    pub(super) fn uses(&self, v: Val) -> u32 {
        self.values[v.index()].uses
    }

    pub(super) fn live(&self, call: Val) -> u32 {
        u32::from(self.values[call.index()].live)
    }

    /// Put the first values in the registers that arguments use.
    pub(super) fn fixed(&mut self) {
        self.values.clear();
        self.values.extend(REGS.map(|r| Home {
            loc: Loc::Reg(r),
            ..Home::default()
        }));
    }

    /// Also find the blocks that return.
    pub(super) fn assign(&mut self, f: &Ssa, returns: &mut [bool]) {
        self.values.clear();
        self.values.extend(f.repr.iter().map(|&ty| Home {
            double: ty == Repr::DOUBLE,
            ..Home::default()
        }));
        self.free = WORDS | DOUBLES;
        self.frame = 0;
        self.wide.clear();
        self.calls.clear();
        for i in 0..f.arity() {
            match argument(i) {
                Loc::Reg(r) => self.values[i].hint = r,
                slot => self.values[i].loc = slot,
            }
        }
        for &(v, inst) in &f.code {
            if let Inst::Num(n) = inst {
                self.values[v.index()].loc = if let Ok(n) = i32::try_from(n) {
                    Loc::Num(n)
                } else {
                    self.wide.push(n);
                    Loc::Wide(u32::try_from(self.wide.len() - 1).unwrap())
                };
            }
        }
        for (i, block) in f.blocks.iter().enumerate().rev() {
            returns[i] = returning(f, i, returns);
            self.leave(f, i, returns[i]);
            for &(v, inst) in f.code[block.range()].iter().rev() {
                if let Inst::Num(_) = inst {
                    continue;
                }
                if v != Val::NONE {
                    self.release(v);
                }
                if let Inst::Binary(_, a, b) = inst {
                    self.read(a, self.register(v));
                    self.read(b, 0);
                    continue;
                }
                if let Inst::Call(_, args) | Inst::Host(_, args) = inst {
                    if matches!(inst, Inst::Call(..) | Inst::Host(Host::Count, _)) {
                        self.keep_doubles();
                    }
                    self.values[v.index()].live = u16::try_from(!self.free & WORDS).unwrap();
                    self.calls.push(v);
                    for (i, &x) in f.args(args).iter().enumerate() {
                        if let Some(&r) = REGS[..ARGS].get(i) {
                            self.want(x, r);
                        }
                        self.read(x, 0);
                    }
                    continue;
                }
                inst.inputs(&f.operands, |x| self.read(x, 0));
            }
            // Nothing needs a register above the entry block.
            if i > 0 {
                block.params().for_each(|p| self.release(p));
            }
            if self.loops.last().is_some_and(|l| l.header == i) {
                self.loops.pop();
            }
        }
    }

    // Values passed to a parameter try to share its register.
    fn leave(&mut self, f: &Ssa, index: usize, returns: bool) {
        let block = &f.blocks[index];
        let (to, values) = match block.end {
            End::Branch(v, ..) => return self.read(v, 0),
            End::Return(args) | End::Jump(_, args) if returns => {
                let values = f.args(args);
                // The last instruction can leave its result in rax for the return.
                if let Some(&(v, inst)) = f.code[block.range()].last()
                    && values[0] == v
                    && !matches!(inst, Inst::Num(_))
                {
                    self.values[v.index()].loc = Loc::Reg(0);
                }
                return values.iter().for_each(|&v| self.read(v, 0));
            }
            End::Return(_) => unreachable!("every return ends the function"),
            End::Jump(to, args) => (to, f.args(args)),
        };
        let target = &f.blocks[to.index()];
        if to.index() < index {
            self.loops.push(Loop {
                first: target.params().next().unwrap(),
                header: to.index(),
                touched: !self.free,
                calls: self.calls.len(),
            });
        }
        for (p, &v) in target.params().zip(values) {
            self.read(v, self.register(p));
            if self.values[p.index()].loc == Loc::None {
                self.want(p, self.register(v));
            }
        }
    }

    fn register(&self, v: Val) -> u8 {
        self.values[v.index()].loc.register().unwrap_or(0)
    }

    fn want(&mut self, v: Val, r: u8) {
        let home = &mut self.values[v.index()];
        if home.hint == 0 {
            home.hint = r;
        }
    }

    fn release(&mut self, v: Val) {
        if let Some(r) = self.values[v.index()].loc.register() {
            self.free |= 1 << r;
        }
    }

    #[inline]
    fn read(&mut self, v: Val, near: u8) {
        let home = &mut self.values[v.index()];
        home.uses += 1;
        if home.loc == Loc::None {
            self.take(v, near);
        }
    }

    fn take(&mut self, v: Val, near: u8) {
        let Home { hint, double, .. } = self.values[v.index()];
        let class = if double { DOUBLES } else { WORDS };
        // A value from outside a loop stays in its register until the loop
        // ends, so nothing later in the loop can have used that register.
        let outside = self.loops.iter().find(|l| v < l.first);
        let open = class & self.free & !outside.map_or(0, |l| l.touched);
        let r = if open >> near & 1 != 0 {
            near
        } else if open >> hint & 1 != 0 {
            hint
        } else if open != 0 {
            31 - u8::try_from(open.leading_zeros()).unwrap()
        } else {
            return self.spill(v);
        };
        self.values[v.index()].loc = if r < 16 {
            Loc::Reg(r)
        } else {
            Loc::Xmm(r - 16)
        };
        self.owners[usize::from(r)] = v;
        self.free &= !(1 << r);
        if let Some(l) = outside {
            for &call in &self.calls[l.calls..] {
                self.values[call.index()].live |= u16::try_from((1 << r) & WORDS).unwrap();
            }
        }
        for l in &mut self.loops {
            l.touched |= 1 << r;
        }
    }

    fn spill(&mut self, v: Val) {
        self.frame += 8;
        self.values[v.index()].loc = Loc::Slot(-self.frame);
    }

    // Faun functions can change every register for doubles.
    fn keep_doubles(&mut self) {
        let mut held = DOUBLES & !self.free;
        while held != 0 {
            let r = held.trailing_zeros();
            self.spill(self.owners[wide(r)]);
            held &= held - 1;
        }
        self.free |= DOUBLES;
        for l in &mut self.loops {
            l.touched |= DOUBLES;
        }
    }
}
