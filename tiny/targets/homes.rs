//! Give each value one home for its whole life while walking a function
//! backwards. The first use met is the last to run, so a register is taken
//! there and is free again above the definition.
use crate::emit::{ARGS, Mask, REGS, SPARE};
use faun_tiny::ssa::{Inst, Repr, Ssa, Val};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum Loc {
    /// Nothing below reads the value.
    #[default]
    None,
    Reg(u8),
    Double(u8),
    /// An offset from the frame pointer.
    Slot(i32),
    /// A constant that can fit an instruction.
    Num(i32),
    /// An index in the larger constants.
    Wide(u32),
}
const _: () = assert!(size_of::<Loc>() == 8);

// The low half of a mask holds general registers. The high half holds doubles.
const BANK: u8 = if Mask::BITS == 32 { 16 } else { 32 };

impl Loc {
    pub(super) const fn register(self) -> Option<u8> {
        match self {
            Self::Reg(r) => Some(r),
            Self::Double(x) => Some(x + BANK),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Home {
    loc: Loc,
    hint: u8,
    ty: Repr,
}

#[derive(Default)]
pub(super) struct Homes {
    values: Vec<Home>,
    pub(super) wide: Vec<i64>,
    free: Mask,
    /// The registers that the function has written.
    pub(super) written: Mask,
    pub(super) frame: i32,
}

pub(super) const DOUBLES: Mask = !3 << BANK; // The first two are scratch.
pub(super) const WORDS: Mask = {
    let (mut mask, mut i) = (0, 0);
    while i < REGS.len() {
        mask |= 1 << REGS[i];
        i += 1;
    }
    mask
};

/// Where the caller puts an argument.
pub(super) fn argument(i: usize, double: bool) -> Loc {
    if double && i < ARGS {
        return Loc::Double(u8::try_from(i + 2).unwrap());
    }
    REGS[..ARGS].get(i).map_or_else(
        || Loc::Slot(16 + 8 * i32::try_from(i - ARGS).unwrap()),
        |&r| Loc::Reg(r),
    )
}

impl Homes {
    #[inline]
    pub(super) fn loc(&self, v: Val) -> Loc {
        self.values[v.index()].loc
    }

    pub(super) fn double(&self, v: Val) -> bool {
        self.ty(v) == Repr::DOUBLE
    }

    pub(super) fn ty(&self, v: Val) -> Repr {
        self.values[v.index()].ty
    }

    /// Whether a value can't be a pointer to a large number.
    pub(super) fn small(&self, v: Val) -> bool {
        !self.ty(v).exact() || matches!(self.loc(v), Loc::Num(_) | Loc::Wide(_))
    }

    /// The most bits that a number can have, or 64 if it can be a pointer.
    pub(super) fn bits(&self, v: Val) -> u32 {
        match (self.loc(v), self.ty(v)) {
            (Loc::Num(n), _) => 32 - n.unsigned_abs().leading_zeros(),
            (_, Repr::BOOL) => 1,
            (_, Repr::U8) => 8,
            (_, Repr::U16) => 16,
            (_, Repr::U32) => 32,
            // A length or an index, which the address space limits.
            (_, Repr::WORD) => 48,
            (Loc::Wide(_), _) | (_, Repr::NUMERAL) => 61,
            _ => 64,
        }
    }

    pub(super) fn set(&mut self, v: Val, loc: Loc) {
        self.values[v.index()].loc = loc;
    }

    /// The registers that hold values below this point.
    pub(super) const fn held(&self) -> Mask {
        !self.free & (WORDS | DOUBLES)
    }

    /// Put the first values in the registers that arguments use.
    pub(super) fn fixed(&mut self) {
        self.values.clear();
        self.values.extend(REGS.map(|r| Home {
            loc: Loc::Reg(r),
            ..Home::default()
        }));
    }

    /// Start at the end of a function. Constants need no register.
    pub(super) fn begin(&mut self, f: &Ssa) {
        self.values.clear();
        self.values.extend(f.repr.iter().map(|&ty| Home {
            ty,
            ..Home::default()
        }));
        self.free = WORDS | DOUBLES;
        self.written = 0;
        self.frame = 0;
        self.wide.clear();
        for i in 0..f.arity() {
            let loc = argument(i, f.repr[i] == Repr::DOUBLE);
            if let Some(r) = loc.register() {
                // A caller writes the argument registers even for unused inputs.
                self.written |= 1 << r;
                self.values[i].hint = r;
            } else {
                self.values[i].loc = loc;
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
    }

    #[inline]
    pub(super) const fn release(&mut self, loc: Loc) {
        if let Some(r) = loc.register() {
            self.free |= 1 << r;
        }
    }

    pub(super) const fn occupy(&mut self, loc: Loc) {
        if let Some(r) = loc.register() {
            self.free &= !(1 << r);
            self.written |= 1 << r;
        }
    }

    /// Find a home for a value that is read here, in the register `near` if it's free.
    #[inline]
    pub(super) fn read(&mut self, v: Val, near: u8) -> Loc {
        match self.values[v.index()].loc {
            Loc::None => self.take(v, near),
            loc => loc,
        }
    }

    fn spill(&mut self, v: Val) -> Loc {
        self.frame += 8;
        let loc = Loc::Slot(-self.frame);
        self.values[v.index()].loc = loc;
        loc
    }

    /// Find a home for a value from outside a loop that is read inside it.
    /// Leave registers for the values that the loop computes.
    pub(super) fn outside(&mut self, v: Val) {
        let Home { loc, ty, .. } = self.values[v.index()];
        if loc == Loc::None {
            let open = self.free & if ty == Repr::DOUBLE { DOUBLES } else { WORDS };
            if self.values.len() <= REGS.len() || open.count_ones() > SPARE {
                self.take(v, 0);
            } else {
                self.spill(v);
            }
        }
    }

    fn take(&mut self, v: Val, near: u8) -> Loc {
        let Home { hint, ty, .. } = self.values[v.index()];
        let open = self.free & if ty == Repr::DOUBLE { DOUBLES } else { WORDS };
        let r = if open >> near & 1 != 0 {
            near
        } else if open >> hint & 1 != 0 {
            hint
        } else if open != 0 {
            u8::try_from(open.ilog2()).unwrap()
        } else {
            return self.spill(v);
        };
        let loc = if r < BANK {
            Loc::Reg(r)
        } else {
            Loc::Double(r - BANK)
        };
        self.set(v, loc);
        self.occupy(loc);
        loc
    }

    /// Choose where a loop parameter arrives when `v` is passed back to it.
    /// Its last use hasn't been met yet unless it's read after the loop. If
    /// not, it can arrive in the register of a value from inside the loop.
    pub(super) fn arrive(&mut self, p: Val, v: Val, inside: bool, taken: &[Loc]) -> Loc {
        let Home {
            loc: home, hint, ..
        } = self.values[p.index()];
        let from = self.read(v, home.register().unwrap_or(hint));
        if home != Loc::None || p == v {
            return self.values[p.index()].loc;
        }
        if let Some(r) = from.register()
            && inside
            && self.double(p) == self.double(v)
            && !taken.contains(&from)
        {
            self.values[p.index()].hint = r;
            return from;
        }
        self.take(p, 0)
    }
}
