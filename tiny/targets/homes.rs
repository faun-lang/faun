//! Give each value one home for its whole life while walking a function
//! backwards. The first use met is the last to run, so a register is taken
//! there and is free again above the definition.
use crate::emit::{ARGS, Mask, REGS, SPARE};
use faun_tiny::{
    range::Range,
    ssa::{Bin, Inst, Repr, Ssa, Val, wide},
};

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
    /// Where its bounds are, or 0 if its type or constant gives them.
    range: u16,
}

/// The highest bit of a number in range, plus one.
pub(crate) const BITS: u32 = 61;

/// A call above the point that the walk has reached.
struct Call {
    /// Its place in the code of the function.
    at: usize,
    /// The first value defined by it or after it.
    next: Val,
    /// The registers that it changes.
    changes: Mask,
}

#[derive(Default)]
pub(super) struct Homes {
    values: Vec<Home>,
    ranges: Vec<Range>,
    /// The bounds of every result returned so far.
    pub(super) returned: Option<Range>,
    pub(super) wide: Vec<i64>,
    free: Mask,
    /// The registers whose values this path still reads. Others can be taken
    /// only because of another path.
    pub(super) live: Mask,
    /// The same after an arithmetic operation, without its operands.
    pub(super) after: Mask,
    /// The registers that the function has written.
    pub(super) written: Mask,
    pub(super) frame: i32,
    arity: usize,
    calls: Vec<Call>,
}

pub(super) const DOUBLES: Mask = !3 << BANK; // The first two are scratch.
/// Registers for values that no call may change.
const LOCAL: Mask = crate::emit::PRIMITIVE | 0xfc << BANK;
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
        let home = self.values[v.index()];
        home.range != 0 || !home.ty.exact() || matches!(home.loc, Loc::Num(_) | Loc::Wide(_))
    }

    fn known(&self, v: Val) -> Range {
        let home = self.values[v.index()];
        let n = match home.loc {
            _ if home.range != 0 => return self.ranges[usize::from(home.range)],
            Loc::Num(n) => n.into(),
            Loc::Wide(i) => self.wide[wide(i)],
            _ => return Range::of(home.ty),
        };
        // A word has no sign, and the bits of a double aren't a number.
        if home.ty == Repr::DOUBLE || n < 0 && !home.ty.exact() {
            Range::ANY
        } else {
            Range::new(n, n)
        }
    }

    /// The bounds of an operand of exact arithmetic.
    pub(super) fn range(&self, v: Val) -> Range {
        match self.known(v) {
            Range::ANY if self.ty(v) == Repr::WORD => Range::INDEX,
            r => r,
        }
    }

    /// Whether a value is between zero and `most`.
    pub(super) fn within(&self, v: Val, most: i64) -> bool {
        let r = self.known(v);
        r.min >= 0 && r.max <= most
    }

    pub(super) fn is_number(&self, v: Val) -> bool {
        matches!(self.loc(v), Loc::Num(_) | Loc::Wide(_))
    }

    pub(super) fn positive(&self, v: Val) -> bool {
        self.known(v).min > 0
    }

    /// The most bits that a number can have, or more than `BITS`.
    pub(super) fn bits(&self, v: Val) -> u32 {
        self.range(v).bits()
    }

    pub(super) fn set(&mut self, v: Val, loc: Loc) {
        self.values[v.index()].loc = loc;
    }

    /// Start at the end of a function. Constants need no register. `results`
    /// gives the bounds of what another function returns, and `changes` the
    /// registers that an instruction changes if it's a call.
    pub(super) fn begin(
        &mut self,
        f: &Ssa,
        results: impl Fn(usize) -> Range,
        changes: impl Fn(&Self, Inst) -> Mask,
    ) {
        self.values.clear();
        self.values.extend(f.repr.iter().map(|&ty| Home {
            ty,
            ..Home::default()
        }));
        self.ranges.clear();
        self.ranges.push(Range::ANY);
        self.returned = None;
        self.free = WORDS | DOUBLES;
        self.written = 0;
        self.frame = 0;
        self.arity = f.arity();
        self.wide.clear();
        for i in 0..f.arity() {
            let loc = argument(i, f.repr[i] == Repr::DOUBLE);
            if let Some(r) = loc.register() {
                self.values[i].hint = r;
            } else {
                self.values[i].loc = loc;
            }
        }
        self.calls.clear();
        self.bound(f, results, changes);
    }

    /// Whether the function calls anything.
    pub(super) const fn calls(&self) -> bool {
        !self.calls.is_empty()
    }

    /// The walk has reached this place in the code.
    #[inline]
    pub(super) fn reach(&mut self, at: usize) {
        while self.calls.pop_if(|call| call.at >= at).is_some() {}
    }

    #[inline]
    fn bound(
        &mut self,
        f: &Ssa,
        results: impl Fn(usize) -> Range,
        changes: impl Fn(&Self, Inst) -> Mask,
    ) {
        for (at, &(v, inst)) in f.code.iter().enumerate() {
            let mask = changes(self, inst);
            if mask != 0 {
                let next = f.code[at..].iter().find(|c| c.0 != Val::NONE);
                self.calls.push(Call {
                    at,
                    next: next.map_or(Val::NONE, |c| c.0),
                    changes: mask,
                });
            }
            let range = match inst {
                Inst::Num(n) => {
                    self.constant(v, n);
                    continue;
                }
                // Most operands have no bounds.
                Inst::Binary(Bin::Add | Bin::Sub | Bin::Mul, a, _) if !self.small(a) => continue,
                Inst::Binary(op, a, b) if self.ty(v).exact() => {
                    let a = if op == Bin::To {
                        self.known(a)
                    } else {
                        self.range(a)
                    };
                    a.result(op, self.range(b), self.ty(v) == Repr::NAT)
                }
                Inst::Binary(Bin::And, a, b) => {
                    let least = |a: Range, b: Range| {
                        if b.min < 0 || a.min >= 0 && a.max < b.max {
                            a
                        } else {
                            b
                        }
                    };
                    least(self.known(a), self.known(b))
                }
                Inst::Binary(Bin::Shr, _, b) => match self.loc(b) {
                    Loc::Num(n @ 1..64) => Range::new(0, i64::MAX >> (n - 1)),
                    _ => continue,
                },
                Inst::Call(to, _) if self.ty(v).exact() => results(to.index()),
                _ => continue,
            };
            if range != Range::ANY {
                self.values[v.index()].range = u16::try_from(self.ranges.len()).unwrap_or(0);
                self.ranges.push(range);
            }
        }
    }

    fn constant(&mut self, v: Val, n: i64) {
        let loc = i32::try_from(n).map_or_else(
            |_| {
                self.wide.push(n);
                Loc::Wide(u32::try_from(self.wide.len() - 1).unwrap())
            },
            Loc::Num,
        );
        self.set(v, loc);
    }

    /// The function returns this value, among others.
    pub(super) fn returns(&mut self, v: Val) {
        let r = self.range(v);
        self.returned = Some(self.returned.map_or(r, |all| all.join(r)));
    }

    #[inline]
    pub(super) const fn release(&mut self, loc: Loc) {
        if let Some(r) = loc.register() {
            self.free |= 1 << r;
            self.live &= !(1 << r);
        }
    }

    pub(super) const fn occupy(&mut self, loc: Loc) {
        if let Some(r) = loc.register() {
            self.free &= !(1 << r);
            self.live |= 1 << r;
            self.written |= 1 << r;
        }
    }

    /// Find a home for a value that is read here, in the register `near` if it's free.
    #[inline]
    pub(super) fn read(&mut self, v: Val, near: u8) -> Loc {
        match self.values[v.index()].loc {
            Loc::None => self.take(v, near),
            loc => {
                self.live |= loc.register().map_or(0, |r| 1 << r);
                loc
            }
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
        if loc != Loc::None {
            self.read(v, 0);
        } else {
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
        let mut open = self.free & if ty == Repr::DOUBLE { DOUBLES } else { WORDS };
        let mut near_only = LOCAL;
        // Avoid what the calls between the definition and this use change.
        for call in self.calls.iter().rev().take_while(|call| call.next > v) {
            near_only = 0;
            if open & !call.changes != 0 {
                open &= !call.changes;
            }
        }
        let r = if open >> near & 1 != 0 {
            near
        } else if open >> hint & 1 != 0 {
            hint
        } else if open != 0 {
            // Callers prefer a function that changes few registers.
            let best = [open & self.written, open & near_only]
                .into_iter()
                .find(|&m| m != 0);
            u8::try_from(best.unwrap_or(open).ilog2()).unwrap()
        } else {
            return self.spill(v);
        };
        let loc = if r < BANK {
            Loc::Reg(r)
        } else {
            Loc::Double(r - BANK)
        };
        self.set(v, loc);
        let written = self.written;
        self.occupy(loc);
        // The caller has already written an argument.
        if v.index() < self.arity && r == hint {
            self.written = written;
        }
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
