//! Give each value one home for its whole life while walking a function
//! backwards. The first use met is the last to run, so a register is taken
//! there and is free again above the definition.
use crate::emit::{ARGS, Mask, REGS};
use faun_tiny::{
    range::Range,
    ssa::{End, Inst, Repr, Ssa, Val},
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

/// How many free registers a value that an innermost loop doesn't read leaves to it.
const INNER: u32 = 6;

// The low half of a mask holds general registers. The high half holds doubles.
const BANK: u8 = if Mask::BITS == 32 { 16 } else { 32 };

impl Loc {
    pub(super) const fn from_register(r: u8) -> Self {
        if r < BANK {
            Self::Reg(r)
        } else {
            Self::Double(r - BANK)
        }
    }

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
    /// Whether an innermost loop reads it.
    inner: bool,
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
    pub(super) ranges: Vec<Range>,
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
    /// The innermost loops above that point: where the code of the last block
    /// starts, and the first value.
    inner: Vec<(usize, Val)>,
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
    /// Whether the function calls anything.
    pub(super) const fn calls(&self) -> bool {
        !self.calls.is_empty()
    }

    /// The walk has reached this place in the code.
    #[inline]
    pub(super) fn reach(&mut self, at: usize) {
        while self.calls.pop_if(|call| call.at >= at).is_some() {}
        while self.inner.pop_if(|l| l.0 >= at).is_some() {}
    }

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
        !self.ty(v).number() || self.ranges[v.index()].small()
    }

    /// The bounds of an operand of exact arithmetic.
    pub(super) fn range(&self, v: Val) -> Range {
        match self.ranges[v.index()] {
            Range::ANY if self.ty(v) == Repr::WORD => Range::INDEX,
            r => r,
        }
    }

    /// The most bits that a number can have, or more than `BITS`.
    pub(super) fn bits(&self, v: Val) -> u32 {
        self.range(v).bits()
    }

    pub(super) fn set(&mut self, v: Val, loc: Loc) {
        self.values[v.index()].loc = loc;
    }

    /// Start at the end of a function. Constants need no register. `changes` gives
    /// the registers that an instruction changes if it's a call.
    pub(super) fn begin(&mut self, f: &Ssa, changes: impl Fn(&Self, Inst) -> Mask) {
        self.values.clear();
        self.values.extend(f.repr.iter().map(|&ty| Home {
            ty: ty.unborrowed(),
            ..Home::default()
        }));
        self.ranges.clone_from(&f.ranges);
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
        self.find_loops(f);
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
            if let Inst::Num(n) = inst {
                self.constant(v, n);
            }
        }
    }

    /// Find the innermost loops and what they read.
    fn find_loops(&mut self, f: &Ssa) {
        self.inner.clear();
        let mut end = 0;
        for (i, block) in f.blocks.iter().enumerate() {
            if let End::Jump(to, _) = block.end
                && (end..=i).contains(&to.index())
                && let Some(first) = f.blocks[to.index()].params().next()
            {
                end = i;
                self.inner.push((block.range().start, first));
                f.inputs(to.index(), i, |v| self.values[v.index()].inner = true);
            }
        }
    }

    fn constant(&mut self, v: Val, n: i64) {
        let loc = self.number(n);
        self.set(v, loc);
    }

    /// A number as an operand.
    pub(super) fn number(&mut self, n: i64) -> Loc {
        i32::try_from(n).map_or_else(
            |_| {
                self.wide.push(n);
                Loc::Wide(u32::try_from(self.wide.len() - 1).unwrap())
            },
            Loc::Num,
        )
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

    /// An unchanged argument of a tail call to this function can stay
    /// in its incoming register. Reserve it before placing other arguments.
    pub(super) fn preserve(&mut self, args: &[Val]) {
        for (i, &v) in args.iter().take(ARGS).enumerate() {
            let Home { hint, loc, .. } = self.values[i];
            if v.index() == i && loc == Loc::None && self.free & (1 << hint) != 0 {
                self.set(v, Loc::from_register(hint));
                self.free &= !(1 << hint);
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
    /// Leave `spare` registers for the values that the loop computes.
    pub(super) fn outside(&mut self, v: Val, spare: u32) {
        let Home { loc, ty, .. } = self.values[v.index()];
        if loc == Loc::None {
            let open = self.free & if ty == Repr::DOUBLE { DOUBLES } else { WORDS };
            if self.values.len() <= REGS.len() || open.count_ones() > spare {
                self.take(v, 0);
            } else {
                self.spill(v);
            }
        } else {
            self.read(v, 0);
        }
    }

    /// Whether a value should leave the last `open` registers to an innermost loop
    /// between its definition and this use.
    fn yields(&self, v: Val, open: Mask) -> bool {
        open.count_ones() <= INNER
            && self.inner.last().is_some_and(|&(_, first)| first > v)
            && !self.values[v.index()].inner
    }

    fn take(&mut self, v: Val, near: u8) -> Loc {
        let Home { hint, ty, .. } = self.values[v.index()];
        let mut open = self.free & if ty == Repr::DOUBLE { DOUBLES } else { WORDS };
        let mut near_only = LOCAL;
        let mut fixed = false;
        if open == 0 || self.yields(v, open) {
            return self.spill(v);
        }
        // Avoid what the calls between the definition and this use change.
        for call in self.calls.iter().rev().take_while(|call| call.next > v) {
            near_only = 0;
            if open & !call.changes != 0 {
                open &= !call.changes;
            } else if call.changes.is_power_of_two() {
                // The last register is also the one an instruction needs,
                // such as RDX for division. Spill once instead of saving it twice.
                if fixed {
                    return self.spill(v);
                }
                fixed = true;
            }
        }
        let r = if open >> near & 1 != 0 {
            near
        } else if open >> hint & 1 != 0 {
            hint
        } else {
            // Callers prefer a function that changes few registers.
            let best = [open & self.written, open & near_only]
                .into_iter()
                .find(|&m| m != 0);
            u8::try_from(best.unwrap_or(open).ilog2()).unwrap()
        };
        let loc = Loc::from_register(r);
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
    pub(super) fn arrive(
        &mut self,
        p: Val,
        v: Val,
        body: Val,
        replace: bool,
        taken: &[Loc],
    ) -> Loc {
        let Home {
            loc: home, hint, ..
        } = self.values[p.index()];
        // The exit reads the new value. In a straight body that passes
        // no old parameters back, its register is free until the new
        // value is defined. Let the old parameter take it again then.
        if replace
            && v >= body
            && let Some(r) = home.register()
            && self.loc(v) == Loc::None
            && self.double(p) == self.double(v)
        {
            self.set(v, home);
            self.occupy(home);
            self.set(p, Loc::None);
            self.values[p.index()].hint = r;
            return home;
        }
        let from = self.read(v, home.register().unwrap_or(hint));
        if home != Loc::None || p == v {
            return self.values[p.index()].loc;
        }
        if let Some(r) = from.register()
            && v >= body
            && self.double(p) == self.double(v)
            && !taken.contains(&from)
        {
            self.values[p.index()].hint = r;
            return from;
        }
        self.take(p, 0)
    }
}
