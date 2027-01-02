//! Give each value one home for its whole life while walking a function
//! backwards. The first use met is the last to run, so a register is taken
//! there and is free again above the definition.
use crate::emit::{ARGS, Mask, REGS, RESULT, SPARE};
use faun_tiny::{
    range::{Range, Tested},
    ssa::{Args, Block, End, Inst, Repr, Ssa, Val, narrow, wide},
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
    /// Whether something after the place that the walk has reached reads it.
    read: bool,
    /// Whether code after it reads memory at an address that depends on it.
    locates: bool,
    /// How often innermost loops read it.
    inner: u8,
    /// The end of the first such loop. With no inner reads, the end
    /// of the loop that carries this parameter to a later use.
    reader: u32,
}

/// The most registers of each kind that something needs at once.
pub(super) type Need = [u32; 2];

/// How many registers a loop needs.
struct Loop {
    /// Where its code ends.
    end: usize,
    /// Its first parameter.
    first: Val,
    /// For the values that it computes, at the place reached and at most.
    now: Need,
    most: Need,
    /// For the values from outside that it reads.
    outside: Need,
    calls: bool,
    innermost: bool,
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
    /// Arguments that the callee leaves in place.
    args: Args,
}

#[derive(Default)]
pub(super) struct Homes {
    values: Vec<Home>,
    pub(super) ranges: Vec<Range>,
    /// The bounds from tests in the blocks above, with the last block's at the end.
    tested: Vec<Tested>,
    /// Those that hold here, with the wider bounds that they replace.
    open: Vec<(Tested, Range)>,
    pub(super) wide: Vec<i64>,
    /// The value that the code here computes.
    pub(super) at: Val,
    free: Mask,
    /// The homes of loop parameters that their next values have now.
    kept: Mask,
    /// Those of them that nothing uses here.
    idle: Mask,
    /// Each of them, the first value that can use it when idle, and the parameter.
    until: Vec<(Mask, Val, Val)>,
    /// The homes of values on another path that `borrow` has given to one here.
    pub(super) lent: Mask,
    /// The registers whose values this path still reads. Others can be taken
    /// only because of another path.
    pub(super) live: Mask,
    /// The same after an arithmetic operation, without its operands.
    pub(super) after: Mask,
    /// The registers that the function has written.
    pub(super) written: Mask,
    pub(super) frame: i32,
    /// Header of the next refill in this block.
    pub(super) renew_kind: Option<i32>,
    arity: usize,
    calls: Vec<Call>,
    pub(super) passed: Vec<(Val, Mask)>,
    /// The loops that start above that point, by their last block.
    loops: Vec<Loop>,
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
        while self.loops.pop_if(|l| l.end > at).is_some() {}
    }

    #[inline]
    pub(super) fn loc(&self, v: Val) -> Loc {
        self.values[v.index()].loc
    }

    pub(super) fn double(&self, v: Val) -> bool {
        self.ty(v).float()
    }

    pub(super) fn ty(&self, v: Val) -> Repr {
        self.values[v.index()].ty
    }

    pub(super) fn vector(&self, v: Val) -> bool {
        self.ty(v).lane().is_some()
    }

    /// Whether a value can't be a pointer to a large number.
    pub(super) fn small(&self, v: Val) -> bool {
        !self.ty(v).number() || self.ranges[v.index()].small()
    }

    /// Whether a value is between zero and `most`.
    pub(super) fn within(&self, v: Val, most: i64) -> bool {
        let r = self.ranges[v.index()];
        r.min >= 0 && r.max <= most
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

    fn begin_bounds(&mut self, f: &Ssa) {
        self.ranges.clone_from(&f.ranges);
        self.open.clear();
        self.tested.clone_from(&f.tested);
        // Go to the last block first, and to an outer range before those in it.
        self.tested
            .sort_unstable_by_key(|t| (t.blocks.end, std::cmp::Reverse(t.blocks.start)));
    }

    /// Use the bounds that hold in a block. Each block comes before those above it.
    #[inline]
    pub(super) fn bound(&mut self, block: u32) {
        if !self.tested.is_empty() || !self.open.is_empty() {
            self.rebound(block);
        }
    }

    fn rebound(&mut self, block: u32) {
        while let Some((t, range)) = self.open.pop_if(|t| block < t.0.blocks.start) {
            self.ranges[t.v.index()] = range;
        }
        while let Some(t) = self.tested.pop_if(|t| block < t.blocks.end) {
            if block >= t.blocks.start {
                let range = std::mem::replace(&mut self.ranges[t.v.index()], t.range);
                self.open.push((t, range));
            }
        }
    }

    pub(super) fn set(&mut self, v: Val, loc: Loc) {
        self.values[v.index()].loc = loc;
    }

    /// Start at the end of a function. Constants need no register. `changes` gives
    /// the registers that an instruction changes if it's a call.
    pub(super) fn begin(&mut self, f: &Ssa, changes: impl Fn(&mut Self, Inst) -> Mask) {
        self.renew_kind = None;
        self.values.clear();
        self.values.extend(f.repr.iter().map(|&ty| Home {
            ty: ty.unborrowed(),
            ..Home::default()
        }));
        self.begin_bounds(f);
        self.free = WORDS | DOUBLES;
        self.written = 0;
        self.kept = 0;
        self.idle = 0;
        self.lent = 0;
        self.until.clear();
        self.frame = 0;
        self.arity = f.arity();
        self.wide.clear();
        self.parameters(f);
        self.calls.clear();
        self.passed.clear();
        for (at, &(v, inst)) in f.code.iter().enumerate() {
            let start = self.passed.len();
            let mask = changes(self, inst);
            if mask != 0 {
                let next = f.code[at..].iter().find(|c| c.0 != Val::NONE);
                self.calls.push(Call {
                    at,
                    next: next.map_or(Val::NONE, |c| c.0),
                    changes: mask,
                    args: Args::new(start..self.passed.len()),
                });
            }
            if let Inst::Num(n) = inst {
                self.constant(v, n);
            }
        }
        self.find_loops(f);
    }

    fn parameters(&mut self, f: &Ssa) {
        for i in 0..f.arity() {
            let loc = argument(i, f.repr[i].float());
            if let Some(r) = loc.register() {
                self.values[i].hint = r;
            } else {
                self.values[i].loc = loc;
            }
        }
    }

    /// Find the loops and measure how many registers they need, walking backwards.
    fn find_loops(&mut self, f: &Ssa) {
        self.loops.clear();
        let mut jumps = f
            .blocks
            .iter()
            .enumerate()
            .rev()
            .filter_map(|(i, b)| match b.end {
                End::Jump(to, _) if to.index() <= i => Some((i, to.index())),
                _ => None,
            })
            .peekable();
        // The header of each loop around the block, and its place in `loops`.
        let mut open: Vec<(usize, usize)> = vec![];
        for (i, block) in f.blocks.iter().enumerate().rev() {
            if open.is_empty() && jumps.peek().is_none() {
                break;
            }
            if let Some((_, header)) = jumps.next_if(|&(last, _)| last == i)
                && let Some(first) = f.blocks[header].params().next()
                && open.last().is_none_or(|l| l.0 != header)
            {
                open.push((header, self.loops.len()));
                // Before visiting the body, the reads seen so far are after
                // the loop. A read in an inner loop takes priority in meet.
                for p in f.blocks[header].params() {
                    let home = &mut self.values[p.index()];
                    if home.read && home.inner == 0 {
                        home.reader = block.code.end;
                    }
                }
                self.loops.push(Loop {
                    end: wide(block.code.end),
                    first,
                    now: [0; 2],
                    most: [0; 2],
                    outside: [0; 2],
                    calls: false,
                    innermost: jumps.peek().is_none_or(|&(last, _)| last <= header),
                });
            }
            self.measure(f, block, &open);
            while let Some((_, l)) = open.pop_if(|l| l.0 == i) {
                self.close(wide(block.code.start), l, open.last().map(|l| l.1));
            }
        }
        self.loops.reverse();
    }

    /// Add what a block reads and defines to the loops around it.
    fn measure(&mut self, f: &Ssa, block: &Block, open: &[(usize, usize)]) {
        if let End::Jump(_, args) | End::Return(args) = block.end {
            f.args(args).iter().for_each(|&v| self.meet(open, v));
        }
        let code = &f.code[block.range()];
        for (at, &(v, inst)) in code.iter().enumerate().rev() {
            self.define(open, v);
            // A comparison can read a length in memory.
            let length = match (inst, at.checked_sub(1).map(|at| code[at])) {
                (Inst::Binary(..), Some((v, Inst::Length(_)))) => v,
                _ => Val::NONE,
            };
            inst.inputs(&f.operands, |v| {
                if v != length {
                    self.meet(open, v);
                }
            });
        }
        block.params().for_each(|p| self.define(open, p));
    }

    /// The backward walk has met a use of a value.
    fn meet(&mut self, open: &[(usize, usize)], v: Val) {
        let Home {
            loc,
            ty,
            read,
            inner,
            reader,
            ..
        } = &mut self.values[v.index()];
        if let Some(&(_, l)) = open.last()
            && self.loops[l].innermost
        {
            *reader = narrow(self.loops[l].end);
            *inner = inner.saturating_add(1);
        }
        if *read || matches!(loc, Loc::Num(_) | Loc::Wide(_)) {
            return;
        }
        *read = true;
        let bank = usize::from(ty.float());
        for &(_, l) in open {
            let l = &mut self.loops[l];
            if v < l.first {
                l.outside[bank] += 1;
            } else {
                l.now[bank] += 1;
                l.most[bank] = l.most[bank].max(l.now[bank]);
            }
        }
    }

    /// It has met the definition.
    fn define(&mut self, open: &[(usize, usize)], v: Val) {
        if v == Val::NONE || !self.values[v.index()].read {
            return;
        }
        let bank = usize::from(self.values[v.index()].ty.float());
        for &(_, l) in open {
            self.loops[l].now[bank] = self.loops[l].now[bank].saturating_sub(1);
        }
    }

    /// It has met the header of a loop.
    fn close(&mut self, start: usize, l: usize, outer: Option<usize>) {
        let Loop { end, most, .. } = self.loops[l];
        let at = self.calls.partition_point(|c| c.at < start);
        self.loops[l].calls = self.calls[at..]
            .iter()
            .take_while(|c| c.at < end)
            .any(|c| c.changes.count_ones() > 1);
        if let Some(outer) = outer {
            let outer = &mut self.loops[outer];
            for (bank, n) in most.into_iter().enumerate() {
                outer.most[bank] = outer.most[bank].max(outer.now[bank] + n);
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
            self.free |= 1 << r & !self.kept & !self.lent;
            self.idle |= 1 << r & self.kept;
            self.live &= !(1 << r);
        }
    }

    /// Free the home of a block's parameter.
    pub(super) fn finish(&mut self, p: Val) {
        if self.kept != 0 {
            self.until.retain(|u| u.2 != p);
            self.kept = self.until.iter().fold(0, |all, u| all | u.0);
            self.idle &= self.kept;
        }
        self.release(self.loc(p));
    }

    pub(super) const fn occupy(&mut self, loc: Loc) {
        if let Some(r) = loc.register() {
            self.free &= !(1 << r);
            self.idle &= !(1 << r);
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

    /// Compute a value where a jump wants it, although a value on another path has its
    /// home there. Nothing can come between the value and the jump.
    pub(super) fn borrow(&mut self, v: Val, to: Loc) {
        if let Some(r) = to.register()
            && (self.free | self.live | self.kept) >> r & 1 == 0
            && self.loc(v) == Loc::None
        {
            self.set(v, to);
            self.live |= 1 << r;
            self.lent |= 1 << r;
            self.written |= 1 << r; // The other value can be an argument.
        }
    }

    /// Values that give the address of memory that is read here.
    pub(super) fn locate(&mut self, values: impl IntoIterator<Item = Val>) {
        for v in values {
            self.values[v.index()].locates = true;
        }
    }

    pub(super) fn locates(&self, v: Val) -> bool {
        self.values[v.index()].locates
    }

    /// Choose where a tail call to this function passes `v` for a parameter. That is the
    /// parameter's home if it has one.
    pub(super) fn step(&mut self, p: Val, v: Val, taken: &[Loc]) -> Loc {
        if p == v {
            return self.read(p, 0);
        }
        let home = self.loc(p);
        if home != Loc::None && !taken.contains(&home) {
            return home;
        }
        let hint = self.values[p.index()].hint;
        let bank = if self.double(p) { DOUBLES } else { WORDS };
        let open = taken.iter().filter_map(|to| to.register());
        let open = open.fold(bank, |open, r| open & !(1 << r));
        let from = self.read(v, hint).register();
        let r = [
            from,
            Some(hint),
            open.checked_ilog2().and_then(|r| u8::try_from(r).ok()),
        ];
        let r = r
            .into_iter()
            .flatten()
            .find(|r| open >> r & 1 != 0)
            .unwrap();
        self.values[p.index()].hint = r;
        Loc::from_register(r)
    }

    /// Compute `v` in the home of a parameter that it replaces, if values from `until`
    /// on can replace it. Return whether it can.
    pub(super) fn settle(&mut self, p: Val, v: Val, until: Val) -> bool {
        let home = self.loc(p);
        if v >= until
            && let Some(r) = home.register()
            && self.loc(v) == Loc::None
            && self.double(p) == self.double(v)
        {
            self.set(v, home);
            self.live |= 1 << r;
            self.kept |= 1 << r;
            self.idle &= !(1 << r); // The value of another tail call can have left it.
            self.until.push((1 << r, until, p));
            return true;
        }
        false
    }

    fn spill(&mut self, v: Val) -> Loc {
        let vector = self.vector(v);
        self.frame += if vector { 32 } else { 8 };
        let loc = Loc::Slot(-self.frame);
        self.values[v.index()].loc = loc;
        loc
    }

    /// Move a value from the slot it has just got to the scratch register.
    pub(super) fn unspill(&mut self, v: Val, frame: i32) {
        let Loc::Slot(at) = self.loc(v) else {
            return;
        };
        if at >= -frame {
            return;
        }
        if at == -self.frame {
            self.frame -= 8;
        }
        let scratch = if self.double(v) { BANK } else { RESULT };
        self.set(v, Loc::from_register(scratch));
    }

    /// Find homes for the values from outside a loop that it reads. Leave
    /// registers for those that it computes. The innermost loops come first.
    /// Return a mask of the loop's parameters that something reads.
    pub(super) fn outside(&mut self, f: &Ssa, header: usize, last: usize, first: Val) -> u32 {
        let l = self.loops.pop_if(|l| l.first == first);
        // One of several jumps back to the same header has no entry.
        let (calls, innermost, most) =
            l.map_or((true, true, [SPARE; 2]), |l| (l.calls, l.innermost, l.most));
        if !innermost {
            f.inputs(header, last, |v| {
                if v < first && self.values[v.index()].inner != 0 {
                    self.keep(v, most);
                }
            });
        }
        let spare = if calls {
            most.map(|n| n.max(SPARE))
        } else {
            most
        };
        let params = f.blocks[header].params.len();
        let mut used = 0;
        f.inputs(header, last, |v| {
            match v.index().checked_sub(first.index()) {
                None => self.keep(v, spare),
                Some(p) if p < params => used |= 1 << p.min(31),
                Some(_) => {}
            }
        });
        used
    }

    /// Find a home for a value read here that should leave `spare` registers.
    pub(super) fn keep(&mut self, v: Val, spare: Need) {
        let Home { loc, ty, inner, .. } = self.values[v.index()];
        // The loop needs that many at one point only. A value that it reads
        // more often can have one of them.
        let spare = spare[usize::from(ty.float())].saturating_sub(u32::from(inner / 2));
        if loc == Loc::None {
            let open = self.free & if ty.float() { DOUBLES } else { WORDS };
            if self.values.len() <= REGS.len() || open.count_ones() > spare {
                self.take(v, 0);
            } else {
                self.spill(v);
            }
        } else {
            self.read(v, 0);
        }
    }

    /// Whether a value should leave the last `open` registers to those with
    /// shorter lives. A register can hold many of those, one after another.
    fn outlives(&self, v: Val, open: Mask) -> bool {
        const SHORT: usize = 30;
        let last = if self.double(v) { 7 } else { 1 };
        open.count_ones() <= last && self.at > v + SHORT
    }

    /// Whether a value should leave the last `open` registers to a loop
    /// between its definition and this use.
    fn yields(&self, v: Val, open: Mask) -> bool {
        let bank = usize::from(self.values[v.index()].ty.float());
        let Home { inner, reader, .. } = self.values[v.index()];
        let between = self.loops.iter().rev().take_while(|l| l.first > v);
        let read = inner != 0 && between.clone().any(|l| l.end == wide(reader));
        let need = between.map(|l| {
            if read {
                l.most[bank].saturating_sub(u32::from(inner / 2))
            } else {
                l.most[bank] + l.outside[bank]
            }
        });
        need.max().is_some_and(|n| open.count_ones() <= n)
    }

    /// The registers that nothing uses where `v` is.
    fn open(&self, v: Val, ty: Repr) -> Mask {
        let mut open = self.free;
        if self.idle != 0 {
            let early = self.until.iter().filter(|u| u.1 > v);
            open |= self.idle & !early.fold(0, |all, u| all | u.0);
        }
        open & if ty.float() { DOUBLES } else { WORDS }
    }

    /// A register available on both sides of each call, when possible.
    /// Also report which registers to prefer if several are free.
    fn across_calls(&self, v: Val, mut open: Mask) -> Option<(Mask, Mask)> {
        let Home {
            ty, inner, reader, ..
        } = self.values[v.index()];
        let mut near_only = LOCAL;
        let mut fixed = false;
        let mut prefer = 0;
        // Avoid what the calls between the definition and this use change.
        for call in self.calls.iter().rev().take_while(|call| call.next > v) {
            near_only = 0;
            // If the callee leaves an argument alone, its register can hold
            // the value on both sides of the call.
            let mut safe = !call.changes;
            for &(x, r) in &self.passed[call.args.range()] {
                if x == v {
                    safe |= r;
                    prefer |= r;
                }
            }
            // A parameter needed beyond the loop needn't be saved and
            // restored each time round if no inner loop reads it.
            if inner == 0 && call.at < wide(reader) && !ty.float() && safe & WORDS == 0 {
                return None;
            }
            if open & safe != 0 {
                open &= safe;
            } else if call.changes.is_power_of_two() {
                // The last register is also the one an instruction needs,
                // such as RDX for division. Spill once instead of saving it twice.
                if fixed {
                    return None;
                }
                fixed = true;
            }
        }
        if open & prefer != 0 {
            open &= prefer;
        }
        Some((open, near_only))
    }

    fn take(&mut self, v: Val, near: u8) -> Loc {
        let Home { hint, ty, .. } = self.values[v.index()];
        let open = self.open(v, ty);
        if open == 0 || self.outlives(v, open) || self.yields(v, open) {
            return self.spill(v);
        }
        let Some((open, near_only)) = self.across_calls(v, open) else {
            return self.spill(v);
        };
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

    /// Whether the code after a loop reads one of its parameters from `first`
    /// that the loop changes.
    pub(super) fn replaces(&self, first: Val, values: &[Val]) -> bool {
        (values.iter().enumerate()).any(|(i, &v)| {
            v >= first + values.len()
                && self.loc(v) == Loc::None
                && self.loc(first + i).register().is_some()
        })
    }

    /// Choose where a loop parameter arrives when `v` is passed back to it.
    /// Values from `until` on can replace it. `v` can then be computed where
    /// the code after the loop expects the parameter.
    ///
    /// Its last use hasn't been met yet unless it's read after the loop. If
    /// not, it can arrive in the register of a value from inside the loop.
    pub(super) fn arrive(&mut self, p: Val, v: Val, body: Val, until: Val, taken: &[Loc]) -> Loc {
        let Home {
            loc: home, hint, ..
        } = self.values[p.index()];
        if self.settle(p, v, until) {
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

#[test]
fn keep_an_argument_across_a_call() {
    let register = REGS[0];
    let x = Val::new(0);
    let mut homes = Homes {
        values: vec![Home {
            ty: Repr::WORD,
            ..Home::default()
        }],
        free: WORDS,
        calls: vec![Call {
            at: 0,
            next: Val::new(1),
            changes: 1 << register,
            args: Args::new(0..1),
        }],
        passed: vec![(x, 1 << register)],
        ..Homes::default()
    };
    assert_eq!(homes.read(x, REGS[1]), Loc::Reg(register));
}

#[test]
fn a_loop_result_can_stay_in_its_slot_across_a_call() {
    let home = |at, inner, changes| {
        let mut homes = Homes {
            values: vec![Home {
                ty: Repr::WORD,
                reader: 4,
                inner,
                ..Home::default()
            }],
            free: WORDS,
            calls: vec![Call {
                at,
                next: Val::new(1),
                changes,
                args: Args::default(),
            }],
            ..Homes::default()
        };
        homes.read(Val::new(0), REGS[0])
    };
    assert!(matches!(home(3, 0, WORDS), Loc::Slot(_)));
    // An inner read, a call after the loop, or a surviving register.
    assert!(home(3, 1, WORDS).register().is_some());
    assert!(home(4, 0, WORDS).register().is_some());
    assert_eq!(home(3, 0, WORDS ^ (1 << REGS[1])), Loc::Reg(REGS[1]));
}
