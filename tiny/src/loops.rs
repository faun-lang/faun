//! Compute what a loop doesn't change once, before the loop. Inside a loop, or
//! in a function that runs often, compute a repeated value once too.
//!
//! This runs before anything counts references, so an instruction can move as
//! long as its operands are defined.
use crate::{
    check::payload,
    ssa::{Args, Bin, BlockId, End, Expressions, Inst, Repr, Ssa, Val, narrow, wide},
};
use std::cmp::Reverse;

mod cells;
mod lanes;

#[derive(Default)]
pub(crate) struct Loops {
    /// The outer ones come first.
    all: Vec<Loop>,
    /// Whether the function calls itself or a loop calls it.
    pub(crate) often: bool,
    /// The loop around each block, counted from 1.
    around: Vec<u32>,
    /// The last block that every path to a block goes through.
    above: Vec<u32>,
    /// The lists and records that something writes to.
    written: Vec<Val>,
    /// The lists whose length something sets.
    resized: Vec<Val>,
    /// What to use for each value, and the block that defines it.
    values: Vec<(Val, u32)>,
    seen: Expressions,
    /// Each remainder and its divisor, and each length and its list.
    wrapped: Vec<(Val, Val)>,
    lengths: Vec<(Val, Val)>,
    /// The block that each instruction moves to, `NUMBERS` or `GONE`.
    places: Vec<u32>,
    /// Before placing instructions, which block reaches each block.
    /// Afterwards, where the next instruction of each block goes.
    next: Vec<u32>,
    code: Vec<(Val, Inst)>,
    repr: Vec<Repr>,
}

#[derive(Clone, Copy)]
struct Loop {
    header: u32,
    last: u32,
    /// The loop around this one, counted from 1.
    outer: u32,
}

const GONE: u32 = u32::MAX;
/// The start of the first block, before its own code. The last instruction has
/// to stay the last, because a branch can use the flags that it sets.
const NUMBERS: u32 = u32::MAX - 1;

impl Loops {
    /// Return whether a bounds check went away.
    pub(crate) fn run(&mut self, f: &mut Ssa, vectors: bool) -> bool {
        self.all.clear();
        cells::count(f);
        for (i, block) in f.blocks.iter().enumerate() {
            if let End::Jump(to, _) = block.end
                && to.index() <= i
            {
                self.all.push(Loop {
                    header: narrow(to.index()),
                    last: narrow(i),
                    outer: 0,
                });
            }
        }
        if !self.all.is_empty() || self.often && repeats(&f.code) {
            // An outer loop starts before those in it. Several jumps can go back
            // to one header.
            self.all
                .sort_unstable_by_key(|l| (l.header, Reverse(l.last)));
            self.all.dedup_by_key(|l| l.header);
            self.nest(f);
            let changed = self.place(f);
            self.arrange(f);
            if vectors {
                self.widen(f);
            }
            self.number(f);
            return changed;
        }
        false
    }

    /// Find the loop around each block, and the block above it.
    fn nest(&mut self, f: &Ssa) {
        self.around.clear();
        self.above.clear();
        self.above.resize(f.blocks.len(), GONE);
        let (mut next, mut inside) = (0, 0);
        for (i, block) in f.blocks.iter().enumerate() {
            let at = narrow(i);
            while let Some(l) = self.enclosing(inside)
                && l.last < at
            {
                inside = l.outer;
            }
            if let Some(l) = self.all.get_mut(next)
                && l.header == at
            {
                l.outer = inside;
                next += 1;
                inside = narrow(next);
            }
            self.around.push(inside);
            match block.end {
                End::Jump(to, _) if to.index() > i => self.reach(to, at),
                End::Branch(_, yes, no) => {
                    self.reach(yes, at);
                    self.reach(no, at);
                }
                _ => {}
            }
        }
    }

    fn enclosing(&self, l: u32) -> Option<Loop> {
        Some(self.all[wide(l.checked_sub(1)?)])
    }

    fn reach(&mut self, to: BlockId, mut from: u32) {
        let mut old = self.above[to.index()];
        while old != GONE && old != from {
            if old > from {
                old = self.above[wide(old)];
            } else {
                from = self.above[wide(from)];
            }
        }
        self.above[to.index()] = from;
    }

    /// Whether every path to `b` goes through `a`.
    fn precedes(&self, a: u32, mut b: u32) -> bool {
        while b > a {
            b = self.above[wide(b)];
        }
        a == b
    }

    fn begin(&mut self, f: &Ssa) {
        self.values.clear();
        self.values.resize(f.repr.len(), (Val::NONE, 0));
        // Some instructions may be in no block.
        self.places.clear();
        self.places.resize(f.code.len(), GONE);
        self.written.clear();
        self.resized.clear();
        let mut headers = Vec::new();
        for &(v, inst) in &f.code {
            match inst {
                Inst::Num(-1) => headers.push(v),
                Inst::Store(x, at, ..) if headers.contains(&at) => self.resized.push(x),
                _ => {}
            }
            if let Inst::Store(x, ..) | Inst::Replace(x, ..) | Inst::StoreBytes(x, ..) = inst
                && self.written.last() != Some(&x)
            {
                self.written.push(x);
            }
        }
        self.seen.clear();
        // A block starts unreachable. One incoming edge records its source
        // plus one. GONE means the block is live without a single source.
        self.next.clear();
        self.next.resize(f.blocks.len(), 0);
        self.next[0] = GONE;
        self.wrapped.clear();
        self.lengths.clear();
    }

    /// Choose a block for each instruction.
    fn place(&mut self, f: &mut Ssa) -> bool {
        self.begin(f);
        let mut changed = false;
        for i in 0..f.blocks.len() {
            let block = f.blocks[i].clone();
            let here = narrow(i);
            self.arrive(f, i, changed);
            for at in block.range() {
                rename(&mut f.operands, &mut f.code[at].1, &self.values);
                let (v, inst) = f.code[at];
                let to = if compared(v, &f.code[at..wide(block.code.end)]) {
                    here
                } else {
                    self.choose(f, v, inst, here)
                };
                self.places[at] = to;
                if to != GONE && v != Val::NONE {
                    self.remember(f, v, inst, to);
                }
            }
            rename_end(&mut f.operands, &mut f.blocks[i].end, &self.values);
            changed |= self.in_bounds(f, i);
            if self.next[i] != 0 {
                f.blocks[i].end.each_target(|to| {
                    let from = &mut self.next[to.index()];
                    *from = if *from == 0 { here + 1 } else { GONE };
                });
            }
        }
        changed
    }

    /// After a test goes away, a join may have only one way in.
    /// Use its values directly. A loop header still has a back edge to come.
    fn arrive(&mut self, f: &Ssa, i: usize, changed: bool) {
        let params = f.blocks[i].params();
        let from = self.next[i];
        if changed
            && from != 0
            && from != GONE
            && self
                .enclosing(self.around[i])
                .is_none_or(|l| wide(l.header) != i)
            && let End::Jump(_, args) = f.blocks[wide(from - 1)].end
            && params
                .clone()
                .zip(f.args(args))
                .all(|(p, v)| f.repr[p.index()] == f.repr[v.index()] && !self.written.contains(&p))
        {
            for (p, v) in params.zip(f.args(args)) {
                self.values[p.index()] = self.values[v.index()];
            }
        } else {
            for p in params {
                self.values[p.index()] = (p, narrow(i));
            }
        }
    }

    fn remember(&mut self, f: &Ssa, v: Val, inst: Inst, to: u32) {
        self.values[v.index()] = (v, if to == NUMBERS { 0 } else { to });
        match inst {
            Inst::Length(list) => self.lengths.push((v, list)),
            Inst::Binary(Bin::Rem, _, limit) if f.repr[v.index()] == Repr::NAT => {
                self.wrapped.push((v, limit));
            }
            _ => {}
        }
    }

    /// The division can be in an earlier block, shared by several reads.
    fn in_bounds(&self, f: &mut Ssa, index: usize) -> bool {
        let block = &f.blocks[index];
        if let Some((Bin::Ge, remainder, limit, _, no)) = block.test(&f.code)
            && self.wrapped.contains(&(remainder, limit))
            && self.positive(f, index, limit).is_some()
        {
            f.blocks[index].end = End::Jump(no, Args::default());
            return true;
        }
        false
    }

    /// A read at `i % xs.size()` can move as far as the test that
    /// proves the list isn't empty, even if the index moves further.
    fn safe_from(&self, f: &Ssa, here: u32, list: Val, at: Val) -> Option<u32> {
        let &(_, limit) = self.wrapped.iter().rev().find(|&&(v, _)| v == at)?;
        if self.written.contains(&list) || !self.lengths.contains(&(limit, list)) {
            return None;
        }
        self.positive(f, wide(here), limit)
    }

    /// A loop body runs only if its bound is positive.
    fn positive(&self, f: &Ssa, index: usize, limit: Val) -> Option<u32> {
        let mut at = self.around[index];
        while let Some(enclosing) = self.enclosing(at) {
            let header = &f.blocks[wide(enclosing.header)];
            if let Some((Bin::Lt, counter, bound, yes, _)) = header.test(&f.code)
                && limit == bound
                && f.repr[counter.index()] == Repr::WORD
                && self.precedes(narrow(yes.index()), narrow(index))
            {
                return Some(narrow(yes.index()));
            }
            at = enclosing.outer;
        }
        None
    }

    /// The block for one instruction, unless an earlier value takes its place.
    fn choose(&mut self, f: &Ssa, v: Val, inst: Inst, here: u32) -> u32 {
        // A number needs no code, so any block will do. One alone in a block keeps
        // jumps from skipping it.
        let block = &f.blocks[wide(here)];
        let number =
            matches!(inst, Inst::Num(_)) && (block.params.is_empty() || block.code.len() > 1);
        if !number && !self.often && self.around[wide(here)] == 0 {
            // A traversal computes its bound once, before entering the loop.
            if matches!(inst, Inst::Length(x) if !self.resized.contains(&x)) {
                self.seen.previous(v, inst, f.repr[v.index()]);
            }
            return here;
        }
        // Making a list can set its length later. Keep comparisons next to
        // their branches so that those can use the flags.
        let earliest = match inst {
            Inst::Num(_) | Inst::Global(_) => 0,
            Inst::Length(x) if !self.resized.contains(&x) => 0,
            Inst::Binary(op, ..) if !op.compares() => 0,
            Inst::Read(list, at, 0) => {
                let Some(start) = self.safe_from(f, here, list, at) else {
                    return here;
                };
                start
            }
            _ => return here,
        };
        if let Some(old) = self.seen.previous(v, inst, f.repr[v.index()])
            && self.precedes(self.values[old.index()].1, here)
        {
            self.values[v.index()] = self.values[old.index()];
            return GONE;
        }
        if number {
            NUMBERS
        } else {
            self.outside(f, (v, inst), here, earliest)
        }
    }

    /// The block before the outermost loop that doesn't change an operand.
    fn outside(&self, f: &Ssa, (v, inst): (Val, Inst), mut to: u32, earliest: u32) -> u32 {
        let early = match inst {
            // The length of an error can't be read.
            Inst::Length(x) => payload(f.repr[x.index()].ty()).is_none(),
            // The program may have checked the amount first.
            Inst::Binary(Bin::Shl, ..) => !f.repr[v.index()].exact(),
            _ => true,
        };
        while early && let Some(l) = self.enclosing(self.around[wide(to)]) {
            let mut inside = false;
            inst.inputs(&f.operands, |x| {
                inside |= self.values[x.index()].1 >= l.header;
            });
            if inside || self.above[wide(l.header)] < earliest {
                break;
            }
            to = self.above[wide(l.header)];
        }
        to
    }

    /// Move the instructions to their blocks, in the same order.
    fn arrange(&mut self, f: &mut Ssa) {
        self.next.clear();
        self.next.resize(f.blocks.len(), 0);
        let mut numbers = 0;
        for &to in &self.places {
            match to {
                GONE => {}
                NUMBERS => numbers += 1,
                to => self.next[wide(to)] += 1,
            }
        }
        let mut end = numbers;
        for (block, next) in f.blocks.iter_mut().zip(&mut self.next) {
            let start = end;
            end += *next;
            block.code = start..end;
            *next = start;
        }
        f.blocks[0].code.start = 0;
        numbers = 0;
        self.code.clear();
        self.code.resize(wide(end), (Val::NONE, Inst::Argc));
        for (&inst, &to) in f.code.iter().zip(&self.places) {
            let next = match to {
                GONE => continue,
                NUMBERS => &mut numbers,
                to => &mut self.next[wide(to)],
            };
            self.code[wide(*next)] = inst;
            *next += 1;
        }
        std::mem::swap(&mut f.code, &mut self.code);
    }

    /// Number the values in the order of the code again. A value from outside a
    /// loop has a smaller number than those inside.
    fn number(&mut self, f: &mut Ssa) {
        self.repr.clear();
        for block in &mut f.blocks {
            let first = narrow(self.repr.len());
            let params = block.params.len();
            for p in block.params() {
                self.values[p.index()].0 = Val::new(self.repr.len());
                self.repr.push(f.repr[p.index()]);
            }
            block.params = first..first + narrow(params);
            for (v, inst) in &mut f.code[block.range()] {
                rename(&mut f.operands, inst, &self.values);
                if *v != Val::NONE {
                    let new = Val::new(self.repr.len());
                    self.repr.push(f.repr[v.index()]);
                    self.values[v.index()].0 = new;
                    *v = new;
                }
            }
            rename_end(&mut f.operands, &mut block.end, &self.values);
        }
        std::mem::swap(&mut f.repr, &mut self.repr);
    }
}

/// Whether two instructions that `choose` can share may be the same. They have the
/// same operation and first operand, or two that look the same here.
#[expect(clippy::as_conversions, reason = "an operation has a small number")]
fn repeats(code: &[(Val, Inst)]) -> bool {
    let mut seen = [0_u64; 4];
    code.iter().any(|&(_, inst)| {
        let key = match inst {
            Inst::Length(x) => x.index(),
            Inst::Binary(op, a, _) if !op.compares() => a.index() * 29 + op as usize + 1,
            _ => return false,
        };
        let (word, bit) = (&mut seen[key / 64 % 4], 1 << (key % 64));
        let found = *word & bit != 0;
        *word |= bit;
        found
    })
}

/// Whether the first instruction of `code` gives a length that only the next one
/// uses, in a comparison. That can read the length from memory, so keeping it in
/// a register saves nothing.
fn compared(v: Val, code: &[(Val, Inst)]) -> bool {
    let mut rest = code[1..].iter().map(|c| c.1);
    matches!(code[0].1, Inst::Length(_))
        && matches!(
            rest.find(|inst| !matches!(inst, Inst::Num(_))),
            Some(Inst::Binary(op, a, b)) if op.compares() && (a == v || b == v)
        )
}

fn rename(operands: &mut [Val], inst: &mut Inst, values: &[(Val, u32)]) {
    if let Some(args) = inst.args() {
        rename_args(operands, *args, values);
    } else {
        inst.rename(|x| values[x.index()].0);
    }
}

fn rename_end(operands: &mut [Val], end: &mut End, values: &[(Val, u32)]) {
    match end {
        End::Jump(_, args) | End::Return(args) => rename_args(operands, *args, values),
        End::Branch(v, ..) => *v = values[v.index()].0,
    }
}

fn rename_args(operands: &mut [Val], args: Args, values: &[(Val, u32)]) {
    for x in &mut operands[args.range()] {
        *x = values[x.index()].0;
    }
}
