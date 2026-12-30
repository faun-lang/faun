//! Compute what a loop doesn't change once, before the loop. Inside a loop,
//! compute a repeated value once too.
//!
//! This runs before anything counts references, so an instruction can move as
//! long as its operands are defined.
use crate::{
    check::payload,
    ssa::{Args, Bin, BlockId, End, Inst, Repr, Ssa, Val, narrow, wide},
};
use std::cmp::Reverse;

mod cells;

#[derive(Default)]
pub(crate) struct Loops {
    /// The outer ones come first.
    all: Vec<Loop>,
    /// The loop around each block, counted from 1.
    around: Vec<u32>,
    /// The last block that every path to a block goes through.
    above: Vec<u32>,
    /// The lists and records that something writes to.
    written: Vec<Val>,
    /// What to use for each value, and the block that defines it.
    values: Vec<(Val, u32)>,
    /// Instructions seen in this function, by their hash. A later one can
    /// take the place of another.
    seen: Vec<(Key, Val)>,
    /// The block that each instruction moves to, `NUMBERS` or `GONE`.
    places: Vec<u32>,
    /// Where the next instruction of each block goes.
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

/// What an instruction computes: its kind, the type of its result and its operands.
type Key = (u8, Repr, [u32; 2]);

impl Loops {
    pub(crate) fn run(&mut self, f: &mut Ssa) {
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
        if !self.all.is_empty() {
            // An outer loop starts before those in it. Several jumps can go back
            // to one header.
            self.all
                .sort_unstable_by_key(|l| (l.header, Reverse(l.last)));
            self.all.dedup_by_key(|l| l.header);
            self.nest(f);
            self.place(f);
            self.arrange(f);
            self.number(f);
        }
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

    /// Choose a block for each instruction.
    fn place(&mut self, f: &mut Ssa) {
        self.values.clear();
        self.values.resize(f.repr.len(), (Val::NONE, 0));
        // Some instructions may be in no block.
        self.places.clear();
        self.places.resize(f.code.len(), GONE);
        self.written.clear();
        for &(_, inst) in &f.code {
            if let Inst::Store(x, ..) = inst
                && self.written.last() != Some(&x)
            {
                self.written.push(x);
            }
        }
        self.seen.clear();
        self.seen.resize(256, ((0, Repr::WORD, [0; 2]), Val::NONE));
        for i in 0..f.blocks.len() {
            let block = f.blocks[i].clone();
            let here = narrow(i);
            for p in block.params() {
                self.values[p.index()] = (p, here);
            }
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
                    self.values[v.index()] = (v, if to == NUMBERS { 0 } else { to });
                }
            }
            rename_end(&mut f.operands, &mut f.blocks[i].end, &self.values);
        }
    }

    /// The block for one instruction, unless an earlier value takes its place.
    fn choose(&mut self, f: &Ssa, v: Val, inst: Inst, here: u32) -> u32 {
        // A number needs no code, so any block will do. One alone in a block keeps
        // jumps from skipping it.
        let block = &f.blocks[wide(here)];
        let number =
            matches!(inst, Inst::Num(_)) && (block.params.is_empty() || block.code.len() > 1);
        if !number && self.around[wide(here)] == 0 {
            return here;
        }
        let Some(key) = self.key(f, v, inst) else {
            return here;
        };
        let slot = hash(key);
        let (other, old) = self.seen[slot];
        if old != Val::NONE && other == key && self.precedes(self.values[old.index()].1, here) {
            self.values[v.index()] = self.values[old.index()];
            return GONE;
        }
        self.seen[slot] = (key, v);
        if number {
            NUMBERS
        } else {
            self.outside(f, (v, inst), here)
        }
    }

    /// The block before the outermost loop that doesn't change an operand.
    fn outside(&self, f: &Ssa, (v, inst): (Val, Inst), mut to: u32) -> u32 {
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
            if inside {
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

    /// What an instruction computes, if it has no effect and always gives the same.
    fn key(&self, f: &Ssa, v: Val, inst: Inst) -> Option<Key> {
        #[expect(
            clippy::as_conversions,
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "a number has two halves, and there are few operations"
        )]
        let (kind, operands) = match inst {
            Inst::Num(n) => (0, [n, n >> 32].map(|n| n as u32)),
            // The loop that fills a list can change its length.
            Inst::Length(x) if !self.written.contains(&x) => (1, [narrow(x.index()), 0]),
            // A branch can use the flags of a comparison just before it.
            Inst::Binary(op, a, b) if !op.compares() => {
                (2 + op as u8, [a, b].map(|x| narrow(x.index())))
            }
            _ => return None,
        };
        Some((kind, f.repr[v.index()], operands))
    }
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

/// Where to look for an instruction among those seen.
fn hash((kind, _, [a, b]): Key) -> usize {
    let mixed = (a ^ b.rotate_left(16) ^ u32::from(kind) << 8).wrapping_mul(0x9e37_79b1);
    mixed.to_le_bytes()[3].into()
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
