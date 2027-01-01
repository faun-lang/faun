//! Write a new record over an old one that the function gives back.
//!
//! `{x: p.x + 1, *p}` reads the fields of `p`, releases it and makes a record of the
//! same type. The new one takes the memory of `p` if nothing else refers to it. A
//! field that stays the same then needs neither a load nor a store.
//!
//! A function that builds a tree also takes the memory for a node before it makes the
//! nodes under it.
use crate::{
    range::Range,
    ssa::{Args, Block, End, Host, Inst, Repr, Ssa, Val, narrow},
};
use std::ops;

/// The most fields that a mask describes.
const FIELDS: usize = 16;
/// Look for a later block only in a function with at most this many.
const BLOCKS: usize = 256;

/// Whether a block has the memory of the old record, which no new one has yet.
#[derive(Clone, Copy, Default, PartialEq)]
enum State {
    #[default]
    Without,
    /// From its start to its end.
    Keeps,
    /// Until it makes the new record.
    Fills,
}

#[derive(Default)]
pub(crate) struct Renewal {
    /// The instructions that make the new records. Each path has one.
    records: Vec<usize>,
    states: Vec<State>,
    /// The record and the field that each value comes from.
    loads: Vec<(Val, u32)>,
}

impl Renewal {
    pub(crate) fn run(&mut self, ssa: &mut Ssa) {
        self.loads.clear();
        for i in 0..ssa.blocks.len() {
            for at in ssa.blocks[i].range() {
                let (x, taken, numbers) = match ssa.code[at].1 {
                    Inst::ReleaseRest(x, taken, numbers) => (x, taken, numbers),
                    Inst::Effect(Host::Drop, x) => (x, 0, 0),
                    _ => continue,
                };
                let repr = ssa.repr[x.index()];
                if repr.is_record()
                    && !repr.can_fail()
                    && let Some(words) = self.find(ssa, i, at + 1, repr)
                {
                    let kept = self.refill(ssa, x);
                    ssa.code[at].1 = Inst::Renew(x, taken, numbers, kept, words);
                }
            }
        }
    }

    /// If a call gives a record and every path then makes one of the same type, take the
    /// memory for that before the call. The caller's node then comes before those
    /// under it, which is the order that most programs read them in.
    pub(crate) fn early(&mut self, ssa: &mut Ssa) {
        let certain = |r: &Repr| r.is_record() && !r.can_fail();
        let Some(repr) = ssa.code.iter().filter_map(|c| given(ssa, c)).find(certain) else {
            return;
        };
        if ssa.blocks.len() > BLOCKS || record(ssa, 0..ssa.code.len(), repr).is_none() {
            return;
        }
        for i in 0..ssa.blocks.len() {
            if let Some((at, words)) = self.place(ssa, i, repr) {
                let x = make_room(ssa, i, at);
                ssa.code[at] = (x, Inst::Space(words));
                ssa.repr[x.index()] = repr;
                for to in &mut self.records {
                    *to += usize::from(*to >= at);
                }
                self.loads.clear();
                self.refill(ssa, x);
                return;
            }
        }
    }

    /// Where block `i` can take the memory for a record before a call gives another
    /// one, and the size of the record.
    fn place(&mut self, ssa: &Ssa, i: usize, repr: Repr) -> Option<(usize, u8)> {
        let call = |block: &Block| {
            let mut code = ssa.code[block.range()].iter();
            code.position(|c| given(ssa, c) == Some(repr))
        };
        let (block, range) = (&ssa.blocks[i], ssa.blocks[i].range());
        let own = call(block);
        // A test has to stay next to its branch.
        if own.is_none() && matches!(block.end, End::Branch(..)) {
            return None;
        }
        let mut at = own.map_or(range.end, |at| range.start + at);
        while own.is_some() && matches!(ssa.code[at].1, Inst::Result(_)) {
            at -= 1;
        }
        let words = self.find(ssa, i, at, repr)?;
        let mut later = self.states.iter().zip(&ssa.blocks).skip(i + 1);
        let calls =
            own.is_some() || later.any(|(s, block)| *s == State::Keeps && call(block).is_some());
        calls.then_some((at, words))
    }

    /// Find a new record on every path from `at` in block `i`. Return their size.
    fn find(&mut self, ssa: &Ssa, i: usize, at: usize, repr: Repr) -> Option<u8> {
        self.records.clear();
        self.states.clear();
        let own = at..ssa.blocks[i].range().end;
        if let Some((at, words)) = record(ssa, own, repr) {
            self.records.push(at);
            return Some(words);
        }
        if ssa.blocks.len() > BLOCKS {
            return None;
        }
        self.states.resize(ssa.blocks.len(), State::Without);
        self.states[i] = State::Keeps;
        let mut size = None;
        for (b, block) in ssa.blocks.iter().enumerate().skip(i) {
            if self.states[b] == State::Without {
                continue;
            }
            if b != i
                && let Some((at, words)) = record(ssa, block.range(), repr)
            {
                if size.replace(words).is_some_and(|size| size != words) {
                    return None;
                }
                self.records.push(at);
                self.states[b] = State::Fills;
                continue;
            }
            if self.leaves(block.end, b, i) {
                return None;
            }
        }
        size.filter(|_| self.closed(ssa, i))
    }

    /// Pass the memory on from block `b`. Return whether a path can go without a new
    /// record, because it returns or goes back to `start` or above.
    fn leaves(&mut self, mut end: End, b: usize, start: usize) -> bool {
        let mut leaves = matches!(end, End::Return(_));
        end.each_target(|to| {
            if to.index() > b {
                self.states[to.index()] = State::Keeps;
            } else {
                leaves |= to.index() <= start;
            }
        });
        leaves
    }

    /// Make the records in the memory of `x`, which has some of the fields already.
    fn refill(&mut self, ssa: &mut Ssa, x: Val) -> u16 {
        if self.loads.is_empty() {
            self.loads.resize(ssa.repr.len(), (Val::NONE, 0));
            for block in &ssa.blocks {
                for &(v, inst) in &ssa.code[block.range()] {
                    if let Inst::Field(y, i) = inst {
                        self.loads[v.index()] = (y, i);
                    }
                }
            }
        }
        let mut all = 0;
        for &at in &self.records {
            let Inst::Record(args) = ssa.code[at].1 else {
                unreachable!()
            };
            let start = ssa.operands.len();
            ssa.operands.push(x);
            let mut kept = 0;
            for (i, from) in (0..).zip(args.range()) {
                let v = ssa.operands[from];
                kept |= u16::from(self.loads[v.index()] == (x, i)) << i;
                ssa.operands.push(v);
            }
            ssa.code[at].1 = Inst::Refill(Args::new(start..ssa.operands.len()), kept);
            all |= kept;
        }
        all
    }

    /// Whether every way into a block with the memory comes from another one.
    fn closed(&self, ssa: &Ssa, i: usize) -> bool {
        let mut closed = true;
        for (block, &from) in ssa.blocks.iter().zip(&self.states) {
            let mut end = block.end;
            end.each_target(|to| {
                let to = to.index();
                closed &= from == State::Keeps || to == i || self.states[to] == State::Without;
            });
        }
        closed
    }
}

/// What an instruction defines, if a call gives it.
fn given(ssa: &Ssa, &(v, inst): &(Val, Inst)) -> Option<Repr> {
    matches!(inst, Inst::Call(..) | Inst::Result(_)).then(|| ssa.repr[v.index()].owned())
}

/// Make room for an instruction at `at` in block `i`. Return the value it defines.
/// Later values are numbered after it.
fn make_room(ssa: &mut Ssa, i: usize, at: usize) -> Val {
    let own = ssa.code[at..ssa.blocks[i].range().end].iter();
    let x = own.map(|c| c.0).find(|&v| v != Val::NONE);
    let after = || {
        ssa.blocks[i + 1..]
            .iter()
            .flat_map(|b| b.params().chain(ssa.code[b.range()].iter().map(|c| c.0)))
            .find(|&v| v != Val::NONE)
    };
    let x = x.or_else(after).unwrap_or_else(|| Val::new(ssa.repr.len()));
    let moved = |v: Val| if v != Val::NONE && v >= x { v + 1 } else { v };
    for v in &mut ssa.operands {
        *v = moved(*v);
    }
    for (v, inst) in &mut ssa.code {
        *v = moved(*v);
        inst.rename(moved);
    }
    for (b, block) in ssa.blocks.iter_mut().enumerate() {
        if let End::Branch(v, ..) = &mut block.end {
            *v = moved(*v);
        }
        if block.params.start >= narrow(x.index()) {
            block.params.start += 1;
            block.params.end += 1;
        }
        // A loop's header can come from elsewhere in the code.
        if b == i {
            block.code.end += 1;
        } else if block.code.start >= narrow(at) {
            block.code.start += 1;
            block.code.end += 1;
        }
    }
    ssa.code.insert(at, (x, Inst::Argc));
    ssa.repr.insert(x.index(), Repr::WORD);
    ssa.ranges.insert(x.index(), Range::ANY);
    x
}

/// The first new record of a type, and its size.
fn record(ssa: &Ssa, code: ops::Range<usize>, repr: Repr) -> Option<(usize, u8)> {
    code.into_iter().find_map(|at| match ssa.code[at] {
        (v, Inst::Record(args))
            if ssa.repr[v.index()].owned() == repr.owned()
                && (1..=FIELDS).contains(&args.len()) =>
        {
            Some((at, u8::try_from(args.len()).unwrap()))
        }
        _ => None,
    })
}
