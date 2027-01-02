//! Write a new record over an old one that the function gives back.
//!
//! `{x: p.x + 1, *p}` reads the fields of `p`, releases it and makes a record of the
//! same type. The new one takes the memory of `p` if nothing else refers to it. A
//! field that stays the same then needs neither a load nor a store.
//!
//! A function that builds a tree also takes the memory for a node before it makes the
//! nodes under it.
use crate::ssa::{Args, Block, End, Host, Inst, REGISTER_ARGUMENTS, Repr, Ssa, Val};
use std::ops::Range;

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

/// A function that takes its result's storage after its ordinary arguments.
#[derive(Clone, Copy)]
struct Destination {
    arity: usize,
    words: u8,
    repr: Repr,
}

#[derive(Default)]
pub(crate) struct Renewal {
    /// The instructions that make the new records. Each path has one.
    records: Vec<usize>,
    states: Vec<State>,
    /// The record and the field that each value comes from.
    loads: Vec<(Val, u32)>,
    accepts: Vec<Option<Destination>>,
    /// The argument slot and field to read again after a descent.
    reloads: Vec<(usize, u32)>,
}

impl Renewal {
    /// A helper that takes apart a node and always makes a node can fill
    /// memory that the caller passes. All its callers are still to come.
    pub(crate) fn offer(&mut self, id: usize, f: &mut Ssa) -> Option<()> {
        let End::Return(args) = f.blocks.last()?.end else {
            return None;
        };
        let &[out] = f.args(args) else { return None };
        let repr = f.repr[out.index()].owned();
        let arity = f.arity();
        if !repr.is_record()
            || repr.can_fail()
            || arity >= REGISTER_ARGUMENTS
            || !f.repr[..arity].iter().any(|r| r.owned() == repr)
            || !f.code.iter().any(|c| matches!(c.1, Inst::Renew(..)))
            || f.code.iter().any(|c| matches!(c.1, Inst::Call(..)))
        {
            return None;
        }
        let words = self.find(f, 0, f.blocks[0].range().start, repr)?;
        let x = f.destination(repr);
        self.loads.clear();
        self.refill(f, x, 0);
        if self.accepts.len() <= id {
            self.accepts.resize(id + 1, None);
        }
        self.accepts[id] = Some(Destination { arity, words, repr });
        Some(())
    }

    /// When the caller has no old node, arrange for fresh memory instead.
    /// Insert from the end so that the earlier calls and fields keep their numbers.
    pub(crate) fn destinations(&mut self, f: &mut Ssa) {
        if self.accepts.is_empty() {
            return;
        }
        for i in (0..f.blocks.len()).rev() {
            for at in f.blocks[i].range().rev() {
                let Inst::Call(id, args) = f.code[at].1 else {
                    continue;
                };
                let Some(&Some(place)) = self.accepts.get(id.index()) else {
                    continue;
                };
                if args.len() == place.arity {
                    let x = f.make_room(i, at);
                    f.code[at].1 = Inst::Space(place.words);
                    f.repr[x.index()] = place.repr;
                    supply(f, at + 1, x);
                } else {
                    self.reload(f, i, at, args);
                }
            }
        }
        self.reloads.clear();
    }

    /// Save only the node over the recursive call. Its other fields still
    /// have the values the next call needs.
    fn reload(&self, f: &mut Ssa, i: usize, at: usize, args: Args) {
        for &(from, field) in &self.reloads {
            if args.range().contains(&from) {
                let fresh = f.make_room(i, at);
                let x = *f.args(args).last().unwrap();
                let y = f.operands[from];
                f.code[at].1 = Inst::Field(x, field);
                f.repr[fresh.index()] = f.repr[y.index()];
                f.ranges[fresh.index()] = f.ranges[y.index()];
                f.operands[from] = fresh;
            }
        }
    }

    pub(crate) fn run(&mut self, ssa: &mut Ssa, records: bool) {
        // Either this function or one it calls has to fill the memory.
        if !records && self.accepts.is_empty() {
            return;
        }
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
                    let kept = self.refill(ssa, x, taken);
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
        if ssa.blocks.len() > BLOCKS || record(ssa, 0..ssa.code.len(), repr, &[]).is_none() {
            return;
        }
        for i in 0..ssa.blocks.len() {
            if let Some((at, words)) = self.place(ssa, i, repr) {
                let x = ssa.make_room(i, at);
                ssa.code[at] = (x, Inst::Space(words));
                ssa.repr[x.index()] = repr;
                for to in &mut self.records {
                    *to += usize::from(*to >= at);
                }
                self.loads.clear();
                self.refill(ssa, x, 0);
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
        if let Some((at, words)) = record(ssa, own, repr, &self.accepts) {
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
                && let Some((at, words)) = record(ssa, block.range(), repr, &self.accepts)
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

    fn fields(&mut self, ssa: &Ssa) {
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
    }

    /// Make the records in the memory of `x`, which has some of the fields already.
    fn refill(&mut self, ssa: &mut Ssa, x: Val, taken: u16) -> u16 {
        self.fields(ssa);
        let mut all = 0;
        for &at in &self.records {
            if let Inst::Call(id, args) = ssa.code[at].1 {
                let words = self.accepts[id.index()].unwrap().words;
                for (slot, &y) in (ssa.operands.len()..).zip(ssa.args(args)) {
                    let (parent, field) = self.loads[y.index()];
                    if parent == x
                        && field > 0
                        && field < u32::from(words)
                        && taken & (1 << field) != 0
                    {
                        self.reloads.push((slot, field));
                        all |= 1 << field;
                    }
                }
                supply(ssa, at, x);
                continue;
            }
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

/// Pass the address of the destination as the final argument.
fn supply(f: &mut Ssa, at: usize, x: Val) {
    let Inst::Call(id, args) = f.code[at].1 else {
        unreachable!()
    };
    let start = f.operands.len();
    f.operands.extend_from_within(args.range());
    f.operands.push(x);
    f.code[at].1 = Inst::Call(id, Args::new(start..f.operands.len()));
}

/// The first new record of a type, and its size.
fn record(
    ssa: &Ssa,
    code: Range<usize>,
    repr: Repr,
    accepts: &[Option<Destination>],
) -> Option<(usize, u8)> {
    code.into_iter().find_map(|at| match ssa.code[at] {
        (_, Inst::Call(id, args)) => {
            let place = accepts.get(id.index())?.as_ref()?;
            (place.repr == repr.owned() && args.len() == place.arity).then_some((at, place.words))
        }
        (v, Inst::Record(args))
            if ssa.repr[v.index()].owned() == repr.owned()
                && (1..=FIELDS).contains(&args.len()) =>
        {
            Some((at, u8::try_from(args.len()).unwrap()))
        }
        _ => None,
    })
}
