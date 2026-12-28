//! Find which lists and data values can have several owners at run time.
//!
//! A list or a cell has a bit that says whether it's shared. A value starts
//! with one owner. This pass sets the bit where a program keeps a value that
//! it also gives away, and turns the copy before an update into a test of it.
//! A field of a shared value becomes shared when it's read to be given away.

use crate::{
    Emitter,
    check::{EMPTY, END_RECORD, INTS, RECORD, ROWS, TEXT, TEXTS, Ty, payload},
    front::loops::item,
    ssa::{Args, BlockId, End, FunId, Host, Inst, Repr, Ssa, Val, narrow, wide},
};
use std::{cell::Cell, ops::Range};

mod fields;

/// Where a value has its bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owned {
    /// In the header of a list or a record.
    Header,
    /// In the tag of a cell.
    Tag,
}

impl Owned {
    /// The distance from a pointer to the byte with the bit.
    #[must_use]
    pub const fn offset(self) -> i32 {
        match self {
            Self::Header => -8,
            Self::Tag => 12,
        }
    }
}

/// The bit in the tag of a cell without fields, which every use shares.
pub(crate) const SHARED: i64 = 4 << 32;

/// Which records contain a list or a cell, by type.
#[derive(Debug, Default)]
pub(crate) struct Layouts(pub(crate) Vec<Option<Owned>>);

impl Layouts {
    fn of(&self, t: Ty) -> Option<Owned> {
        match payload(t).unwrap_or(t) {
            EMPTY | TEXT | TEXTS | INTS..=ROWS => Some(Owned::Header),
            t @ RECORD..=END_RECORD => {
                let known = self.0.get(wide(t - RECORD));
                known.copied().unwrap_or(Some(Owned::Tag))
            }
            _ => None,
        }
    }

    /// Where the items of a list have their bit.
    fn items(&self, ssa: &Ssa, list: Val) -> Option<Owned> {
        let t = ssa.repr[list.index()].ty();
        self.of(item(payload(t).unwrap_or(t))?)
    }
}

/// Which parameters a function takes from its caller.
#[derive(Clone, Copy, Default)]
enum Mode {
    #[default]
    New,
    Open,
    /// A function that this one calls took every parameter to be given away.
    Assumed,
    Done(u128),
}

#[derive(Default)]
pub(crate) struct Program {
    layouts: Layouts,
    functions: Vec<Ssa>,
    /// The functions in the order in which they were compiled.
    order: Vec<usize>,
    /// Whether a constant waits. The next ones do too, to keep their order.
    waits: bool,
    modes: Vec<Mode>,
    /// Memory for the next scan.
    spare: (Found, Live),
}

const fn takes(mask: u128, i: usize) -> bool {
    i >= 128 || mask >> i & 1 != 0
}

impl Program {
    pub(crate) fn new(layouts: Layouts) -> Self {
        Self {
            layouts,
            ..Self::default()
        }
    }

    pub(crate) fn add(&mut self, id: usize, ssa: &mut Ssa, emitter: &mut dyn Emitter) {
        if self.modes.len() <= id {
            self.functions.resize_with(id + 1, Ssa::default);
            self.modes.resize(id + 1, Mode::New);
        }
        let waits = ssa.constant && self.waits;
        if !waits && !self.shares(ssa) {
            self.modes[id] = Mode::Done(0);
        } else if !waits && self.known(id, ssa) {
            let mask = Scan::new(self, id, ssa).run();
            self.modes[id] = Mode::Done(mask);
        } else {
            self.functions[id] = ssa.clone();
            self.waits |= ssa.constant;
            return self.order.push(id);
        }
        emitter.function(FunId::new(id), ssa);
    }

    /// Whether it's known what each function takes that this one calls.
    fn known(&self, id: usize, ssa: &Ssa) -> bool {
        let mut code = ssa.blocks.iter().flat_map(|b| &ssa.code[b.range()]);
        code.all(|c| match c.1 {
            Inst::Call(f, _) if f.index() != id => {
                matches!(self.modes.get(f.index()), Some(Mode::Done(_)))
            }
            _ => true,
        })
    }

    fn tracked(&self, ssa: &Ssa, v: Val) -> bool {
        v != Val::NONE && self.layouts.of(ssa.repr[v.index()].ty()).is_some()
    }

    /// Whether a function can keep a value that it also gives away.
    fn shares(&self, ssa: &Ssa) -> bool {
        if !ssa.repr.iter().any(|t| self.layouts.of(t.ty()).is_some()) {
            return false;
        }
        let mut borrowed = ssa.blocks[0].params().any(|p| self.tracked(ssa, p));
        let mut returned = 0;
        for block in &ssa.blocks {
            for &(v, inst) in &ssa.code[block.range()] {
                if let Inst::Field(..) | Inst::Read(..) | Inst::Global(_) = inst {
                    borrowed |= self.tracked(ssa, v);
                } else if self.gives(ssa, inst) {
                    return true;
                }
            }
            if let End::Return(args) = block.end {
                let args = ssa.args(args).iter();
                returned = args.filter(|&&v| self.tracked(ssa, v)).count();
            }
        }
        returned > 1 || returned == 1 && borrowed
    }

    /// Whether an instruction can give a value away or change a parameter.
    fn gives(&self, ssa: &Ssa, inst: Inst) -> bool {
        let (op, args) = match inst {
            Inst::Store(_, _, x) => return self.tracked(ssa, x),
            Inst::Record(args, _) | Inst::Call(_, args) | Inst::Alloc(args, _) => {
                return ssa.args(args).iter().any(|&v| self.tracked(ssa, v));
            }
            Inst::Host(Host::CopyList, _) => return true,
            Inst::Host(op, args) => (op, ssa.args(args)),
            _ => return false,
        };
        let given = match op {
            Host::Cons | Host::RepeatWord => Some(0),
            Host::Append => Some(1),
            Host::SetWord => Some(2),
            _ => None,
        };
        given.is_some_and(|i| self.tracked(ssa, args[i]))
            || args.iter().any(|&v| {
                let changed = v.index() < ssa.arity();
                self.tracked(ssa, v) && (changed || self.layouts.items(ssa, v).is_some())
            })
    }

    /// Mark the shared values of every function and emit it.
    pub(crate) fn emit(&mut self, emitter: &mut dyn Emitter) {
        for id in std::mem::take(&mut self.order) {
            self.scan(id);
            emitter.function(FunId::new(id), &self.functions[id]);
        }
    }

    /// Scan a function after the ones that it calls.
    fn scan(&mut self, id: usize) {
        let mut waiting = vec![id];
        while let Some(&id) = waiting.last() {
            match self.modes[id] {
                Mode::New => {
                    self.modes[id] = Mode::Open;
                    let ssa = &self.functions[id];
                    for block in &ssa.blocks {
                        for &(_, inst) in &ssa.code[block.range()] {
                            if let Inst::Call(f, _) = inst
                                && matches!(self.modes[f.index()], Mode::New)
                            {
                                waiting.push(f.index());
                            }
                        }
                    }
                    continue;
                }
                Mode::Done(_) => {}
                Mode::Open | Mode::Assumed => {
                    let mut ssa = std::mem::take(&mut self.functions[id]);
                    let mask = Scan::new(self, id, &mut ssa).run();
                    self.functions[id] = ssa;
                    self.modes[id] = Mode::Done(mask);
                }
            }
            waiting.pop();
        }
    }

    /// What a function takes. One that isn't scanned yet has to take
    /// everything.
    fn mask(&mut self, id: usize) -> u128 {
        if let Mode::Done(mask) = self.modes[id] {
            return mask;
        }
        self.modes[id] = Mode::Assumed;
        u128::MAX
    }
}

/// A set of numbers. The first word needs no allocation.
#[derive(Clone, Default, PartialEq, Eq)]
struct Bits(u64, Vec<u64>);

impl Bits {
    fn clear(&mut self) {
        self.0 = 0;
        self.1.clear();
    }

    fn copy(&mut self, other: &Self) {
        self.clear();
        self.extend(other);
    }

    fn insert(&mut self, i: usize) {
        if i < 64 {
            self.0 |= 1 << i;
            return;
        }
        let at = i / 64 - 1;
        if self.1.len() <= at {
            self.1.resize(at + 1, 0);
        }
        self.1[at] |= 1 << (i % 64);
    }

    fn remove(&mut self, i: usize) {
        if i < 64 {
            self.0 &= !(1 << i);
        } else if let Some(word) = self.1.get_mut(i / 64 - 1) {
            *word &= !(1 << (i % 64));
        }
    }

    /// Remove the numbers from `end`.
    fn truncate(&mut self, end: usize) {
        let kept = (1 << (end % 64)) - 1;
        if end < 64 {
            self.0 &= kept;
            return self.1.clear();
        }
        self.1.truncate(end / 64);
        if let Some(word) = self.1.get_mut(end / 64 - 1) {
            *word &= kept;
        }
    }

    fn contains(&self, i: usize) -> bool {
        let word = if i < 64 {
            Some(&self.0)
        } else {
            self.1.get(i / 64 - 1)
        };
        word.is_some_and(|w| w >> (i % 64) & 1 != 0)
    }

    fn extend(&mut self, other: &Self) {
        self.0 |= other.0;
        if other.1.is_empty() {
            return;
        }
        if self.1.len() < other.1.len() {
            self.1.resize(other.1.len(), 0);
        }
        for (a, b) in self.1.iter_mut().zip(&other.1) {
            *a |= b;
        }
    }

    fn iter(&self) -> impl Iterator<Item = usize> {
        let words = std::iter::once(&self.0).chain(&self.1);
        words.enumerate().flat_map(|(i, &word)| {
            std::iter::successors((word != 0).then_some(word), |w| {
                let rest = w & (w - 1);
                (rest != 0).then_some(rest)
            })
            .map(move |w| i * 64 + wide(w.trailing_zeros()))
        })
    }
}

/// What the code after a point still needs.
#[derive(Default)]
struct Live {
    values: Bits,
    /// The places that it reads a pointer from.
    places: Bits,
    /// A list and the position of an item that it replaces without reading it.
    hole: Option<(Val, Val)>,
}

impl Live {
    /// Reuse the memory of the sets.
    fn copy(&mut self, other: &Self) {
        self.values.copy(&other.values);
        self.places.copy(&other.places);
        self.hole = other.hole;
    }

    fn clear(&mut self) {
        self.values.clear();
        self.places.clear();
        self.hole = None;
    }

    fn merge(&mut self, other: &Self) {
        let kept = |a: &Self, b: &Self| match a.hole {
            Some((list, _)) if a.hole == b.hole || !b.values.contains(list.index()) => a.hole,
            _ => None,
        };
        self.hole = kept(self, other).or_else(|| kept(other, self));
        self.values.extend(&other.values);
        self.places.extend(&other.places);
    }
}

/// A value, a field of a place or any item of the list in it.
#[derive(Clone, Copy)]
struct Place {
    parent: u32,
    root: Val,
    /// Whether the path from the root reads an item.
    item: bool,
    /// The field that it is, its last child and the child before it.
    key: u32,
    child: u32,
    sibling: u32,
}

const NONE: u32 = u32::MAX;
const ITEM: u32 = u32::MAX - 1;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Give,
    Return,
}

/// What a scan finds. The next one uses the same memory.
#[derive(Default)]
struct Found {
    kinds: Vec<Option<Owned>>,
    /// The place of each value, and what it was read from.
    place: Vec<u32>,
    base: Vec<Val>,
    places: Vec<Place>,
    /// Values that this function doesn't own, such as constants.
    foreign: Bits,
    /// Each block parameter with what it can be, in order.
    joins: Vec<(Val, Val)>,
    /// The ones that only read their values.
    readers: Bits,
    /// Values that are given away if what they were read from has one owner.
    moved: Bits,
    before: Vec<Live>,
    /// The instructions with a value that has a bit, and the end of each
    /// block's.
    steps: Vec<u32>,
    ends: Vec<usize>,
    /// Instructions to add before a position, or to replace the one that
    /// defines the same value there.
    edits: Vec<(usize, (Val, Inst))>,
    starts: Vec<usize>,
}

impl Found {
    fn reset(&mut self, ssa: &Ssa, layouts: &Layouts) {
        let n = ssa.repr.len();
        self.kinds.clear();
        self.kinds
            .extend(ssa.repr.iter().map(|t| layouts.of(t.ty())));
        self.place.clear();
        self.place.resize(n, NONE);
        self.base.clear();
        self.base.resize(n, Val::NONE);
        self.places.clear();
        self.foreign.clear();
        self.joins.clear();
        self.readers.clear();
        self.steps.clear();
        self.ends.clear();
        self.starts.clear();
        self.starts.resize(ssa.blocks.len(), 0);
        if self.before.len() < ssa.blocks.len() {
            self.before.resize_with(ssa.blocks.len(), Live::default);
        }
    }
}

struct Scan<'p, 's> {
    program: &'p mut Program,
    ssa: &'s mut Ssa,
    id: usize,
    found: Found,
    live: Live,
    /// The parameters that the function takes, as far as this pass knows.
    mask: u128,
    /// The parameters that this pass didn't take.
    kept: u128,
    /// Whether something in this pass depends on what a reader reads.
    joined: Cell<bool>,
    /// Whether nothing depended on the readers that this pass removed.
    settled: bool,
}

impl<'p, 's> Scan<'p, 's> {
    /// Find the place of each value.
    fn new(program: &'p mut Program, id: usize, ssa: &'s mut Ssa) -> Self {
        let layouts = &program.layouts;
        fields::read(ssa, layouts);
        let (mut found, live) = std::mem::take(&mut program.spare);
        found.reset(ssa, &program.layouts);
        let mut scan = Scan {
            program,
            ssa,
            id,
            found,
            live,
            mask: 0,
            kept: 0,
            joined: Cell::default(),
            settled: true,
        };
        for i in 0..scan.ssa.blocks.len() {
            for p in scan.ssa.blocks[i].params() {
                scan.root(p);
            }
            for j in scan.ssa.blocks[i].range() {
                scan.define(j);
            }
            scan.found.ends.push(scan.found.steps.len());
        }
        scan.join();
        scan
    }

    /// Decide which parameters the function takes, and write the edits.
    fn run(mut self) -> u128 {
        let sizes = (self.ssa.repr.len(), self.ssa.operands.len());
        loop {
            self.ssa.repr.truncate(sizes.0);
            self.ssa.operands.truncate(sizes.1);
            self.function();
            if matches!(self.program.modes[self.id], Mode::Assumed) {
                self.mask = u128::MAX;
            }
            if self.settled && self.mask & self.kept == 0 {
                break;
            }
        }
        rebuild(self.ssa, &self.found.starts, &mut self.found.edits);
        self.program.spare = (self.found, self.live);
        self.mask
    }

    fn join(&mut self) {
        for (i, block) in self.ssa.blocks.iter().enumerate() {
            let End::Jump(to, args) = block.end else {
                continue;
            };
            let params = self.ssa.blocks[to.index()].params();
            for (p, &x) in params.zip(self.ssa.args(args)) {
                if to.index() <= i {
                    self.found.readers.remove(p.index());
                } else if self.found.kinds[p.index()].is_some() {
                    self.found.readers.insert(p.index());
                    self.found.joins.push((p, x));
                }
            }
        }
        self.found.joins.sort_unstable();
    }

    /// Whether a value is a block parameter that doesn't own what it gets.
    fn reads(&self, v: Val) -> Option<&[(Val, Val)]> {
        self.found.readers.contains(v.index()).then(|| {
            let joins = &self.found.joins;
            let first = joins.partition_point(|j| j.0 < v);
            let count = joins[first..].partition_point(|j| j.0 == v);
            &joins[first..first + count]
        })
    }

    fn tracked(&self, v: Val) -> bool {
        self.found.kinds[v.index()].is_some()
    }

    fn root(&mut self, v: Val) {
        if self.tracked(v) {
            self.found.place[v.index()] = self.add(Place {
                parent: NONE,
                root: v,
                item: false,
                key: NONE,
                child: NONE,
                sibling: NONE,
            });
        }
    }

    fn add(&mut self, place: Place) -> u32 {
        self.found.places.push(place);
        narrow(self.found.places.len() - 1)
    }

    fn define(&mut self, j: usize) {
        let (v, inst) = self.ssa.code[j];
        let mut uses = false;
        inst.inputs(&self.ssa.operands, |x| uses |= self.tracked(x));
        let defines = v != Val::NONE && self.tracked(v);
        if uses || defines {
            self.found.steps.push(narrow(j));
        }
        if !defines {
            return;
        }
        let (base, key) = match inst {
            Inst::Field(base, i) => (base, i),
            Inst::Read(list, _) => (list, ITEM),
            Inst::Num(_) | Inst::Literal(..) => return,
            _ => {
                if matches!(inst, Inst::Global(_)) {
                    self.found.foreign.insert(v.index());
                }
                return self.root(v);
            }
        };
        let parent = self.found.place[base.index()];
        if parent == NONE {
            self.found.foreign.insert(v.index());
            return self.root(v);
        }
        self.found.base[v.index()] = base;
        self.found.place[v.index()] = self.child(parent, key);
    }

    /// The place of a field or an item, which can be known already.
    fn child(&mut self, parent: u32, key: u32) -> u32 {
        let outer = self.found.places[wide(parent)];
        let mut place = outer.child;
        while place != NONE {
            let known = self.found.places[wide(place)];
            if known.key == key {
                return place;
            }
            place = known.sibling;
        }
        let place = self.add(Place {
            parent,
            item: outer.item || key == ITEM,
            key,
            child: NONE,
            sibling: outer.child,
            ..outer
        });
        self.found.places[wide(parent)].child = place;
        place
    }

    /// Whether the value in one place contains another.
    fn contains(&self, outer: u32, mut inner: u32) -> bool {
        while inner > outer && inner != NONE {
            inner = self.found.places[wide(inner)].parent;
        }
        inner == outer
    }

    fn steps(&self, block: usize) -> Range<usize> {
        let before = block.checked_sub(1).map_or(0, |b| self.found.ends[b]);
        before..self.found.ends[block]
    }

    /// Find what to mark.
    fn function(&mut self) {
        self.kept = 0;
        self.joined.set(false);
        self.found.edits.clear();
        self.found.moved.clear();
        self.settled = true;
        for i in (0..self.ssa.blocks.len()).rev() {
            self.found.starts[i] = self.found.edits.len();
            let block = self.ssa.blocks[i].clone();
            self.after(i, block.end);
            let end = wide(block.code.end);
            match block.end {
                End::Jump(to, args) => self.jump(end, to, args),
                End::Return(args) => self.give_all(end, args, Use::Return),
                End::Branch(..) => {}
            }
            for step in self.steps(i).rev() {
                self.instruction(wide(self.found.steps[step]));
            }
            for p in block.params() {
                self.live.values.remove(p.index());
            }
            std::mem::swap(&mut self.found.before[i], &mut self.live);
        }
    }

    fn after(&mut self, i: usize, end: End) {
        match end {
            End::Return(_) => self.live.clear(),
            End::Branch(_, yes, no) => {
                self.live.copy(&self.found.before[yes.index()]);
                self.live.merge(&self.found.before[no.index()]);
            }
            End::Jump(to, _) if to.index() > i => self.live.copy(&self.found.before[to.index()]),
            End::Jump(to, _) => {
                let mut live = std::mem::take(&mut self.live);
                self.repeated(&mut live, to.index(), i);
                self.live = live;
            }
        }
    }

    /// What the next iteration of a loop needs from outside it, and what the
    /// code after the loop needs.
    fn repeated(&self, live: &mut Live, header: usize, last: usize) {
        match self.ssa.blocks[header].end {
            End::Branch(_, _, done) => live.copy(&self.found.before[done.index()]),
            _ => live.clear(),
        }
        live.hole = None;
        // Every iteration defines the values of the loop again.
        let first = wide(self.ssa.blocks[header].params.start);
        let outside = |x: Val| x.index() < first;
        live.values.truncate(first);
        for i in header..=last {
            for &step in &self.found.steps[self.steps(i)] {
                let (v, inst) = self.ssa.code[wide(step)];
                if let Inst::Field(..) | Inst::Read(..) = inst
                    && v != Val::NONE
                    && self.found.place[v.index()] != NONE
                {
                    live.places.insert(wide(self.found.place[v.index()]));
                    if let Inst::Field(..) = inst {
                        continue;
                    }
                }
                inst.inputs(&self.ssa.operands, |x| {
                    if self.tracked(x) && outside(x) {
                        live.values.insert(x.index());
                    }
                });
            }
            if let End::Jump(_, args) = self.ssa.blocks[i].end {
                for &x in self.ssa.args(args) {
                    if self.tracked(x) && outside(x) {
                        live.values.insert(x.index());
                    }
                }
            }
        }
        for (i, place) in self.found.places.iter().enumerate() {
            if !outside(place.root) {
                live.places.remove(i);
            }
        }
    }

    fn borrow(&mut self, v: Val) {
        if self.tracked(v) {
            self.live.values.insert(v.index());
            if self.live.hole.is_some_and(|h| h.0 == v) {
                self.live.hole = None;
            }
        }
    }

    fn jump(&mut self, at: usize, to: BlockId, args: Args) {
        let first = self.ssa.blocks[to.index()].params.start;
        let params = wide(first)..wide(first) + args.len();
        for (p, i) in params.clone().zip(args.range()) {
            if self.found.readers.contains(p) {
                self.borrow(self.ssa.operands[i]);
            }
        }
        for (p, i) in params.zip(args.range()).rev() {
            if !self.found.readers.contains(p) {
                self.give(at, self.ssa.operands[i], Use::Give);
            }
        }
    }

    fn give_all(&mut self, at: usize, args: Args, how: Use) {
        for i in args.range().rev() {
            self.give(at, self.ssa.operands[i], how);
        }
    }

    /// Whether a value comes from the item that the hole replaces.
    fn replaced(&self, mut v: Val) -> bool {
        let Some((list, at)) = self.live.hole else {
            return false;
        };
        while self.found.base[v.index()] != Val::NONE {
            let base = self.found.base[v.index()];
            if base == list {
                let mut code = self.ssa.code.iter();
                return code
                    .find(|c| c.0 == v)
                    .is_some_and(|c| matches!(c.1, Inst::Read(_, i) if i == at));
            }
            v = base;
        }
        false
    }

    /// Whether one place can contain another, and the other way around.
    fn relation(&self, a: u32, b: u32) -> (bool, bool) {
        if a == NONE || b == NONE {
            return (false, false);
        }
        let roots = [a, b].map(|p| self.found.places[wide(p)].root);
        if roots[0] == roots[1] {
            return (self.contains(a, b), self.contains(b, a));
        }
        if !roots.iter().any(|r| self.found.readers.contains(r.index())) {
            return (false, false);
        }
        let meets = |place: u32, other: u32| {
            let Place { root, parent, .. } = self.found.places[wide(place)];
            let mut found = (false, false);
            for (_, x) in self.reads(root).into_iter().flatten() {
                let (outside, within) = self.relation(self.found.place[x.index()], other);
                let either = parent != NONE && (outside || within);
                found = (found.0 || outside || either, found.1 || within || either);
            }
            found
        };
        let (x, y) = (meets(a, b), meets(b, a));
        let found = (x.0 || y.1, x.1 || y.0);
        self.joined
            .set(self.joined.get() || found != (false, false));
        found
    }

    /// Whether later code can reach a value through another one, and the
    /// values inside it that later code still has.
    fn conflicts(&self, v: Val) -> (bool, Vec<Val>) {
        let place = self.found.place[v.index()];
        let mut inside = vec![];
        let mut found = false;
        for i in self.live.values.iter() {
            let (outside, within) = self.relation(self.found.place[i], place);
            if outside {
                let hole = self.live.hole.is_some_and(|h| h.0.index() == i);
                found |= !(hole && self.replaced(v));
            }
            if within && i != v.index() {
                inside.push(Val::new(i));
            }
        }
        found |=
            (self.live.places.iter()).any(|i| self.relation(narrow(i), place) != (false, false));
        (found, inside)
    }

    /// Whether the function can give away a value without marking it. A
    /// parameter that would allow this should come from the caller for good.
    fn moves(&mut self, v: Val, found: bool, how: Use) -> bool {
        let Place { root, item, .. } = self.found.places[wide(self.found.place[v.index()])];
        if found || self.found.foreign.contains(root.index()) {
            return false;
        }
        let wanted = !item && (how == Use::Give || v == root);
        if root.index() >= self.ssa.arity() {
            let reads = self.found.readers.contains(root.index());
            if reads && wanted {
                self.found.readers.remove(root.index());
                self.settled &= !self.joined.get();
            } else if reads {
                self.joined.set(true);
            }
            return wanted || !reads;
        }
        if wanted {
            self.take(root);
        }
        self.takes(root.index())
    }

    /// Take a parameter from the caller for good.
    fn take(&mut self, param: Val) {
        if param.index() < 128 {
            self.mask |= 1 << param.index();
        }
    }

    const fn takes(&mut self, i: usize) -> bool {
        let taken = takes(self.mask, i);
        if !taken {
            self.kept |= 1 << i;
        }
        taken
    }

    /// Give a value to another owner.
    fn give(&mut self, at: usize, v: Val, how: Use) {
        if v == Val::NONE || self.found.place[v.index()] == NONE {
            return;
        }
        let (found, inside) = self.conflicts(v);
        if self.moves(v, found, how) {
            self.found.moved.insert(v.index());
        } else {
            self.share(at, v, Val::NONE);
        }
        for x in inside {
            self.share(at, x, Val::NONE);
        }
        self.live.values.insert(v.index());
    }

    /// Mark a value, or mark it if `parent` is marked.
    fn share(&mut self, at: usize, v: Val, parent: Val) {
        let kind = |v: Val| self.found.kinds.get(v.index()).copied().flatten();
        if let Some(own) = kind(v) {
            let inst = Inst::Share(v, parent, own, kind(parent).unwrap_or(own));
            self.found.edits.push((at, (Val::NONE, inst)));
        }
    }

    fn instruction(&mut self, j: usize) {
        let (v, inst) = self.ssa.code[j];
        if v != Val::NONE && self.tracked(v) {
            self.live.values.remove(v.index());
        }
        match inst {
            Inst::Field(base, _) | Inst::Read(base, _) => {
                if self.found.place[v.index()] != NONE {
                    self.read(j, v, base);
                }
                if matches!(inst, Inst::Read(..)) {
                    self.borrow(base);
                }
            }
            // A new item doesn't change the length.
            Inst::Length(list) if self.live.hole.is_some_and(|h| h.0 == list) => {}
            Inst::Store(to, _, x) => {
                self.borrow(to);
                self.give(j, x, Use::Give);
            }
            Inst::Record(args, _) => self.give_all(j, args, Use::Give),
            Inst::Call(f, args) => {
                let mask = if f.index() == self.id {
                    (0..args.len().min(128)).for_each(|i| _ = self.takes(i));
                    self.mask
                } else {
                    self.program.mask(f.index())
                };
                self.call(j, args, |i| takes(mask, i));
            }
            Inst::Host(op, args) => self.host(j, v, op, args),
            _ => {
                let mut inputs = [Val::NONE; 2];
                let mut n = 0;
                inst.inputs(&self.ssa.operands, |x| {
                    inputs[n] = x;
                    n += 1;
                });
                inputs[..n].iter().for_each(|&x| self.borrow(x));
            }
        }
    }

    fn read(&mut self, j: usize, v: Val, base: Val) {
        if self.found.base[v.index()] != Val::NONE {
            if self.found.moved.contains(v.index()) {
                self.found.moved.insert(base.index());
                self.share(j + 1, v, base);
            }
            self.live.places.insert(wide(self.found.place[v.index()]));
        }
    }

    fn call(&mut self, j: usize, args: Args, given: impl Fn(usize) -> bool) {
        for (i, at) in args.range().enumerate() {
            if !given(i) {
                self.borrow(self.ssa.operands[at]);
            }
        }
        for (i, at) in args.range().enumerate().rev() {
            if given(i) {
                self.give(j, self.ssa.operands[at], Use::Give);
            }
        }
    }

    fn host(&mut self, j: usize, v: Val, op: Host, args: Args) {
        let first = self.ssa.operands.get(args.range().start).copied();
        let list = first.unwrap_or(Val::NONE);
        match op {
            Host::CopyList => return self.copy(j, v, list),
            // The function changes a list that nothing else can have.
            Host::Append | Host::SetWord | Host::Swap | Host::Trim | Host::Extend
                if list.index() < self.ssa.arity() =>
            {
                self.take(list);
            }
            _ => {}
        }
        match op {
            Host::Sublist | Host::Flatten | Host::Sort | Host::SortNumbers => {
                self.share_items(j + 1, v);
            }
            Host::Cons | Host::Concat | Host::Extend | Host::Suffix => {
                let lists = match op {
                    Host::Suffix => 0..1,
                    Host::Concat => 0..2,
                    _ => 1..2,
                };
                for i in lists {
                    self.share_items(j, self.ssa.args(args)[i]);
                }
            }
            Host::RepeatWord => self.share(j, list, Val::NONE),
            _ => {}
        }
        let given = move |i| match op {
            Host::Append | Host::FromAscii => true,
            Host::SetWord => i != 1,
            Host::Swap | Host::Trim | Host::Extend | Host::Suffix | Host::Cons => i == 0,
            _ => false,
        };
        self.call(j, args, given);
        if op == Host::SetWord {
            self.live.hole = Some((list, self.ssa.args(args)[1]));
        }
    }

    /// Mark the items of a list that another list can have too.
    fn share_items(&mut self, at: usize, list: Val) {
        if let Some(own) = self.program.layouts.items(self.ssa, list) {
            let done = self.value();
            self.items(at, done, Host::ShareItems, list, Some(own));
        }
    }

    fn value(&mut self) -> Val {
        self.ssa.repr.push(Repr::WORD);
        Val::new(self.ssa.repr.len() - 1)
    }

    /// Call a routine with the distance to an item's bit, or 0 if the items
    /// have none.
    fn items(&mut self, at: usize, v: Val, op: Host, list: Val, own: Option<Owned>) {
        let offset = self.value();
        let args = self.ssa.arguments([list, offset]);
        let n = own.map_or(0, Owned::offset);
        // An edit goes before those already at its position.
        self.found.edits.push((at, (v, Inst::Host(op, args))));
        self.found.edits.push((at, (offset, Inst::Num(n.into()))));
    }

    /// Copy a list before an update, unless this is its only owner.
    fn copy(&mut self, j: usize, v: Val, list: Val) {
        if self.found.place[list.index()] == NONE {
            return;
        }
        let (found, inside) = self.conflicts(list);
        let moves = self.moves(list, found, Use::Give);
        let own = self.program.layouts.items(self.ssa, list);
        if moves {
            self.items(j, v, Host::OwnList, list, own);
        } else if own.is_some() {
            self.items(j, v, Host::CopyItems, list, own);
        }
        if moves {
            self.found.moved.insert(list.index());
            for x in inside {
                self.share(j, x, Val::NONE);
            }
        }
        self.borrow(list);
        if moves
            && let Some(&(_, Inst::Host(Host::SetWord, next))) = self.ssa.code.get(j + 1)
            && let [to, at, _] = *self.ssa.args(next)
            && to == v
        {
            self.live.hole = Some((list, at));
        }
    }
}

/// Write the blocks with edits after the others. The first has the last
/// edits.
fn rebuild(ssa: &mut Ssa, starts: &[usize], edits: &mut Vec<(usize, (Val, Inst))>) {
    for (i, &start) in starts.iter().enumerate() {
        if start == edits.len() {
            continue;
        }
        let range = ssa.blocks[i].range();
        let first = ssa.code.len();
        let mut from = range.start;
        for (at, code) in edits.drain(start..).rev() {
            ssa.code.extend_from_within(from..at);
            let replaces = code.0 != Val::NONE && ssa.code.get(at).is_some_and(|c| c.0 == code.0);
            ssa.code.push(code);
            from = at + usize::from(replaces);
        }
        ssa.code.extend_from_within(from..range.end);
        ssa.blocks[i].code = narrow(first)..narrow(ssa.code.len());
    }
}
