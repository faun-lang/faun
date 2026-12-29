//! Find which lists and data values can have several owners at run time.
//!
//! A list or a cell has a bit that says whether it's shared. A value starts
//! with one owner. This pass sets the bit where a program keeps a value that
//! it also gives away. An update can take the list if the bit is clear.
//! A field of a shared value becomes shared when it's read to be given away.

use crate::{
    Emitter,
    check::{EMPTY, END_RECORD, INTS, RECORD, ROWS, TEXT, TEXTS, Ty, payload},
    front::loops::item,
    ssa::{Args, End, FunId, Host, Inst, Repr, Ssa, Val, fits, narrow, wide},
};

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
    Waiting(usize),
    Open,
    /// A function that this one calls took every parameter to be given away.
    Assumed,
    Done(u128),
}

#[derive(Default)]
pub(crate) struct Program {
    layouts: Layouts,
    /// Only the bodies waiting for a callee, in compilation order.
    pending: Vec<(usize, Ssa)>,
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
        let waits = ssa.constant && self.waits;
        // Calls, updates, constructors and returns put their inputs in the
        // operand array. A list built and read locally can stay private.
        let tracked = |v: Val| self.layouts.of(ssa.repr[v.index()].ty()).is_some();
        if !waits
            && !ssa.blocks[0].params().any(tracked)
            && !ssa.operands.iter().copied().any(tracked)
        {
            return emitter.function(FunId::new(id), ssa);
        }
        if self.modes.len() <= id {
            self.modes.resize(id + 1, Mode::New);
        }
        let known = |(f, args): (FunId, Args)| {
            f.index() == id
                || matches!(self.modes.get(f.index()), Some(Mode::Done(_)))
                || !ssa.args(args).iter().copied().any(tracked)
        };
        if !waits && calls(ssa).all(known) {
            Scan::run(self, id, ssa);
        } else {
            self.modes[id] = Mode::Waiting(self.pending.len());
            self.waits |= ssa.constant;
            return self.pending.push((id, ssa.clone()));
        }
        emitter.function(FunId::new(id), ssa);
    }

    /// Mark the shared values of every function and emit it.
    pub(crate) fn emit(&mut self, emitter: &mut dyn Emitter) {
        let mut pending = std::mem::take(&mut self.pending);
        let mut stack = vec![];
        for i in 0..pending.len() {
            stack.push(i);
            while let Some(&slot) = stack.last() {
                let (id, ssa) = &mut pending[slot];
                if matches!(self.modes[*id], Mode::Waiting(_)) {
                    self.modes[*id] = Mode::Open;
                    for (f, _) in calls(ssa) {
                        if let Some(&Mode::Waiting(next)) = self.modes.get(f.index()) {
                            stack.push(next);
                        }
                    }
                    continue;
                }
                if !matches!(self.modes[*id], Mode::Done(_)) {
                    Scan::run(self, *id, ssa);
                }
                stack.pop();
            }
            let (id, ssa) = &pending[i];
            emitter.function(FunId::new(*id), ssa);
        }
    }

    /// What a function takes. One that isn't scanned yet has to take
    /// everything.
    fn mask(&mut self, id: usize) -> u128 {
        match self.modes.get_mut(id) {
            Some(Mode::Done(mask)) => *mask,
            Some(mode @ Mode::Open) => {
                *mode = Mode::Assumed;
                u128::MAX
            }
            _ => u128::MAX,
        }
    }
}

fn calls(ssa: &Ssa) -> impl Iterator<Item = (FunId, Args)> {
    ssa.sources
        .iter()
        .filter_map(|&at| match ssa.code[wide(at)].1 {
            Inst::Call(f, args) => Some((f, args)),
            _ => None,
        })
}

/// Only a few values are usually live, even in a large function.
#[derive(Default)]
struct Set(Vec<Val>);

impl Set {
    fn insert(&mut self, v: Val) {
        if let Err(at) = self.0.binary_search(&v) {
            self.0.insert(at, v);
        }
    }

    fn remove(&mut self, v: Val) {
        if let Ok(at) = self.0.binary_search(&v) {
            self.0.remove(at);
        }
    }

    fn extend(&mut self, other: &[Val]) {
        if self.0.is_empty() {
            return self.0.extend_from_slice(other);
        }
        for &v in other {
            self.insert(v);
        }
    }
}

/// What the code after a point still needs.
#[derive(Default)]
struct Live<T = Set> {
    values: T,
    /// The fields it reads. An item read borrows the whole list.
    places: T,
    /// A list and the position of an item that it replaces without reading it.
    hole: Option<(Val, Val)>,
}

impl Live {
    fn save(&self, buffer: &mut Vec<Val>) -> Live<Args> {
        let mut save = |s: &Set| {
            let at = buffer.len();
            buffer.extend_from_slice(&s.0);
            fits(buffer.len());
            Args::new(at..buffer.len())
        };
        Live {
            values: save(&self.values),
            places: save(&self.places),
            hole: self.hole,
        }
    }

    fn clear(&mut self) {
        self.values.0.clear();
        self.places.0.clear();
        self.hole = None;
    }

    fn merge(&mut self, saved: &Live<Args>, buffer: &[Val]) {
        let values = &buffer[saved.values.range()];
        let keep = |a: Option<(Val, Val)>, b, set: &[Val]| {
            a.filter(|(v, _)| a == b || set.binary_search(v).is_err())
        };
        self.hole = keep(self.hole, saved.hole, values)
            .or_else(|| keep(saved.hole, self.hole, &self.values.0));
        self.values.extend(values);
        self.places.extend(&buffer[saved.places.range()]);
    }
}

/// Four masks for 64 values. The builder already indexed the reads.
#[derive(Default)]
struct Group {
    literals: u64,
    reads: u64,
    /// The end of this group in the sparse list of reads.
    end: usize,
    foreign: u64,
    moved: u64,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Jump,
    Give,
    Return,
}

/// What a scan finds. The next one uses the same memory.
#[derive(Default)]
struct Found {
    groups: Vec<Group>,
    /// Live inputs and the first edit of each block.
    before: Vec<(Live<Args>, u32)>,
    saved: Vec<Val>,
    /// Instructions to add before a position, or to replace the one that
    /// defines the same value there.
    edits: Vec<(usize, (Val, Inst))>,
}

impl Found {
    fn literal(&self, v: Val) -> bool {
        self.groups[v.index() / 64].literals & v.bit() != 0
    }

    fn reset(&mut self, ssa: &mut Ssa, layouts: &Layouts) {
        self.groups.clear();
        self.groups
            .resize_with(ssa.repr.len().div_ceil(64), Group::default);
        let pointer = |v: Val| layouts.of(ssa.repr[v.index()].ty()).is_some();
        // Calls have served their purpose. Keep just the reads with a parent.
        ssa.sources.sort_unstable_by_key(|&at| ssa.code[wide(at)].0);
        let mut count = 0;
        ssa.sources.retain(|&at| {
            let (v, inst) = ssa.code[wide(at)];
            if !pointer(v) {
                return false;
            }
            let i = v.index() / 64;
            match inst {
                Inst::Field(x, _) | Inst::Read(x, _) if pointer(x) && !self.literal(x) => {
                    count += 1;
                    self.groups[i].end = count;
                    self.groups[i].reads |= v.bit();
                    return true;
                }
                Inst::Global(_) | Inst::Read(..) | Inst::Field(..) => {
                    self.groups[i].foreign |= v.bit();
                }
                Inst::Num(_) | Inst::Literal(..) => self.groups[i].literals |= v.bit(),
                _ => (),
            }
            false
        });
        if self.before.len() < ssa.blocks.len() {
            self.before.resize_with(ssa.blocks.len(), Default::default);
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
    /// A value changes hands somewhere other than a jump.
    consumed: bool,
}

impl<'p, 's> Scan<'p, 's> {
    /// Decide which parameters the function takes, and write the edits.
    fn run(program: &'p mut Program, id: usize, ssa: &'s mut Ssa) {
        let (mut found, live) = std::mem::take(&mut program.spare);
        found.reset(ssa, &program.layouts);
        let sizes = (ssa.repr.len(), ssa.operands.len());
        let mut scan = Scan {
            program,
            ssa,
            id,
            found,
            live,
            mask: 0,
            kept: 0,
            consumed: false,
        };
        loop {
            scan.function();
            if matches!(scan.program.modes[scan.id], Mode::Assumed) {
                scan.mask = u128::MAX;
            }
            if scan.consumed && scan.mask & scan.kept == 0 {
                rebuild(scan.ssa, &mut scan.found);
                break;
            }
            scan.ssa.repr.truncate(sizes.0);
            scan.ssa.operands.truncate(sizes.1);
            // If only jumps take values, all paths can borrow them.
            if !scan.consumed {
                scan.mask = 0;
                break;
            }
        }
        scan.program.spare = (scan.found, scan.live);
        scan.program.modes[id] = Mode::Done(scan.mask);
    }

    fn tracked(&self, v: Val) -> bool {
        self.program
            .layouts
            .of(self.ssa.repr[v.index()].ty())
            .is_some()
            && !self.found.literal(v)
    }

    fn parent(&self, v: Val) -> Option<(Val, Option<u32>, Val)> {
        let group = &self.found.groups[v.index() / 64];
        // Count this read and the ones after it in the group.
        let rest = group.reads >> (v.index() % 64);
        if rest & 1 == 0 {
            return None;
        }
        let i = group.end - wide(rest.count_ones());
        match self.ssa.code[wide(self.ssa.sources[i])].1 {
            Inst::Field(x, i) => Some((x, Some(i), Val::NONE)),
            Inst::Read(x, at) => Some((x, None, at)),
            _ => unreachable!(),
        }
    }

    fn path(&self, mut v: Val) -> (Val, usize, bool, Val) {
        let mut depth = 0;
        let mut item = false;
        let mut replaced = Val::NONE;
        while let Some((parent, key, i)) = self.parent(v) {
            if key.is_none() {
                item = true;
                if self.live.hole == Some((parent, i)) {
                    replaced = parent;
                }
            }
            v = parent;
            depth += 1;
        }
        (v, depth, item, replaced)
    }

    /// After aligning two paths from the same root, only different
    /// fields can rule out an alias. Two indices might be equal.
    fn overlaps(&self, mut a: Val, mut b: Val, left: usize, right: usize) -> bool {
        for _ in right..left {
            a = self.parent(a).unwrap().0;
        }
        for _ in left..right {
            b = self.parent(b).unwrap().0;
        }
        while a != b {
            let (first, i, _) = self.parent(a).unwrap();
            let (second, j, _) = self.parent(b).unwrap();
            if i != j {
                return false;
            }
            (a, b) = (first, second);
        }
        true
    }

    /// Find what to mark.
    fn function(&mut self) {
        self.kept = 0;
        self.found.edits.clear();
        self.found.saved.clear();
        for i in (0..self.ssa.blocks.len()).rev() {
            fits(self.found.edits.len());
            self.found.before[i].1 = narrow(self.found.edits.len());
            let block = self.ssa.blocks[i].clone();
            let end = wide(block.code.end);
            self.after(i, block.end, end);
            let start = block.range().start;
            for j in (start..end).rev() {
                // Read the old length before the update so the list can move.
                if let (_, Inst::Length(v)) = self.ssa.code[j]
                    && let [
                        ..,
                        (_, Inst::Host(Host::Append | Host::SetWord | Host::Swap, a)),
                    ] = self.ssa.code[start..j]
                    && self.ssa.args(a)[0] == v
                {
                    self.ssa.code.swap(j - 1, j);
                }
                self.instruction(j);
            }
            for p in block.params() {
                self.live.values.remove(p);
            }
            if i != 0 {
                // A jump gives the whole argument. Its fields
                // only need separate entries on this side of the jump.
                if !block.params.is_empty() && !self.live.places.0.is_empty() {
                    let mut places = std::mem::take(&mut self.live.places);
                    places
                        .0
                        .retain(|&v| !block.params.contains(&narrow(self.path(v).0.index())));
                    self.live.places = places;
                }
                // The yes arm has only one predecessor, the branch just before it.
                if !matches!(self.ssa.blocks[i - 1].end, End::Branch(..)) {
                    self.found.before[i].0 = self.live.save(&mut self.found.saved);
                }
            }
        }
    }

    fn after(&mut self, i: usize, end: End, at: usize) {
        // The next block is the yes arm, the loop exit, or a common
        // destination of several jumps. Its live inputs are already here.
        match end {
            End::Return(args) => {
                self.live.clear();
                self.give_all(at, args, Use::Return);
            }
            End::Branch(_, yes, no) => {
                debug_assert_eq!(yes.index(), i + 1);
                self.live
                    .merge(&self.found.before[no.index()].0, &self.found.saved);
            }
            End::Jump(to, args) => {
                if to.index() <= i {
                    let mut live = std::mem::take(&mut self.live);
                    self.repeated(&mut live, to.index(), i);
                    self.live = live;
                } else if to.index() != i + 1 {
                    self.live.clear();
                    self.live
                        .merge(&self.found.before[to.index()].0, &self.found.saved);
                }
                self.give_all(at, args, Use::Jump);
            }
        }
    }

    /// What the next iteration of a loop needs from outside it, and what the
    /// code after the loop needs.
    fn repeated(&self, live: &mut Live, header: usize, last: usize) {
        live.hole = None;
        // Every iteration defines the values of the loop again.
        let first = wide(self.ssa.blocks[header].params.start);
        let outside = |x: Val| x.index() < first;
        live.values.0.retain(|&v| outside(v));
        for i in header..=last {
            for &(v, inst) in &self.ssa.code[self.ssa.blocks[i].range()] {
                if let Inst::Field(..) = inst
                    && v != Val::NONE
                    && self.tracked(v)
                {
                    live.places.insert(v);
                    continue;
                }
                inst.inputs(&self.ssa.operands, |x| {
                    if self.tracked(x) && outside(x) {
                        live.values.insert(x);
                    }
                });
            }
            if let End::Jump(_, args) = self.ssa.blocks[i].end {
                for &x in self.ssa.args(args) {
                    if self.tracked(x) && outside(x) {
                        live.values.insert(x);
                    }
                }
            }
        }
        live.places.0.retain(|&p| outside(self.path(p).0));
    }

    fn borrow(&mut self, v: Val) {
        if self.tracked(v) {
            self.live.values.insert(v);
            if self.live.hole.is_some_and(|h| h.0 == v) {
                self.live.hole = None;
            }
        }
    }

    fn give_all(&mut self, at: usize, args: Args, how: Use) {
        for i in args.range().rev() {
            self.give(at, self.ssa.operands[i], how);
        }
    }

    /// Give the caller's last use to the new owner. If the program
    /// keeps a field of that value, the field itself becomes shared.
    fn consume(&mut self, v: Val, how: Use) -> (bool, usize) {
        self.consumed |= how != Use::Jump;
        let (root, depth, item, replaced) = self.path(v);
        let inside = self.found.saved.len();
        let mut shared = self.live.places.0.iter().any(|&x| {
            let (other, level, ..) = self.path(x);
            root == other && self.overlaps(v, x, depth, level)
        });
        for &x in &self.live.values.0 {
            let (other, level, ..) = self.path(x);
            if root == other && x != replaced && self.overlaps(v, x, depth, level) {
                shared |= depth >= level;
                if depth <= level && v != x {
                    self.found.saved.push(x);
                }
            }
        }
        if shared || self.found.groups[root.index() / 64].foreign & root.bit() != 0 {
            return (false, inside);
        }
        if root.index() >= self.ssa.arity() {
            return (true, inside);
        }
        if !item && (how != Use::Return || v == root) && root.index() < 128 {
            self.mask |= 1 << root.index();
        }
        (self.takes(root.index()), inside)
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
        if v == Val::NONE || !self.tracked(v) {
            return;
        }
        let (moves, inside) = self.consume(v, how);
        if moves {
            self.moved(v);
        } else {
            self.share(at, v, Val::NONE);
        }
        self.share_inside(at, inside);
        self.live.values.insert(v);
    }

    fn share_inside(&mut self, at: usize, start: usize) {
        for i in start..self.found.saved.len() {
            self.share(at, self.found.saved[i], Val::NONE);
        }
        self.found.saved.truncate(start);
    }

    /// Mark a value, or mark it if `parent` is marked.
    fn share(&mut self, at: usize, v: Val, parent: Val) {
        let kind = |v: Val| self.program.layouts.of(self.ssa.repr.get(v.index())?.ty());
        if let Some(own) = kind(v) {
            let inst = Inst::Share(v, parent, own, kind(parent).unwrap_or(own));
            self.found.edits.push((at, (Val::NONE, inst)));
        }
    }

    fn instruction(&mut self, j: usize) {
        let (v, inst) = self.ssa.code[j];
        self.live.values.remove(v);
        match inst {
            Inst::Field(base, _) | Inst::Read(base, _) => {
                let g = &mut self.found.groups[v.index() / 64];
                let read = g.reads & v.bit() != 0;
                if g.moved & v.bit() != 0 {
                    g.moved &= !v.bit();
                    self.moved(base);
                    self.share(j + 1, v, base);
                }
                if matches!(inst, Inst::Read(..)) {
                    self.borrow(base);
                } else if read {
                    self.live.places.insert(v);
                }
            }
            // A new item doesn't change the length.
            Inst::Length(list) if self.live.hole.is_none_or(|h| h.0 != list) => self.borrow(list),
            Inst::Binary(_, x, y) => {
                self.borrow(x);
                self.borrow(y);
            }
            Inst::Store(to, _, x) => {
                self.borrow(to);
                self.give(j, x, Use::Give);
            }
            Inst::Record(args, _) => self.give_all(j, args, Use::Give),
            Inst::Call(f, args) if self.ssa.args(args).iter().any(|&x| self.tracked(x)) => {
                let mask = if f.index() == self.id {
                    (0..args.len().min(128)).for_each(|i| _ = self.takes(i));
                    self.mask
                } else {
                    self.program.mask(f.index())
                };
                self.call(j, args, |i| takes(mask, i));
            }
            Inst::Host(op, args) => self.host(j, v, op, args),
            _ => {}
        }
    }

    fn moved(&mut self, v: Val) {
        let g = &mut self.found.groups[v.index() / 64];
        g.moved |= g.reads & v.bit();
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
        let list = self.ssa.args(args).first().copied().unwrap_or(Val::NONE);
        match op {
            Host::Append | Host::SetWord | Host::Swap => return self.write(j, op, args),
            Host::Concat | Host::Sublist
                if self.program.layouts.items(self.ssa, list).is_none() =>
            {
                let op = if op == Host::Concat {
                    self.borrow(self.ssa.args(args)[1]);
                    Host::Extend
                } else {
                    Host::Trim
                };
                if self.update(j, list) {
                    self.found.edits.push((j, (v, Inst::Host(op, args))));
                }
                return;
            }
            Host::Sublist | Host::Flatten | Host::Sort | Host::SortNumbers => {
                self.share_items(j + 1, v, Host::ShareItems);
            }
            // A list without other owners keeps the rest of its items.
            Host::Suffix => self.share_items(j, list, Host::ShareCopied),
            Host::Cons | Host::Concat => {
                for i in usize::from(op == Host::Cons)..2 {
                    self.share_items(j, self.ssa.args(args)[i], Host::ShareItems);
                }
            }
            Host::RepeatWord => self.share(j, list, Val::NONE),
            _ => {}
        }
        let given = move |i| match op {
            Host::FromAscii => true,
            Host::Suffix | Host::Cons => i == 0,
            _ => false,
        };
        self.call(j, args, given);
    }

    /// Mark the items of a list that another list can have too.
    fn share_items(&mut self, at: usize, list: Val, op: Host) {
        if let Some(own) = self.program.layouts.items(self.ssa, list) {
            let v = Val::new(self.ssa.repr.len());
            self.ssa.repr.extend([Repr::WORD; 2]);
            let offset = v + 1;
            let args = self.ssa.arguments([list, offset]);
            let n = own.offset();
            // An edit goes before those already at its position.
            self.found.edits.push((at, (v, Inst::Host(op, args))));
            self.found.edits.push((at, (offset, Inst::Num(n.into()))));
        }
    }

    fn write(&mut self, j: usize, op: Host, args: Args) {
        let a = self.ssa.args(args);
        let list = a[0];
        let flag = a[a.len() - 1];
        if op != Host::Swap {
            self.give(j, a[a.len() - 2], Use::Give);
        }
        let moves = self.update(j, list);
        if moves && op == Host::SetWord {
            self.live.hole = Some((list, self.ssa.args(args)[1]));
        }
        // The low bit forces a copy. The other bits locate each item's sharing bit.
        let items = self.program.layouts.items(self.ssa, list);
        let mode = i64::from(items.map_or(0, Owned::offset)) | i64::from(!moves);
        // Walking a tail by index can insert a suffix after the mode.
        let code = &mut self.ssa.code[..j];
        let flag = code.iter_mut().rev().find(|c| c.0 == flag).unwrap();
        debug_assert!(matches!(flag.1, Inst::Num(_)));
        flag.1 = Inst::Num(mode);
    }

    fn update(&mut self, j: usize, list: Val) -> bool {
        if !self.tracked(list) {
            return false;
        }
        let (moves, inside) = self.consume(list, Use::Give);
        if moves {
            self.moved(list);
            self.share_inside(j, inside);
        } else {
            self.found.saved.truncate(inside);
        }
        self.borrow(list);
        moves
    }
}

/// Write the blocks with edits after the others. The first has the last
/// edits.
fn rebuild(ssa: &mut Ssa, found: &mut Found) {
    let edits = &mut found.edits;
    for (block, &(_, start)) in ssa.blocks.iter_mut().zip(&found.before) {
        let start = wide(start);
        if start == edits.len() {
            continue;
        }
        let range = block.range();
        let first = ssa.code.len();
        let mut from = range.start;
        for (at, code) in edits.drain(start..).rev() {
            ssa.code.extend_from_within(from..at);
            let replaces = code.0 != Val::NONE && ssa.code.get(at).is_some_and(|c| c.0 == code.0);
            ssa.code.push(code);
            from = at + usize::from(replaces);
        }
        ssa.code.extend_from_within(from..range.end);
        block.code = narrow(first)..narrow(ssa.code.len());
    }
}
