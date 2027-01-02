//! Place reference counts on physical records and buffers. A consuming use
//! takes the last reference. A read keeps its owner through the instruction.

use crate::{
    Emitter,
    check::item,
    check::{BYTES, EMPTY, END_PACKED, INT, NAT, RECORD, TEXT, TRY, Ty, payload},
    loans::{Candidates, Loans, Owner, takes},
    overwrite::Overwrites,
    range::{Range, Results, bound},
    ssa::{Args, Bin, End, FunId, Host, Inst, Repr, Ssa, Val, fits, narrow, wide},
};

pub(crate) const fn managed(t: Ty) -> bool {
    // A packed list always has the bit of a result, and nothing lies between the two.
    const END: Ty = END_PACKED - TRY;
    matches!(t & !TRY, EMPTY | TEXT | RECORD..=END)
}

pub(crate) fn counts(ssa: &Ssa, v: Val) -> bool {
    v != Val::NONE && ssa.repr[v.index()].counted()
}

/// Whether a value is a list or a record with its own reference.
pub(crate) fn owns(ssa: &Ssa, v: Val) -> bool {
    counts(ssa, v) && ssa.repr[v.index()].pointer()
}

impl Repr {
    /// Whether this value owns a reference that needs a release.
    #[must_use]
    pub fn counted(self) -> bool {
        !self.is_borrowed() && (self.pointer() || self.number())
    }

    /// Whether this is a list or a record.
    #[must_use]
    pub fn pointer(self) -> bool {
        managed(self.ty())
    }

    /// Whether the items of this list are records.
    #[must_use]
    pub fn has_records(self) -> bool {
        let t = self.ty();
        item(payload(t).unwrap_or(t)).is_some_and(|t| Self::of(t).is_record())
    }
}

// A string and its bytes share storage. Tag collisions only inhibit a borrow.
pub(crate) fn family(repr: Repr) -> u64 {
    let t = repr.ty();
    let t = payload(t).unwrap_or(t);
    1u64.wrapping_shl(if t == TEXT { BYTES } else { t })
}

pub(crate) fn pointers(ssa: &Ssa, v: Val) -> bool {
    let t = ssa.repr[v.index()].ty();
    ssa.repr[v.index()].pointers() != 0 || item(payload(t).unwrap_or(t)).is_some_and(managed)
}

/// What a routine has to count when it adds items to a list: nothing, pointers
/// or numbers of any size.
pub(crate) fn mode(ssa: &Ssa, v: Val) -> u16 {
    let t = ssa.repr[v.index()].ty();
    match item(payload(t).unwrap_or(t)) {
        Some(t) if managed(t) => 1,
        Some(INT | NAT) => 2,
        _ => 0,
    }
}

/// Whether a conversion gives the same number as another type.
fn same_number(ssa: &Ssa, v: Val, from: Val) -> bool {
    v != Val::NONE && [v, from].iter().all(|x| ssa.repr[x.index()].number())
}

/// Make the result of a constant live until exit, so that nothing has to count
/// references to it.
fn pin(ssa: &mut Ssa) {
    let block = ssa.blocks.last_mut().unwrap();
    let End::Return(args) = block.end else {
        return;
    };
    debug_assert_eq!(wide(block.code.end), ssa.code.len());
    for i in args.range() {
        let v = ssa.operands[i];
        if ssa.repr[v.index()].counted() {
            ssa.code.push((Val::NONE, Inst::Effect(Host::Pin, v)));
        }
    }
    block.code.end = narrow(ssa.code.len());
}

/// How many words an item of a list has.
fn words(ssa: &Ssa, list: Val) -> i64 {
    let repr = ssa.repr[list.index()];
    if repr.packed() {
        i64::from(repr.stride() / repr.unit())
    } else {
        1
    }
}

/// What identifies an index: a value, or a constant. An item with several words
/// starts at its own index times their number, which each block can compute anew.
fn index(ssa: &Ssa, list: Val, at: Val) -> (Val, i64) {
    let words = words(ssa, list);
    match ssa.earlier(at) {
        Some(Inst::Num(n)) => (Val::NONE, n),
        Some(Inst::Binary(Bin::Mul, x, n))
            if words != 1 && matches!(ssa.earlier(n), Some(Inst::Num(n)) if n == words) =>
        {
            (x, 0)
        }
        _ => (at, 0),
    }
}

/// Whether the code at `j` writes back a word of an item that the function read from
/// there, as in `tasks.update(i, |task| {runs: task.runs + 1, *task})`.
fn unchanged(ssa: &Ssa, j: usize, place: (Val, Val, u8), x: Val) -> bool {
    let (to, at, field) = place;
    let Some(Inst::Read(list, from, old)) = ssa.earlier(x) else {
        return false;
    };
    let Ok(made) = ssa.code.binary_search_by_key(&to, |c| c.0) else {
        return false;
    };
    let Inst::Host(Host::Private, args) = ssa.code[made].1 else {
        return false;
    };
    let place = index(ssa, to, at);
    // Until then, the update may only write other words of the same item.
    let other = |&(_, inst): &(Val, Inst)| match inst {
        Inst::Store(y, other, _, k) | Inst::Replace(y, other, _, k) => {
            y != to || k != field && index(ssa, to, other) == place
        }
        Inst::Read(..) | Inst::Field(..) | Inst::Num(_) | Inst::Binary(..) => true,
        _ => false,
    };
    (ssa.args(args)[0], index(ssa, list, from), old) == (list, place, field)
        && ssa.code[made + 1..j].iter().all(other)
}

/// Whether an instruction counts a number that can't be large in this block.
fn idle(ssa: &Ssa, block: usize, inst: Inst) -> bool {
    matches!(inst, Inst::Effect(Host::Hold | Host::Drop, v) if ssa.small_in(block, v))
}

/// An item that a list update will replace, and the words of it that nothing
/// reads before that. The last read of one can move it out of the list.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Slot {
    list: Val,
    index: (Val, i64),
    words: u8,
}

impl Slot {
    const fn new(list: Val, index: (Val, i64), words: u8) -> Self {
        Self { list, index, words }
    }
}

/// Each live reference needs either the whole value (all bits set) or
/// specific fields. A list update also names the slot it will replace.
#[derive(Default)]
struct Live {
    values: Vec<(Val, u64)>,
    slot: Option<Slot>,
}

impl Live {
    fn insert(&mut self, v: Val, fields: u64) -> u64 {
        match self.values.binary_search_by_key(&v, |x| x.0) {
            Ok(i) => {
                let old = self.values[i].1;
                self.values[i].1 |= fields;
                old
            }
            Err(i) => {
                self.values.insert(i, (v, fields));
                0
            }
        }
    }

    fn has(&self, v: Val) -> bool {
        self.values.binary_search_by_key(&v, |x| x.0).is_ok()
    }

    fn remove(&mut self, v: Val) -> bool {
        if let Ok(i) = self.values.binary_search_by_key(&v, |x| x.0) {
            self.values.remove(i);
            return true;
        }
        false
    }
}

#[derive(Default)]
struct Plan {
    start: usize,
    live: Args,
    slot: Option<Slot>,
    /// What to do first, from `Program::sunk`.
    sunk: Args,
    dead: Args,
    unused: Args,
    /// Whether a jump back repeats this block.
    header: bool,
}

/// Where a value comes from, and what happens to it.
#[derive(Clone, Copy)]
struct Origin {
    /// The record that it's a field of, and the bit of that field.
    parent: Val,
    bit: u16,
    /// Whether a list starts fresh, and whether anything can share it.
    fresh: bool,
    shared: bool,
    /// The first instruction that reads a counted field from it.
    opened: u32,
    /// The first instruction that can take the value away.
    taken: u32,
    /// The same for the values of its fields.
    field_taken: u32,
}

impl Origin {
    const UNKNOWN: Self = Self {
        parent: Val::NONE,
        bit: 0,
        fresh: false,
        shared: false,
        opened: u32::MAX,
        taken: u32::MAX,
        field_taken: u32::MAX,
    };

    const fn private(self) -> bool {
        self.fresh && !self.shared
    }
}

impl Inst {
    /// Each of these returns a list with one owner.
    const fn fresh_list(self) -> bool {
        use Host::{Append, Array, Cons, CopyPart, Flatten, RepeatWord, RoomyArray, Sublist};
        matches!(
            self,
            Self::Host(
                Array | RoomyArray | Append | RepeatWord | Flatten | Cons | Sublist | CopyPart,
                _
            )
        )
    }
}

/// Scratch storage for one function. The two arms of a branch each have
/// exactly one predecessor, so a release on an edge goes at the arm's start.
#[derive(Default)]
pub(crate) struct Program {
    /// A bound shared by every list of naturals in this program.
    pub(crate) contents: crate::range::Contents,
    /// The bytes per field in each pointer-free list, by the kind of its records.
    pub(crate) widths: Vec<u8>,
    borrowed: Vec<Option<u64>>,
    /// The bounds of what each function returns.
    results: Vec<Results>,
    constants: Vec<Range>,
    live: Live,
    saved: Vec<(Val, u64)>,
    edits: Vec<(usize, Inst)>,
    plan: Vec<Plan>,
    barrier: usize,
    origins: Vec<Origin>,
    moves: Vec<(Val, Val)>,
    updates: Vec<usize>,
    loans: Loans,
    /// What each arm of the current branch does first.
    first: [Vec<Inst>; 2],
    /// For `bound`.
    tests: crate::range::Tests,
    /// The same for all arms, for `Plan::sunk`.
    sunk: Vec<Inst>,
    renewal: crate::renew::Renewal,
    overwrites: Overwrites,
    /// The functions whose callers put an item in front of the result.
    pub(crate) prepended: Vec<FunId>,
}

/// A split used at fixed positions needs only those offsets in the current frame.
/// Keep counting later separators because the program can still ask for the length.
fn local_places(f: &Ssa, list: Val, args: Args) -> bool {
    let separator = f.args(args)[3];
    if f.framed || !matches!(f.earlier(separator), Some(Inst::Literal(a, b)) if b == a + 1) {
        return false;
    }
    for &(_, inst) in &f.code {
        match inst {
            Inst::Length(_) => (),
            Inst::Read(x, at, 0) if x == list => {
                if !matches!(f.earlier(at), Some(Inst::Num(0..=7))) {
                    return false;
                }
            }
            _ => {
                let mut used = false;
                inst.inputs(&f.operands, |x| used |= x == list);
                if used {
                    return false;
                }
            }
        }
    }
    f.blocks.iter().all(|block| match block.end {
        End::Jump(_, a) | End::Return(a) => !f.args(a).contains(&list),
        End::Branch(x, ..) => x != list,
    })
}

/// Leave room before `list` if it's new, or before the new lists that a call fills.
/// A list of bytes is usually short enough to move in a few steps, and then it can
/// still grow in place.
fn room_before(ssa: &mut Ssa, list: Val) {
    let array = |ssa: &Ssa, v: Val| {
        let at = ssa.code.binary_search_by_key(&v, |c| c.0).ok()?;
        let Inst::Host(Host::Array | Host::ArrayOver, args) = ssa.code[at].1 else {
            return None;
        };
        Some((at, ssa.args(args)[0]))
    };
    let lists = match ssa.earlier(list) {
        Some(Inst::Call(_, args)) => ssa.args(args).to_vec(),
        _ => vec![list],
    };
    for v in lists {
        if ssa.repr[v.index()].stride() > 1
            && let Some((at, n)) = array(ssa, v)
        {
            ssa.code[at].1 = Inst::Host(Host::RoomyArray, ssa.arguments([n]));
        }
    }
}

impl Program {
    pub(crate) fn add(
        &mut self,
        id: usize,
        ssa: &mut Ssa,
        storage: bool,
        emitter: &mut dyn Emitter,
    ) {
        if ssa.constant {
            pin(ssa);
        }
        self.bound(id, ssa);
        let counted = ssa.repr.iter().copied().any(Repr::counted);
        if counted {
            self.borrow_parameters(id, ssa);
            self.overwrites.check(ssa, &self.loans);
        }
        let owned = counted && (self.loans.given || ssa.repr.iter().copied().any(Repr::counted));
        if owned {
            self.plan.clear();
            self.plan.resize_with(ssa.blocks.len(), Plan::default);
            self.saved.clear();
            self.sunk.clear();
            self.origins(ssa);
            for i in (0..ssa.blocks.len()).rev() {
                self.block(ssa, i);
            }
            self.reuse(ssa);
            self.rebuild(ssa);
            self.renewal.run(ssa);
        }
        self.renewal.destinations(ssa);
        if owned {
            if storage {
                self.renewal.offer(id, ssa);
            }
            self.renewal.early(ssa);
        }
        emitter.function(FunId::new(id), ssa);
    }

    /// A number that can't be large needs no count.
    fn bound(&mut self, id: usize, ssa: &mut Ssa) {
        if self.results.len() <= id {
            self.results
                .resize(id + 1, [Range::ANY; crate::ssa::RESULTS]);
        }
        self.results[id] = bound(
            ssa,
            id,
            &self.results,
            &mut self.constants,
            &self.contents,
            &mut self.moves,
            &mut self.tests,
        );
        // The recursive call has the bounds of the base cases. A count
        // after the call would prevent a tail jump.
        for (p, v) in self.moves.drain(..) {
            ssa.ranges[v.index()] = ssa.ranges[p.index()];
        }
        for (repr, range) in ssa.repr.iter_mut().zip(&ssa.ranges) {
            if let Some(&bytes) = repr.kind().and_then(|kind| self.widths.get(kind)) {
                repr.compact(bytes);
            }
            if range.small() && repr.number() {
                *repr = repr.borrowed();
            }
        }
    }

    fn mask(&mut self, id: usize) -> &mut Option<u64> {
        if self.borrowed.len() <= id {
            self.borrowed.resize(id + 1, None);
        }
        &mut self.borrowed[id]
    }

    /// Choose storage for new lists and note what this function might borrow.
    fn storage(&mut self, id: usize, ssa: &mut Ssa) -> Candidates {
        let result = self.prepended.contains(&FunId::new(id));
        let mut loans = Candidates::default();
        for b in 0..ssa.blocks.len() {
            for at in ssa.blocks[b].range() {
                match ssa.code[at] {
                    (v, Inst::Read(..) | Inst::Field(..)) => loans.projects |= counts(ssa, v),
                    (v, Inst::Record(_)) => loans.made |= family(ssa.repr[v.index()]),
                    (_, Inst::Call(f, args)) if f.index() == id => loans.recur(ssa, ssa.args(args)),
                    (v, Inst::Host(Host::Array, args)) => {
                        self.overwrites.offer(ssa, (b, at), v, args);
                    }
                    (_, Inst::Host(Host::Cons, args)) => room_before(ssa, ssa.args(args)[0]),
                    (v, Inst::Host(Host::SplitPlaces, args)) if local_places(ssa, v, args) => {
                        ssa.code[at].1 = Inst::Host(Host::SplitPrefix, args);
                        ssa.repr[v.index()] = ssa.repr[v.index()].borrowed();
                    }
                    _ => (),
                }
            }
            if let End::Return(args) = ssa.blocks[b].end
                && let (true, &[list]) = (result, ssa.args(args))
            {
                room_before(ssa, list);
            }
        }
        loans
    }

    /// Choose the parameters that this function borrows, unless a caller has
    /// already transferred its arguments.
    fn borrow_parameters(&mut self, id: usize, ssa: &mut Ssa) {
        let candidates = self.storage(id, ssa);
        let (reader, mut mask) = self.loans.find(id, ssa, &self.borrowed, &candidates);
        if self.mask(id).is_some() || ssa.arity() > 64 {
            return;
        }
        let params = ssa.blocks[0].params();
        if reader {
            // It borrows every list and record, and only counts numbers.
            self.loans.clear();
            for repr in ssa.repr.iter_mut().filter(|r| r.pointer()) {
                *repr = repr.borrowed();
            }
        }
        // In grow(a, a), a read of the first list can finish before the
        // second grows. Borrowing the first would force a copy each time.
        let mut owned = 0;
        for p in params.clone() {
            if mask & p.bit() == 0 && owns(ssa, p) {
                owned |= family(ssa.repr[p.index()]);
            }
        }
        for p in params {
            let slot = &mut ssa.repr[p.index()];
            if !slot.counted() {
                mask |= p.bit();
            } else if slot.pointer() && owned & family(*slot) != 0 {
                mask &= !p.bit();
            } else if mask & p.bit() != 0 {
                *slot = slot.borrowed();
            }
        }
        self.borrowed[id] = Some(mask);
    }

    /// Find where the values of a function come from. A number in a record or a
    /// list that something else keeps alive needs no count of its own.
    fn origins(&mut self, ssa: &mut Ssa) {
        self.origins.clear();
        self.origins.resize(ssa.repr.len(), Origin::UNKNOWN);
        for (at, &(v, inst)) in ssa.code.iter().enumerate() {
            if let Inst::Field(from, _) | Inst::Read(from, ..) | Inst::Binary(Bin::To, from, _) =
                inst
                && ssa.repr[v.index()].number()
                && (ssa.repr[from.index()].pointer() || ssa.repr[from.index()].number())
                && !ssa.repr[from.index()].counted()
                && self.loans.owner(from).is_none()
            {
                ssa.repr[v.index()] = ssa.repr[v.index()].borrowed();
            }
            match inst {
                Inst::Field(parent, i) if i < 16 && counts(ssa, v) => {
                    let origin = &mut self.origins[v.index()];
                    (origin.parent, origin.bit) = (parent, 1 << i);
                    let opened = &mut self.origins[parent.index()].opened;
                    *opened = narrow(at).min(*opened);
                }
                Inst::Host(Host::Private, args) => {
                    self.origins[v.index()].fresh = true;
                    self.updates.push(at);
                    self.take(narrow(at), ssa.args(args)[0]);
                }
                // Nothing uses the new list until the old one is gone.
                Inst::Host(Host::ArrayOver, _) => self.origins[v.index()].fresh = true,
                Inst::Record(args) | Inst::Call(_, args) | Inst::Host(_, args) => {
                    if inst.fresh_list() {
                        self.origins[v.index()].fresh = true;
                    }
                    for &x in ssa.args(args) {
                        // A call, even one borrowing x, can return an alias.
                        self.origins[x.index()].shared = true;
                        self.take(narrow(at), x);
                    }
                }
                Inst::Store(_, _, x, _) | Inst::Replace(_, _, x, _) => self.take(narrow(at), x),
                _ => {}
            }
        }
    }

    /// Every path to a private parameter must transfer a fresh list.
    /// A shared input rules it out, including one from a later iteration.
    fn reuse(&mut self, ssa: &mut Ssa) {
        if self.updates.is_empty() {
            return;
        }
        loop {
            let mut changed = false;
            for &(x, p) in self.moves.iter().rev() {
                if !self.origins[x.index()].private() {
                    let target = &mut self.origins[p.index()];
                    changed |= target.fresh;
                    target.fresh = false;
                }
            }
            if !changed {
                break;
            }
        }
        self.moves.clear();
        for at in self.updates.drain(..) {
            let Inst::Host(_, args) = ssa.code[at].1 else {
                unreachable!()
            };
            let x = ssa.args(args)[0];
            if self.origins[x.index()].private() {
                ssa.code[at].1 = Inst::Move(x);
            }
        }
    }

    /// The instruction at `at` can take `v` away.
    fn take(&mut self, at: u32, v: Val) {
        let origin = &mut self.origins[v.index()];
        origin.taken = at.min(origin.taken);
        if origin.parent != Val::NONE {
            let parent = origin.parent.index();
            let taken = &mut self.origins[parent].field_taken;
            *taken = at.min(*taken);
        }
    }

    /// Hold the fields that only one arm of a branch needs at the start of that
    /// arm. Until then their record keeps them.
    fn sink(&mut self, ssa: &Ssa, arms: [usize; 2], at: usize) {
        for (a, b) in [(0, 1), (1, 0)] {
            // What only arm `a` needs dies at the start of the other.
            for k in self.plan[arms[b]].dead.range() {
                let v = self.saved[k].0;
                if self.sink_field(ssa, arms, a, v, at) {
                    self.saved[k].0 = Val::NONE;
                    self.live.remove(v);
                }
            }
        }
        for (list, arm) in self.first.iter_mut().zip(arms) {
            let start = self.sunk.len();
            self.sunk.append(list);
            self.plan[arm].sunk = Args::new(start..self.sunk.len());
        }
    }

    /// Hold `v` at the start of arm `a`, if it's a field whose record can keep it
    /// until the branch at `at`.
    fn sink_field(&mut self, ssa: &Ssa, arms: [usize; 2], a: usize, v: Val, at: usize) -> bool {
        let Some(&origin) = self.origins.get(v.index()) else {
            return false;
        };
        let (parent, bit) = (origin.parent, origin.bit);
        if parent == Val::NONE || wide(origin.opened) < at {
            return false;
        }
        if let Some(owner) = self.loans.owner(parent) {
            return self.sink_loan(arms[a], a, v, at, owner);
        }
        let Origin {
            taken, field_taken, ..
        } = self.origins[parent.index()];
        if wide(taken) < at {
            return false;
        }
        if !counts(ssa, parent) {
            self.first[a].push(Inst::Effect(Host::Hold, v));
            return true;
        }
        let live = &self.saved[self.plan[arms[a]].live.range()];
        match live.binary_search_by_key(&parent, |x| x.0) {
            Ok(i) if live[i].1 & u64::from(bit) == 0 => return false,
            Ok(_) => self.first[a].push(Inst::Effect(Host::Hold, v)),
            // Taking all fields out at once costs less than keeping the record
            // for this one.
            Err(_) if wide(field_taken) < at || self.needs_sibling(arms[1 - a], parent) => {
                return false;
            }
            Err(_) => {
                let number = if ssa.repr[v.index()].number() { bit } else { 0 };
                self.release(arms, a, parent, [bit, number]);
            }
        }
        self.live.insert(parent, bit.into());
        true
    }

    /// The same for a field of a record that borrows from `owner`, which has to
    /// stay alive in the arm, too.
    fn sink_loan(&mut self, arm: usize, a: usize, v: Val, at: usize, owner: Owner) -> bool {
        let Owner { value, fields } = owner;
        let live = &self.saved[self.plan[arm].live.range()];
        let keeps = live.binary_search_by_key(&value, |x| x.0).is_ok()
            && wide(self.origins[value.index()].taken) >= at;
        if keeps {
            self.first[a].push(Inst::Effect(Host::Hold, v));
            self.live.insert(value, fields);
        }
        keeps
    }

    /// Whether a block needs a field of a record, but not the record.
    fn needs_sibling(&self, block: usize, parent: Val) -> bool {
        let mut live = self.saved[self.plan[block].live.range()].iter();
        live.clone().all(|x| x.0 != parent)
            && live.any(|x| self.origins[x.0.index()].parent == parent)
    }

    /// Release a record at the start of both arms. Arm `a` takes over the field
    /// with this bit, which the second mask repeats if it's a number.
    fn release(&mut self, arms: [usize; 2], a: usize, x: Val, [bit, number]: [u16; 2]) {
        for inst in &mut self.first[a] {
            match inst {
                Inst::ReleaseRest(y, bits, numbers) if *y == x => {
                    *bits |= bit;
                    *numbers |= number;
                    return;
                }
                Inst::Effect(Host::Drop, y) if *y == x => {
                    *inst = Inst::ReleaseRest(x, bit, number);
                    return;
                }
                _ => {}
            }
        }
        self.first[a].push(Inst::ReleaseRest(x, bit, number));
        for k in self.plan[arms[a]].dead.range() {
            if self.saved[k].0 == x {
                self.saved[k].0 = Val::NONE;
                return;
            }
        }
        self.first[1 - a].push(Inst::Effect(Host::Drop, x));
    }

    fn block(&mut self, ssa: &mut Ssa, i: usize) {
        self.plan[i].start = self.edits.len();
        let block = ssa.blocks[i].clone();
        let start = block.range().start;
        let end = wide(block.code.end);
        self.after(ssa, i, block.end, end);
        self.barrier = self.edits.len();
        let mut after = end;
        for j in (start..end).rev() {
            if j > start
                && let (v, Inst::Binary(Bin::To, a, _)) = ssa.code[j]
            {
                self.wrap_first(ssa, j, a, ssa.repr[v.index()]);
            }
            self.instruction(ssa, j, after);
            if !matches!(ssa.code[j].1, Inst::Result(_)) {
                after = j;
            }
        }
        self.parameters(ssa, i);
    }

    /// If only the low bits of a sum or product survive, wrap its input.
    /// Numbers that fit without a pointer already need no wide arithmetic.
    fn wrap_first(&self, ssa: &mut Ssa, j: usize, a: Val, ty: Repr) {
        if ty.wraps()
            && ssa.repr[a.index()].exact()
            && counts(ssa, a)
            && !self.live.has(a)
            && let (prev, Inst::Binary(op @ (Bin::Add | Bin::Mul), x, y)) = ssa.code[j - 1]
            && prev == a
            && ssa.repr[y.index()] == Repr::NUMERAL
            && ssa.ranges[y.index()].min >= 0
            && ssa.ranges[y.index()].max <= Range::of(ty).max
        {
            ssa.repr[a.index()] = ty;
            ssa.ranges[a.index()] = Range::of(ty);
            ssa.code[j - 1].1 = Inst::Binary(Bin::To, x, x);
            ssa.code[j].1 = Inst::Binary(op, a, y);
        }
    }

    fn parameters(&mut self, ssa: &Ssa, i: usize) {
        let block = &ssa.blocks[i];
        let first = self.saved.len();
        for p in block.params() {
            if counts(ssa, p) && !self.live.remove(p) {
                self.saved.push((p, 0));
            }
        }
        // Both targets also emit the header test at the back edge. Keep it
        // alone by dropping unused parameters at the start of either arm.
        let unused = Args::new(first..self.saved.len());
        if let End::Branch(_, yes, no) = block.end {
            self.plan[yes.index()].unused = unused;
            self.plan[no.index()].unused = unused;
        } else {
            self.plan[i].unused = unused;
        }
        if i != 0 {
            let at = self.saved.len();
            self.saved.extend_from_slice(&self.live.values);
            self.plan[i].live = Args::new(at..self.saved.len());
            self.plan[i].slot = self.live.slot;
        }
    }

    fn after(&mut self, ssa: &Ssa, i: usize, end: End, at: usize) {
        self.live.values.clear();
        self.live.slot = None;
        let args = match end {
            End::Return(args) => args,
            End::Jump(to, args) => {
                let target = to.index();
                if target > i {
                    let plan = &self.plan[target];
                    self.live
                        .values
                        .extend_from_slice(&self.saved[plan.live.range()]);
                    self.live.slot = plan.slot;
                } else {
                    self.repeated(ssa, target, i, args);
                }
                args
            }
            End::Branch(_, yes, no) => {
                self.branch(ssa, i, [yes.index(), no.index()], at);
                return;
            }
        };
        if let End::Jump(to, args) = end {
            // The target has already used the owners of the values it borrows.
            let params = ssa.blocks[to.index()].params().rev();
            for (p, &x) in params.zip(ssa.args(args).iter().rev()) {
                if !ssa.repr[p.index()].is_borrowed() {
                    self.use_value(ssa, x, at, true);
                    if !self.updates.is_empty() && owns(ssa, p) {
                        self.origins[p.index()].fresh = true;
                        self.moves.push((x, p));
                    }
                }
            }
        } else {
            self.give_all(ssa, at, args);
        }
    }

    fn branch(&mut self, ssa: &Ssa, i: usize, [yes, no]: [usize; 2], at: usize) {
        let error = if ssa.absent.is_empty() {
            None
        } else {
            ssa.blocks[i].test(&ssa.code)
        };
        let absent = |arm: Bin, v: Val| {
            error.is_some_and(|(op, status, ..)| op == arm && ssa.absent.contains(&(status, v)))
        };
        self.arm(yes, no, |v| ssa.small_in(no, v) || absent(Bin::Ge, v));
        self.arm(no, yes, |v| ssa.small_in(yes, v) || absent(Bin::Lt, v));
        if !self.plan[i].header {
            // Nothing needs a tested number any more, as in `n > 0`.
            if !ssa.tested.is_empty()
                && let Some((_, a, b, ..)) = ssa.blocks[i].test(&ssa.code)
            {
                for v in [a, b] {
                    let small = [yes, no].map(|arm| ssa.small_in(arm, v));
                    if small[0] != small[1] && counts(ssa, v) && !self.live.has(v) {
                        self.live.insert(v, u64::MAX);
                        self.first[usize::from(small[0])].push(Inst::Effect(Host::Drop, v));
                    }
                }
            }
        }
        if !self.plan[i].header {
            self.vacate(ssa, [yes, no]);
            self.sink(ssa, [yes, no], at);
        }
        self.live.slot = self.plan[yes].slot.and_then(|a| match self.plan[no].slot {
            Some(b) if (a.list, a.index) == (b.list, b.index) => Some(Slot {
                words: a.words & b.words,
                ..a
            }),
            _ => None,
        });
    }

    /// One arm replaces an item that it also keeps a reference to, and the other needs
    /// the old list. So only the first can empty the item's place before it changes the item.
    fn vacate(&mut self, ssa: &Ssa, arms: [usize; 2]) {
        for (a, b) in [(0, 1), (1, 0)] {
            let [Some(slot), None] = [a, b].map(|k| self.plan[arms[k]].slot) else {
                continue;
            };
            for &(v, _) in &self.saved[self.plan[arms[a]].live.range()] {
                if let Some(Inst::Read(list, at, i)) = ssa.earlier(v)
                    && (list, index(ssa, list, at)) == (slot.list, slot.index)
                    && slot.words >> i & 1 != 0
                    && owns(ssa, v)
                {
                    self.first[a].push(Inst::Vacate(list, at, i));
                }
            }
        }
    }

    /// Let the other arm release what only this one needs, unless that arm has
    /// `nothing` to release.
    fn arm(&mut self, arm: usize, other: usize, nothing: impl Fn(Val) -> bool) {
        let start = self.saved.len();
        for i in self.plan[arm].live.range() {
            let (v, mask) = self.saved[i];
            self.live.insert(v, mask);
            if !nothing(v)
                && self.saved[self.plan[other].live.range()]
                    .binary_search_by_key(&v, |x| x.0)
                    .is_err()
            {
                self.saved.push((v, mask));
            }
        }
        self.plan[other].dead = Args::new(start..self.saved.len());
    }

    /// A loop keeps what it captures until the exit, even on iterations
    /// that pass a capture to a consuming use.
    fn repeated(&mut self, ssa: &Ssa, header: usize, last: usize, args: Args) {
        self.plan[header].header = true;
        let first = wide(ssa.blocks[header].params.start);
        // A loop that doesn't use a list leaves its slots alone.
        let mut slot = self.plan[last + 1].slot.filter(|s| s.list.index() < first);
        for i in self.plan[last + 1].live.range() {
            let (x, fields) = self.saved[i];
            if x.index() < first {
                self.live.insert(x, fields);
            }
        }
        let mut read = |x: Val| {
            let whole = Owner {
                value: x,
                fields: u64::MAX,
            };
            let Owner { value, fields } = self.loans.owner(x).unwrap_or(whole);
            slot = slot.filter(|s| s.list != value);
            if value.index() < first && counts(ssa, value) {
                self.live.insert(value, fields);
                // A branch in the loop cannot take a capture anew on each retry.
                let opened = &mut self.origins[value.index()].opened;
                *opened = (*opened).min(ssa.blocks[header].code.start.saturating_sub(1));
            }
        };
        ssa.inputs(header, last, &mut read);
        ssa.args(args).iter().copied().for_each(read);
        self.live.slot = slot;
    }

    fn effect(&mut self, at: usize, op: Host, v: Val) {
        self.edits.push((at, Inst::Effect(op, v)));
    }

    fn use_value(&mut self, ssa: &Ssa, v: Val, before: usize, takes: bool) -> bool {
        if let Some(owner) = self.loans.owner(v) {
            self.use_owner(ssa, owner, before, takes);
            if takes {
                self.effect(before, Host::Hold, v);
            }
            return false;
        }
        if !counts(ssa, v) {
            // A number that something else keeps alive needs a reference here.
            if takes && ssa.repr[v.index()].number() && !ssa.ranges[v.index()].small() {
                self.effect(before, Host::Hold, v);
            }
            return false;
        }
        if self.live.slot.is_some_and(|s| s.list == v) {
            self.live.slot = None;
        }
        let last = self.live.insert(v, u64::MAX) == 0;
        if takes && last {
            self.barrier = self.edits.len();
        } else if takes {
            self.origins[v.index()].shared = true;
            self.effect(before, Host::Hold, v);
        } else if last {
            self.effect(before + 1, Host::Drop, v);
        }
        last
    }

    /// Keep the owner of a borrowed value alive for a use of that value. Before
    /// something takes the value, it gets its own reference.
    fn use_owner(&mut self, ssa: &Ssa, owner: Owner, before: usize, takes: bool) {
        let Owner { value, fields } = owner;
        if !counts(ssa, value) {
            return;
        }
        if self.live.slot.is_some_and(|s| s.list == value) {
            self.live.slot = None;
        }
        if self.live.insert(value, fields) == 0 {
            self.effect(before + usize::from(!takes), Host::Drop, value);
        }
    }

    fn give_all(&mut self, ssa: &Ssa, j: usize, args: Args) {
        for &x in ssa.args(args).iter().rev() {
            self.use_value(ssa, x, j, true);
        }
    }

    // If only reads separate a projection from its release, borrow it
    // from the parent. If the parent dies here, release it there instead.
    fn borrow(&mut self, ssa: &Ssa, v: Val, op: Inst) -> bool {
        let Some((_, Inst::Effect(Host::Drop, x))) = self.edits[self.barrier..].last_mut() else {
            return false;
        };
        if *x != v {
            return false;
        }
        match op {
            Inst::Read(base, ..) | Inst::Field(base, _) if counts(ssa, base) => {
                let fields = match op {
                    Inst::Field(_, i) => 1u64.checked_shl(i).unwrap_or(u64::MAX),
                    _ => u64::MAX,
                };
                if self.live.insert(base, fields) == 0 {
                    *x = base;
                    return true;
                }
            }
            Inst::Global(_) | Inst::Host(Host::Demand, _) | Inst::Literal(..) | Inst::Num(_) => (),
            _ => return false,
        }
        self.edits.pop();
        true
    }

    fn result(&mut self, ssa: &mut Ssa, j: usize, after: usize) -> bool {
        let (v, op) = ssa.code[j];
        if !counts(ssa, v) {
            return false;
        }
        if self.live.remove(v) {
            return !self.borrow(ssa, v, op);
        }
        // A traversal can read the original list. Keep a copy only if it escapes.
        if matches!(
            op,
            Inst::Host(
                Host::Prefix | Host::Suffix | Host::Sublist | Host::Reverse | Host::Rotate,
                _
            )
        ) {
            ssa.code[j].1 = Inst::Num(0);
            ssa.repr[v.index()] = Repr::NUMERAL;
        } else if !matches!(
            op,
            Inst::Field(..)
                | Inst::Read(..)
                | Inst::Global(_)
                | Inst::Host(Host::Demand, _)
                | Inst::Literal(..)
                | Inst::Num(_)
                | Inst::Binary(..)
        ) {
            self.effect(after, Host::Drop, v);
        }
        false
    }

    // Move a field out of a private record when only its siblings remain
    // live. A shared record supplies a new reference instead. If nothing can
    // use up the field before the release of the record, that does it.
    fn field(&mut self, ssa: &mut Ssa, j: usize, base: Val, i: u32, used: bool) {
        if !counts(ssa, base) {
            if self.loans.owner(base).is_some() {
                self.use_value(ssa, base, j, false);
                if used {
                    self.effect(j + 1, Host::Hold, ssa.code[j].0);
                }
            }
            return;
        }
        let bit = 1u64.checked_shl(i).unwrap_or(u64::MAX);
        let live = self.live.insert(base, bit);
        if live == 0 {
            self.effect(j + 1, Host::Drop, base);
        }
        if !used {
            return;
        }
        let number = ssa.repr[ssa.code[j].0.index()].number();
        if live & bit != 0 {
            self.effect(j + 1, Host::Hold, ssa.code[j].0);
        } else if self.unpack(base, bit, number) {
        } else if number {
            self.effect(j + 1, Host::Hold, ssa.code[j].0);
        } else {
            ssa.code[j].1 = Inst::TakeField(base, u8::try_from(i).unwrap());
            self.barrier = self.edits.len();
        }
    }

    /// Let the release of a record hand over its fields in `bits`.
    fn unpack(&mut self, base: Val, bits: u64, number: bool) -> bool {
        let Some((_, last)) = self.edits[self.barrier..].last_mut() else {
            return false;
        };
        let Ok(bits) = u16::try_from(bits) else {
            return false;
        };
        let numbers = if number { bits } else { 0 };
        match last {
            Inst::Effect(Host::Drop, x) if *x == base => {
                *last = Inst::ReleaseRest(base, bits, numbers);
            }
            Inst::ReleaseRest(x, taken, all) if *x == base => {
                *taken |= bits;
                *all |= numbers;
            }
            _ => return false,
        }
        true
    }

    /// A sublist can reuse its source only on its last use. When it must
    /// copy plain items, it can read the source through a borrow.
    fn copies_slice(&self, ssa: &Ssa, list: Val) -> bool {
        (self.live.has(list) || self.loans.owner(list).is_some())
            && ssa.repr[list.index()].pointers() == 0
            && mode(ssa, list) == 0
    }

    fn instruction(&mut self, ssa: &mut Ssa, j: usize, after: usize) {
        let used = self.result(ssa, j, after);
        let (v, op) = ssa.code[j];
        match op {
            Inst::Field(base, i) => self.field(ssa, j, base, i, used),
            Inst::Read(base, at, i) => self.item(ssa, (j, after), (base, at, i), used),
            Inst::Store(..) | Inst::Replace(..) | Inst::StoreBytes(..) => self.write(ssa, j),
            Inst::Record(args) => self.give_all(ssa, j, args),
            Inst::Call(f, args) => {
                let taken = !*self.mask(f.index()).get_or_insert(0);
                self.call(ssa, j, after, args, taken);
            }
            Inst::Host(Host::Sublist, args) if self.copies_slice(ssa, ssa.args(args)[0]) => {
                ssa.code[j].1 = Inst::Host(Host::CopySlice, args);
                self.call(ssa, j, j + 1, args, 0);
            }
            Inst::Host(op, args) => self.call(ssa, j, j + 1, args, takes(op)),
            Inst::Length(x) => self.pass(ssa, x, j),
            Inst::MoveItem(x, _) => {
                self.use_value(ssa, x, j, false);
            }
            Inst::Binary(Bin::To, a, _) if same_number(ssa, v, a) => {
                self.use_value(ssa, a, j, used);
            }
            Inst::Binary(_, a, b) => {
                self.use_value(ssa, a, j, false);
                self.use_value(ssa, b, j, false);
            }
            _ => {}
        }
    }

    /// Write a word of an item, unless it's already there.
    fn write(&mut self, ssa: &mut Ssa, j: usize) {
        let (v, op) = ssa.code[j];
        match op {
            Inst::Store(to, at, x, i) | Inst::Replace(to, at, x, i)
                if unchanged(ssa, j, (to, at, i), x) =>
            {
                ssa.code[j].1 = Inst::Num(0);
                ssa.repr[v.index()] = Repr::NUMERAL;
            }
            Inst::Replace(to, at, x, i) if ssa.repr[to.index()].pointers() != 0 => {
                let index = index(ssa, to, at);
                let same = |s: &Slot| (s.list, s.index) == (to, index);
                let words = 1 << i | self.live.slot.filter(same).map_or(0, |s| s.words);
                self.use_value(ssa, to, j, false);
                self.use_value(ssa, x, j, true);
                self.live.slot = Some(Slot::new(to, index, words));
            }
            Inst::Store(to, _, x, _) | Inst::Replace(to, _, x, _) | Inst::StoreBytes(to, _, x) => {
                // An update also writes the words that hold no pointer.
                if ssa.repr[to.index()].packed() {
                    self.pass(ssa, to, j);
                } else {
                    self.use_value(ssa, to, j, false);
                }
                self.use_value(ssa, x, j, true);
            }
            _ => {}
        }
    }

    /// Use a list in a way that doesn't look at the slot an update will replace.
    fn pass(&mut self, ssa: &Ssa, list: Val, j: usize) {
        let slot = self.live.slot;
        self.use_value(ssa, list, j, false);
        self.live.slot = slot;
    }

    /// Read a word of an item, or take it out of a list that an update will write it to.
    fn item(
        &mut self,
        ssa: &mut Ssa,
        (j, after): (usize, usize),
        (list, at, i): (Val, Val, u8),
        used: bool,
    ) {
        let v = ssa.code[j].0;
        let word = 1_u8.checked_shl(i.into()).unwrap_or(0);
        let same = |s: &Slot| s.list == list && s.index == index(ssa, list, at);
        let other = self.live.slot.is_some_and(|s| s.list != list);
        let slot = self.live.slot.filter(same);
        let takes = used && owns(ssa, v) && slot.is_some_and(|s| s.words & word != 0);
        if takes {
            ssa.code[j].1 = Inst::TakeItem(list, at, i);
            self.barrier = self.edits.len();
        }
        self.use_value(ssa, list, j, false);
        // A read of another list doesn't look at the slot, unless that list is in it.
        if !other {
            self.live.slot = slot.map(|s| Slot {
                words: s.words & !word,
                ..s
            });
        }
        if used && !takes {
            self.effect(after, Host::Hold, v);
        }
    }

    fn call(&mut self, ssa: &Ssa, j: usize, after: usize, args: Args, taken: u64) {
        use Host::{Append, Arguments, Array, Cons, Grow, Private, RoomyArray, SplitText};
        let args = ssa.args(args);
        let (v, inst) = ssa.code[j];
        // A call can borrow and take the same value. Keep the borrow live
        // while transferring ownership, and put releases after every result.
        for (i, &x) in args.iter().enumerate() {
            if taken & Val::new(i).bit() == 0 {
                self.use_value(ssa, x, after - 1, false);
            }
        }
        let grows = matches!(inst, Inst::Host(Append | Cons, _)) && ssa.repr[v.index()].packed();
        if (grows
            || matches!(
                inst,
                Inst::Host(
                    Private | Array | RoomyArray | Grow | SplitText | Arguments,
                    _
                )
            ))
            && pointers(ssa, v)
        {
            self.effect(j + 1, Host::Manage, v);
        }
        // In set(xs, i, x) take x before xs. If xs dies here, a read of
        // the same slot can move the old item out.
        if let Inst::Host(Host::SetWord, _) = inst {
            self.use_value(ssa, args[2], j, true);
            if self.use_value(ssa, args[0], j, true) && pointers(ssa, v) {
                let index = index(ssa, args[0], args[1]);
                self.live.slot = Some(Slot::new(args[0], index, 1));
            }
        } else if let Inst::Host(Private, _) = inst {
            // A word that an update replaces can move out of the list before that.
            let slot = self.live.slot.filter(|s| s.list == v);
            if self.use_value(ssa, args[0], j, true) {
                self.live.slot = slot.map(|s| Slot { list: args[0], ..s });
            }
        } else if taken != 0 {
            for (i, &x) in args.iter().enumerate() {
                if taken & Val::new(i).bit() != 0 {
                    self.use_value(ssa, x, j, true);
                }
            }
        }
    }

    fn rebuild(&mut self, ssa: &mut Ssa) {
        for (i, plan) in self.plan.iter().enumerate() {
            if plan.start == self.edits.len()
                && plan.dead.is_empty()
                && plan.unused.is_empty()
                && plan.sunk.is_empty()
            {
                continue;
            }
            let start = ssa.code.len();
            for &inst in &self.sunk[plan.sunk.range()] {
                if !idle(ssa, i, inst) {
                    ssa.code.push((Val::NONE, inst));
                }
            }
            for k in plan.dead.range().chain(plan.unused.range()) {
                let x = self.saved[k].0;
                if x != Val::NONE && !ssa.small_in(i, x) {
                    ssa.code.push((Val::NONE, Inst::Effect(Host::Drop, x)));
                }
            }
            let block = ssa.blocks[i].range();
            let mut from = block.start;
            for (at, inst) in self.edits.drain(plan.start..).rev() {
                ssa.code.extend_from_within(from..at);
                if !idle(ssa, i, inst) {
                    ssa.code.push((Val::NONE, inst));
                }
                from = at;
            }
            ssa.code.extend_from_within(from..block.end);
            ssa.blocks[i].code = narrow(start)..narrow(ssa.code.len());
        }
        fits(ssa.code.len());
    }
}
