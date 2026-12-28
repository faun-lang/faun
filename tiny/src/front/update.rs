// A list transformer takes ownership of its input. Other functions borrow it.
// Copy by default, then remove the copy on a proven final use.
use super::{Arg, Front, Type};
use crate::check::{
    BOOL, END_RECORD, END_RECORDS, FLAGS, INT, INTS, RECORD, RECORDS, STRIDE, Ty, scalar,
};
use crate::ssa::{
    Args,
    End::{Branch, Jump, Return},
    Host, Inst, Ssa, Val,
};

// Higher values keep their copy. A loop back edge borrows every capture.
fn bit(v: Val) -> u128 {
    let v = v.index();
    if v < 128 { 1 << v } else { 0 }
}

#[derive(Default)]
struct Ownership {
    fresh: u128,
    shared: u128,
    used: u128,
    initial: u128,
    loops: u128,
    incoming: u128,
    joined: u128,
    fields: u128,
    records: u128,
    stored: u128,
}

// Which argument slots a call can move, and which result gets ownership.
// Unclassified calls can return any of their inputs.
#[derive(Clone, Copy)]
pub(super) enum Transfer {
    Fill(u128),         // private accumulators, but the result can come from a list element
    Lists(u128, usize), // argument mask and result slot
    Pair([Ty; 2]),
    State(usize, Ty),
    Fields,
    Borrow,
    // The last argument grants the callee permission to move the first.
    Move(bool), // whether the result then owns its buffers too
}
use Transfer::{Borrow, Fields, Fill, Lists, Move, Pair, State};

impl Front<'_, '_> {
    fn list_slots(&self, first: Ty, args: &[Arg]) -> Option<Transfer> {
        (args.len() < 128).then_some(())?;
        let mask = args.iter().rev().try_fold(0, |mask, arg| match *arg {
            Arg::Data(INTS..=FLAGS) => Some(mask << 1 | 1),
            Arg::Data(t) if self.plain(t) => Some(mask << 1),
            _ => None,
        })?;
        if first <= FLAGS {
            Some(Lists(mask << 1 | 1, 0))
        } else {
            (mask != 0).then_some(Fill(mask << 1))
        }
    }

    // A record can't contain a list of its own type, even through another
    // record, but a type with constructors can.
    fn is_item(&self, t: Ty, list: Ty) -> bool {
        matches!(list, RECORDS..=END_RECORDS) && list - STRIDE == t && !self.is_linked(t)
    }

    pub(super) fn transfer(&self, id: usize, result: Type) -> Option<Transfer> {
        let args = &self.args[self.instances[id].args()];
        let (out, second) = match result {
            Type::Data(t) => (t.into(), None),
            Type::Pair(a, b) | Type::TryPair(a, b) => (a.into(), Some(b.into())),
            _ => return None,
        };
        if let [Arg::Pair(a @ INTS..=FLAGS, b @ INTS..=FLAGS), rest @ ..] = args
            && second.is_some()
        {
            let matches = (*a, Some(*b)) == (out, second);
            let plain = rest.iter().all(|v| matches!(*v, Arg::Data(INT..=BOOL)));
            return (matches && a != b && plain).then_some(Pair([*a, *b]));
        }
        if let [Arg::Data(list @ INTS..=END_RECORDS), rest @ ..] = args {
            if matches!(out, INTS..=FLAGS)
                && second.is_none()
                && let Some(transfer) = self.list_slots(*list, rest)
            {
                return Some(transfer);
            }
            if rest
                .iter()
                .all(|a| matches!(*a, Arg::Data(t) if scalar(t) || self.is_item(t, *list)))
            {
                if out == *list && second.is_none_or(scalar) {
                    return Some(Lists(1, 0));
                }
                if self.is_item(out, *list) && second == Some(*list) {
                    return Some(Lists(1, 1));
                }
            }
        }
        second.is_none().then_some(())?;
        let read_only = |a: &Arg| matches!(*a, Arg::Data(t) if scalar(t) || self.is_item(out, t));
        if self.plain(out) || args.iter().all(read_only) {
            return Some(Borrow);
        }
        self.state_arg(args, out)
    }

    // The type of a numeral can still be open. It becomes a number.
    pub(super) fn scalar(&self, t: Ty) -> bool {
        scalar(t) || self.types.undecided(t)
    }

    pub(super) fn plain(&self, t: Ty) -> bool {
        scalar(t)
            || matches!(t, RECORD..=END_RECORD)
                && self
                    .fields(t)
                    .is_some_and(|fs| fs.iter().all(|f| scalar(f.1)))
    }

    // The only writable inputs are the state's disjoint list buffers. No
    // other parameter or list element can contain one, even on return.
    fn state_arg(&self, args: &[Arg], out: Ty) -> Option<Transfer> {
        let i = args
            .iter()
            .position(|a| matches!(a, Arg::Data(RECORD..=END_RECORD)))?;
        let Arg::Data(t) = args[i] else { return None };
        let fields = self.fields(t)?;
        let flat = |u| matches!(u, INTS..=END_RECORDS) && self.plain(u - STRIDE);
        for (j, &(_, u)) in fields.iter().enumerate() {
            if !flat(u) || fields[..j].iter().any(|f| f.1 == u) {
                return None;
            }
        }
        (!fields.is_empty()).then_some(())?;
        let field = |u| fields.iter().any(|f| f.1 == u);
        ((out == t || field(out))
            && args.iter().enumerate().all(|(j, a)| {
                i == j || matches!(a, Arg::Data(u) if self.plain(*u) || flat(*u) && !field(*u))
            }))
        .then_some(State(i, t))
    }

    #[inline(never)]
    pub(super) fn copy_args(
        &mut self,
        id: usize,
        base: usize,
        mut transfer: Transfer,
    ) -> Option<&super::Aggregate> {
        if matches!(transfer, Lists(2.., _)) && self.instances[id].state & super::STARTED == 0 {
            self.force(id)?;
            transfer = self.aggregates[&id].transfer?;
        }
        let copy =
            |f: &mut Self, i: usize, t| f.inputs[base + i] = f.copy_buffer(f.inputs[base + i], t);
        match transfer {
            Lists(mut mask, _) | Fill(mut mask) => {
                let start = self.instances[id].args().start;
                while mask != 0 {
                    let i = crate::ssa::wide(mask.trailing_zeros());
                    let Arg::Data(t) = self.args[start + i] else {
                        return None;
                    };
                    copy(self, i, t);
                    mask &= mask - 1;
                }
            }
            Pair([a, b]) => {
                copy(self, 0, a);
                copy(self, 1, b);
            }
            State(i, t) => copy(self, i, t),
            Fields => self.pass_fields(id, base)?,
            Move(_) => {
                if self.frame.arity == 0 {
                    self.ssa.moves = Some(Val::NONE);
                }
                if self.ssa.moves.is_some()
                    && self.instances[id].state & super::STARTED == 0
                    && self.depth < 96
                {
                    self.force(id)?;
                }
                self.inputs.push(self.ssa.int(0));
            }
            Borrow => (),
        }
        self.aggregates.get(&id)
    }

    pub(super) fn copy_buffer(&mut self, v: Val, t: Ty) -> Val {
        self.ssa.copies = true;
        let op = if matches!(t, RECORD..=END_RECORD) {
            Host::CopyState
        } else {
            Host::CopyList
        };
        self.ssa.host(op, &[v], t)
    }

    fn instruction_owners(&self, proof: &mut Ownership, v: Val, inst: Inst) {
        let ssa = self.ssa.ssa();
        let parent = self.frame.state;
        let state = ssa.repr.get(parent.index());
        let mut inputs = 0;
        inst.inputs(&ssa.operands, |x| inputs |= bit(x));
        match inst {
            Inst::Literal(a, b) if a == b => proof.initial |= bit(v),
            Inst::Host(Host::CopyList | Host::CopyState, _) => proof.initial |= bit(v),
            Inst::Field(p, j) if p == parent && v.index() == ssa.arity() + crate::ssa::wide(j) => {
                proof.fields |= bit(v);
            }
            Inst::Field(p, _) => proof.shared |= bit(p),
            Inst::Record(fields, _) if state == Some(&ssa.repr[v.index()]) && bit(v) != 0 => {
                proof.records |= bit(v);
                for &x in ssa.args(fields) {
                    proof.shared |= proof.stored & bit(x);
                    proof.stored |= bit(x);
                }
            }
            Inst::Store(_, _, x) => proof.shared |= bit(x),
            Inst::Host(Host::Restore | Host::Keep | Host::KeepState, _) => return,
            // ASCII validation returns one of its two inputs unchanged.
            Inst::Record(..) | Inst::Host(Host::FromAscii, _) => proof.shared |= inputs,
            // A word can itself point to another list.
            Inst::Host(Host::RepeatWord | Host::Append | Host::SetWord | Host::Cons, _) => {
                proof.fresh |= bit(v);
                proof.shared |= inputs;
            }
            Inst::Host(..) => proof.fresh |= bit(v),
            Inst::Call(f, _) => match self.aggregates.get(&f.index()).and_then(|a| a.transfer) {
                Some(Lists(_, i)) => proof.fresh |= bit(v + i),
                Some(Pair(_)) => proof.fresh |= bit(v) | bit(v + 1),
                Some(State(..)) => proof.fresh |= bit(v),
                Some(Move(_) | Fill(_)) => proof.shared |= inputs,
                None if !scalar(self.instances[f.index()].result) => {
                    proof.shared |= inputs;
                }
                _ => (),
            },
            _ => (),
        }
        proof.used |= inputs;
    }

    // Keep the proof local. A pointer escaping to another aggregate, call
    // or join can have a hidden alias even after its own last visible use.
    fn owners(&self, mask: u128) -> Ownership {
        let mut proof = Ownership {
            fresh: mask,
            ..Ownership::default()
        };
        let ssa = self.ssa.ssa();
        let parent = bit(self.frame.state);
        for (i, b) in ssa.blocks.iter().enumerate() {
            for &(v, inst) in &ssa.code[b.range()] {
                self.instruction_owners(&mut proof, v, inst);
            }
            proof.jump(ssa, i);
        }

        // A jump and its parameter name the same list. Keep the names
        // together for the last-use check, including across other arms.
        let group = proof.incoming | proof.joined;
        if proof.incoming & !proof.fresh == 0
            && group & (proof.shared | proof.stored | proof.fields) == 0
        {
            proof.fresh |= proof.joined;
        } else {
            proof.shared |= group;
        }
        // A moved record takes all of its children. Never move a child
        // separately or while its parent can still be observed.
        if parent & proof.shared == 0 && parent != 0 {
            proof.fresh |= proof.fields;
        }
        if proof.stored & (!proof.fresh | proof.shared) == 0 && proof.stored != 0 {
            proof.fresh |= proof.records;
        }
        proof.fresh &= !proof.shared & !proof.stored;
        proof
    }

    /// Whether a function can change a parameter in place or return it as its own.
    pub(super) fn owns(&self, id: usize, slot: usize) -> bool {
        match self.aggregates.get(&id).and_then(|a| a.transfer) {
            Some(Lists(mask, _) | Fill(mask)) => mask & bit(Val::new(slot)) != 0,
            Some(Pair(_)) => slot < 2,
            _ => false,
        }
    }

    pub(super) fn updates(&mut self, id: usize) {
        let (fresh, mut borrowed) = match self.aggregates.get(&id).and_then(|a| a.transfer) {
            Some(Lists(mask, _)) => (mask, if mask > 1 { mask } else { 0 }),
            Some(Pair(_)) => (3, 0),
            Some(Fill(mask)) => (mask, 0),
            _ => (0, 0),
        };
        let proof = self.owners(fresh);
        let parent = bit(self.frame.state);
        let ssa = self.ssa.edit();
        let mut live = vec![(0, 0); ssa.blocks.len()];
        for i in (0..ssa.blocks.len()).rev() {
            let needed = live_out(ssa, &mut live, i, &mut borrowed);
            let unique = |v, needed| {
                let group = proof.incoming | proof.joined;
                let aliases = if group & bit(v) != 0 {
                    group
                } else if proof.records & bit(v) != 0 {
                    proof.stored | parent
                } else if proof.fields & bit(v) != 0 {
                    parent
                } else {
                    0
                };
                proof.fresh & bit(v) != 0 && (needed | live[i].1) & (bit(v) | aliases) == 0
            };
            live[i].0 = update_block(ssa, i, needed, unique);
            if borrowed != 0 {
                borrowed = read_only(ssa, i, id, borrowed);
            }
        }
        if borrowed != 0 {
            // Only single-result calls take several independent list arguments.
            self.aggregates.get_mut(&id).unwrap().transfer = Some(Lists(fresh & !borrowed, 0));
        }
    }
}

fn live_out(ssa: &Ssa, live: &mut [(u128, u128)], i: usize, borrowed: &mut u128) -> u128 {
    let blocks = &ssa.blocks;
    let (after, args) = match blocks[i].end {
        Branch(_, a, b) => return live[a.index()].0 | live[b.index()].0,
        Return(args) => (0, args),
        Jump(to, args) if to.index() > i => (live[to.index()].0, args),
        Jump(to, args) => {
            // Only loop captures need protection on a back edge.
            let to = to.index();
            let outer = bit(blocks[to].params().next().unwrap()).wrapping_sub(1);
            for l in &mut live[to..=i] {
                l.1 |= outer;
            }
            (0, args)
        }
    };
    let used = ssa.args(args).iter().fold(0, |b, &v| b | bit(v));
    *borrowed &= !used;
    after | used
}

fn hoist_length(code: &mut [(Val, Inst)], operands: &[Val], j: usize) {
    // Read the old length before the update so it need not
    // keep a second copy of the whole list alive.
    use Host::{Append, CopyList, SetWord, Swap};
    if let [
        ..,
        (_, Inst::Host(CopyList, a)),
        (_, Inst::Host(Append | SetWord | Swap, _)),
        (_, Inst::Length(v)),
    ] = code[..=j]
        && operands[a.range()] == [v]
    {
        code[j - 2..=j].rotate_right(1);
    }
}

fn update_block(
    ssa: &mut Ssa,
    i: usize,
    mut needed: u128,
    unique: impl Fn(Val, u128) -> bool,
) -> u128 {
    let block = &mut ssa.blocks[i];
    let code = &mut ssa.code[block.range()];
    let mut kept = code.len();
    // Track the first consumer past a run of copies as we walk backwards.
    let mut target = match block.end {
        Jump(_, args) => args,
        _ => Args::default(),
    };
    for j in (0..code.len()).rev() {
        hoist_length(code, &ssa.operands, j);
        let inst = code[j].1;
        needed &= !bit(code[j].0);
        if let Inst::Host(op @ (Host::Sublist | Host::Concat), args) = inst
            && let [x, y, ..] = ssa.operands[args.range()]
            && x != y
            && unique(x, needed)
        {
            let trim = op == Host::Sublist;
            code[j].1 = Inst::Host(if trim { Host::Trim } else { Host::Extend }, args);
        }
        if let Inst::Host(Host::CopyList | Host::CopyState, args) = inst
            && let v = ssa.operands[args.range()][0]
            && unique(v, needed)
            && let slots = &mut ssa.operands[target.range()]
            && let Some(slot) = slots.iter_mut().find(|x| **x == code[j].0)
        {
            *slot = v;
            needed |= bit(v);
            continue;
        }
        target = match inst {
            Inst::Host(Host::CopyList, _) => target,
            Inst::Call(_, args) | Inst::Host(_, args) => args,
            _ => Args::default(),
        };
        inst.inputs(&ssa.operands, |x| needed |= bit(x));
        kept -= 1;
        code.swap(j, kept);
    }
    block.code.start += u32::try_from(kept).unwrap();
    needed & bit(Val::new(crate::ssa::wide(block.params.start))).wrapping_sub(1)
}

// A recursive call may forward a read-only buffer in its original
// slot. Any other escape or destructive use requires an owned input.
fn read_only(ssa: &Ssa, i: usize, id: usize, mut borrowed: u128) -> u128 {
    for &(_, op) in &ssa.code[ssa.blocks[i].range()] {
        match op {
            Inst::Length(_)
            | Inst::Read(..)
            | Inst::Host(Host::Suffix | Host::Sublist | Host::CopyList, _) => (),
            Inst::Call(f, a) if f.index() == id => {
                for (p, &v) in ssa.operands[a.range()].iter().enumerate() {
                    if v.index() != p {
                        borrowed &= !bit(v);
                    }
                }
            }
            _ => op.inputs(&ssa.operands, |x| borrowed &= !bit(x)),
        }
    }
    borrowed
}

impl Ownership {
    fn jump(&mut self, ssa: &Ssa, i: usize) {
        let Jump(to, values) = ssa.blocks[i].end else {
            return;
        };
        let target = &ssa.blocks[to.index()];
        if target.code.is_empty() && matches!(target.end, Return(_)) {
            return;
        }
        let (to, values) = (to.index(), ssa.args(values));
        for (p, &v) in target.params().zip(values) {
            if i < to
                && values.len() == 1
                && !matches!(target.end, Branch(..))
                && matches!(ssa.repr[p.index()].ty(), INTS..=FLAGS)
                && bit(p) != 0
            {
                self.joined |= bit(p);
                self.incoming |= bit(v);
                if bit(v) == 0 {
                    self.shared |= bit(p);
                }
                self.used |= bit(v);
                continue;
            }
            // An empty or privately copied loop slot can take ownership of a new
            // list produced in the body and handed only to this slot.
            if i < to && self.initial & bit(v) != 0 {
                self.loops |= bit(p);
            } else if i > to
                && v.index() > crate::ssa::wide(target.params.start)
                && self.fresh & !self.used & bit(v) != 0
                && values.iter().filter(|&&x| x == v).count() == 1
            {
                self.fresh |= self.loops & bit(p);
            }
            self.shared |= bit(v);
            self.used |= bit(v);
        }
    }
}
