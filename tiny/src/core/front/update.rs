// A list transformer takes ownership of its input. Other functions borrow it.
// Copy by default, then remove the copy on a proven final use.
use super::{Arg, Front, Type};
use crate::check::{BOOL, END_RECORD, END_RECORDS, F64, FLAGS, INTS, RECORD, RECORDS, Ty, integer};
use crate::ssa::{
    Args, End,
    End::{Branch, Jump, Return},
    Host, Inst, Ssa, Val,
};

const fn scalar(t: Ty) -> bool {
    integer(t) || matches!(t, BOOL | F64)
}

// Higher values keep their copy. A loop back edge borrows every capture.
fn bit(v: Val) -> u128 {
    let v = v.index();
    if v < 128 { 1 << v } else { 0 }
}

// Layouts are closed before use. An element cannot contain the outer
// list of its own type, even through an intermediate record.
fn element(t: Ty, list: Ty) -> bool {
    matches!(list, RECORDS..=END_RECORDS) && super::loops::item(list) == Some(t)
}

#[derive(Default)]
struct Ownership {
    fresh: u128,
    shared: u128,
    used: u128,
    initial: u128,
    loops: u128,
    fields: u128,
    records: u128,
    stored: u128,
}

impl Front<'_, '_> {
    fn returns(&self, id: usize) -> Option<(Ty, Option<Ty>)> {
        let (file, d) = self.definition(self.instances[id].def);
        match file.signature(d)?.result {
            Type::Data(t) => Some((t.into(), None)),
            Type::Pair(a, b) | Type::TryPair(a, b) => Some((a.into(), Some(b.into()))),
            _ => None,
        }
    }

    fn consumes(&self, id: usize) -> Option<u128> {
        let args = &self.args[self.instances[id].args()];
        let [Arg::Data(list @ INTS..=END_RECORDS), rest @ ..] = args else {
            return None;
        };
        let (out, second) = self.returns(id)?;
        if matches!(out, INTS..=FLAGS) && second.is_none() && *list <= FLAGS && args.len() <= 128 {
            let mut mask = 1;
            for (i, arg) in rest.iter().enumerate() {
                match arg {
                    Arg::Data(INTS..=FLAGS) => mask |= 2u128 << i,
                    Arg::Data(t) if scalar(*t) => (),
                    _ => return None,
                }
            }
            return Some(mask);
        }
        ((out == *list && second.is_none_or(scalar)
            || element(out, *list) && second == Some(*list))
            && rest
                .iter()
                .all(|a| matches!(*a, Arg::Data(t) if scalar(t) || element(t, *list))))
        .then_some(1)
    }

    // Distinct element types prevent the two results from sharing a buffer.
    fn pair_state(&self, id: usize) -> Option<[Ty; 2]> {
        let [Arg::Pair(a @ INTS..=FLAGS, b @ INTS..=FLAGS), rest @ ..] =
            &self.args[self.instances[id].args()]
        else {
            return None;
        };
        (a != b
            && self.returns(id)? == (*a, Some(*b))
            && rest
                .iter()
                .all(|arg| matches!(*arg, Arg::Data(t) if scalar(t))))
        .then_some([*a, *b])
    }

    // The type of a numeral can still be open. It becomes a number.
    pub(super) fn scalar(&self, t: Ty) -> bool {
        scalar(t) || self.types.undecided(t)
    }

    fn plain(&self, t: Ty) -> bool {
        scalar(t)
            || matches!(t, RECORD..=END_RECORD)
                && self
                    .fields(t)
                    .is_some_and(|fs| fs.iter().all(|f| scalar(f.1)))
    }

    // The only writable inputs are the state's disjoint list buffers. No
    // other parameter or list element can contain one, even on return.
    pub(super) fn state_arg(&self, id: usize) -> Option<(usize, Ty)> {
        let args = &self.args[self.instances[id].args()];
        let i = args
            .iter()
            .position(|a| matches!(a, Arg::Data(RECORD..=END_RECORD)))?;
        let Arg::Data(t) = args[i] else { return None };
        let fields = self.fields(t)?;
        let flat = |u| {
            matches!(u, INTS..=FLAGS)
                || matches!(u, RECORDS..=END_RECORDS) && self.plain(super::loops::item(u).unwrap())
        };
        if fields.is_empty()
            || !fields
                .iter()
                .enumerate()
                .all(|(j, &(_, u))| flat(u) && fields[..j].iter().all(|f| f.1 != u))
        {
            return None;
        }
        let (out, None) = self.returns(id)? else {
            return None;
        };
        let field = |u| fields.iter().any(|f| f.1 == u);
        ((out == t || field(out))
            && args.iter().enumerate().all(|(j, a)| {
                i == j || matches!(a, Arg::Data(u) if self.plain(*u) || flat(*u) && !field(*u))
            }))
        .then_some((i, t))
    }

    #[inline(never)]
    pub(super) fn copy_args(&mut self, id: usize, base: usize) -> Option<()> {
        if let Some(mask) = self.consumes(id) {
            if mask > 1 && self.instances[id].state & super::STARTED == 0 {
                self.force(id)?;
            }
            let owned = mask & !self.borrowed.get(&id).copied().unwrap_or(0);
            for (i, slot) in self.instances[id].args().enumerate() {
                if owned & bit(Val::new(i)) != 0
                    && let Arg::Data(t) = self.args[slot]
                {
                    self.inputs[base + i] = self.copy_list(self.inputs[base + i], t);
                }
            }
        } else if let Some(pair) = self.pair_state(id) {
            for (i, ty) in pair.into_iter().enumerate() {
                self.inputs[base + i] = self.copy_list(self.inputs[base + i], ty);
            }
        } else if self.records
            && let Some((i, ty)) = self.state_arg(id)
        {
            self.inputs[base + i] = self.copy_state(self.inputs[base + i], ty);
        }
        Some(())
    }

    pub(super) fn copy_state(&mut self, v: Val, t: Ty) -> Val {
        self.ssa.copies = true;
        self.ssa.host(Host::CopyState, &[v], t)
    }

    fn borrows(&self, id: usize) -> bool {
        let Some((out, None)) = self.returns(id) else {
            return false;
        };
        self.plain(out)
            || self.args[self.instances[id].args()]
                .iter()
                .all(|a| matches!(*a, Arg::Data(t) if scalar(t) || element(out, t)))
    }

    pub(super) fn copy_list(&mut self, v: Val, t: Ty) -> Val {
        self.ssa.copies = true;
        self.ssa.host(Host::Copy, &[v], t)
    }

    fn call_owners(&self, id: usize, v: Val) -> Option<u128> {
        if self.consumes(id).is_some() {
            let (_, second) = self.returns(id).unwrap();
            let pair = matches!(second, Some(RECORDS..=END_RECORDS));
            Some(bit(if pair { v + 1 } else { v }))
        } else if self.pair_state(id).is_some() {
            Some(bit(v) | bit(v + 1))
        } else if self.state_arg(id).is_some() {
            Some(bit(v))
        } else {
            self.borrows(id).then_some(0)
        }
    }

    fn instruction_owners(&self, proof: &mut Ownership, v: Val, inst: Inst) {
        let ssa = self.ssa.ssa();
        let parent = self.frame.state;
        let state = ssa.repr.get(parent.index());
        let mut share_inputs = || inst.inputs(&ssa.operands, |x| proof.shared |= bit(x));
        match inst {
            Inst::Literal(a, b) if a == b => proof.initial |= bit(v),
            Inst::Host(Host::Copy | Host::CopyState, _) => proof.initial |= bit(v),
            Inst::Field(p, j) if p == parent && v.index() == ssa.arity() + crate::ssa::wide(j) => {
                proof.fields |= bit(v);
            }
            Inst::Field(p, _) => proof.shared |= bit(p),
            Inst::Host(Host::RecordAlloc, _) if state == Some(&ssa.repr[v.index()]) => {
                proof.records |= bit(v);
            }
            Inst::Host(Host::RecordAlloc, _) => (),
            Inst::Store(p, _, x) if proof.records & bit(p) != 0 => {
                if bit(x) == 0 {
                    proof.shared |= bit(p);
                }
                proof.shared |= proof.stored & bit(x);
                proof.stored |= bit(x);
            }
            Inst::Store(_, _, x) => proof.shared |= bit(x),
            Inst::Host(Host::Restore | Host::Keep | Host::KeepState, _) => return,
            // ASCII validation returns one of its two inputs unchanged.
            Inst::Host(Host::FromAscii, _) => share_inputs(),
            // A word can itself point to another list.
            Inst::Host(Host::RepeatWord | Host::Append | Host::SetWord | Host::Cons, _) => {
                proof.fresh |= bit(v);
                share_inputs();
            }
            Inst::Host(..) => proof.fresh |= bit(v),
            Inst::Call(f, _) => {
                if let Some(mask) = self.call_owners(f.index(), v) {
                    proof.fresh |= mask;
                } else {
                    share_inputs();
                }
            }
            _ => (),
        }
        inst.inputs(&ssa.operands, |x| proof.used |= bit(x));
    }

    // Keep the proof local. A pointer escaping to another aggregate, call
    // or join can have a hidden alias even after its own last visible use.
    fn owners(&self, id: usize) -> Ownership {
        let fresh = if self.pair_state(id).is_some() {
            3
        } else {
            self.consumes(id).unwrap_or(0)
        };

        let mut proof = Ownership {
            fresh,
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

    pub(super) fn updates(&mut self, id: usize) {
        let proof = self.owners(id);
        let parent = bit(self.frame.state);
        let mut borrowed = self.consumes(id).filter(|&x| x > 1).unwrap_or(0);
        let ssa = self.ssa.edit();
        let mut live = vec![(0, 0); ssa.blocks.len()];
        for i in (0..ssa.blocks.len()).rev() {
            let needed = live_out(ssa, &mut live, i, &mut borrowed);
            let unique = |v, needed| {
                let aliases = if proof.records & bit(v) != 0 {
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
            self.borrowed.insert(id, borrowed);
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

fn copy_target(code: &[(Val, Inst)], end: End) -> Option<Args> {
    let next = code
        .iter()
        .find(|(_, op)| !matches!(op, Inst::Host(Host::Copy, _)));
    match (next, end) {
        (Some((_, Inst::Call(_, args) | Inst::Host(_, args))), _) => Some(*args),
        (None, Jump(_, args)) => Some(args),
        _ => None,
    }
}

fn hoist_length(code: &mut [(Val, Inst)], operands: &[Val], j: usize) {
    // Read the old length before the update so it need not
    // keep a second copy of the whole list alive.
    if let Inst::Length(v) = code[j].1
        && j >= 2
        && let Inst::Host(Host::Copy, args) = code[j - 2].1
        && operands[args.range()][0] == v
        && matches!(
            code[j - 1].1,
            Inst::Host(Host::Append | Host::SetWord | Host::Swap, _)
        )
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
    for j in (0..code.len()).rev() {
        hoist_length(code, &ssa.operands, j);
        let inst = code[j].1;
        if let Inst::Host(op @ (Host::Sublist | Host::Concat), args) = inst
            && let values = &ssa.operands[args.range()]
            && unique(values[0], needed)
            && values[0] != values[1]
        {
            let trim = op == Host::Sublist;
            let host = if trim { Host::Trim } else { Host::Extend };
            code[j].1 = Inst::Host(host, args);
        }
        if let Inst::Host(Host::Copy | Host::CopyState, args) = inst
            && let v = ssa.operands[args.range()][0]
            && unique(v, needed)
            && let Some(dest) = copy_target(&code[kept..], block.end)
            && let Some(slot) = ssa.operands[dest.range()]
                .iter_mut()
                .find(|x| **x == code[j].0)
        {
            *slot = v;
            needed |= bit(v);
            continue;
        }
        inst.inputs(&ssa.operands, |x| needed |= bit(x));
        kept -= 1;
        code.swap(j, kept);
    }
    block.code.start += u32::try_from(kept).unwrap();
    needed
}

// A recursive call may forward a read-only buffer in its original
// slot. Any other escape or destructive use requires an owned input.
fn read_only(ssa: &Ssa, i: usize, id: usize, mut borrowed: u128) -> u128 {
    for &(_, op) in &ssa.code[ssa.blocks[i].range()] {
        match op {
            Inst::Length(_) | Inst::Read(..) | Inst::Host(Host::Sublist | Host::Copy, _) => (),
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
