// A list transformer takes ownership of its input. Other functions borrow it.
// Copy by default, then remove the copy on a proven final use.
use super::{Arg, Front, Type};
use crate::check::{BOOL, END_RECORD, END_RECORDS, F64, FLAGS, INTS, RECORD, RECORDS, Ty, integer};
use crate::ssa::{
    Args,
    End::{Branch, Jump, Return},
    Host, Inst, Val,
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
    // Keep the proof local. A pointer escaping to another aggregate, call
    // or join can have a hidden alias even after its own last visible use.
    fn owners(&self, id: usize) -> (u128, u128, u128, u128) {
        let mut fresh = if self.pair_state(id).is_some() {
            3
        } else {
            self.consumes(id).unwrap_or(0)
        };
        let (mut shared, mut used, mut initial, mut loops) = (0, 0, 0, 0);
        let ssa = self.ssa.ssa();
        let parent = self.frame.state;
        let state = ssa.repr.get(parent.index());
        let (mut fields, mut records, mut stored) = (0, 0, 0);
        for (i, b) in ssa.blocks.iter().enumerate() {
            for &(v, inst) in &ssa.code[b.range()] {
                match inst {
                    Inst::Literal(a, b) if a == b => initial |= bit(v),
                    Inst::Host(Host::Copy | Host::CopyState, _) => initial |= bit(v),
                    Inst::Field(p, j)
                        if p == parent && v.index() == ssa.arity() + crate::ssa::wide(j) =>
                    {
                        fields |= bit(v);
                    }
                    Inst::Field(p, _) => shared |= bit(p),
                    Inst::Host(Host::RecordAlloc, _) => {
                        if state == Some(&ssa.repr[v.index()]) {
                            records |= bit(v);
                        }
                    }
                    Inst::Store(p, _, x) if records & bit(p) != 0 => {
                        if bit(x) == 0 {
                            shared |= bit(p);
                        }
                        shared |= stored & bit(x);
                        stored |= bit(x);
                    }
                    Inst::Store(_, _, x) => shared |= bit(x),
                    Inst::Host(Host::Restore | Host::Keep | Host::KeepState, _) => continue,
                    // ASCII validation returns one of its two inputs unchanged.
                    Inst::Host(Host::FromAscii, _) => {
                        inst.inputs(&ssa.operands, |x| shared |= bit(x));
                    }
                    // A word can itself point to another list.
                    Inst::Host(Host::RepeatWord | Host::Append | Host::SetWord | Host::Cons, _) => {
                        fresh |= bit(v);
                        inst.inputs(&ssa.operands, |x| shared |= bit(x));
                    }
                    Inst::Host(..) => fresh |= bit(v),
                    Inst::Call(f, _) if self.consumes(f.index()).is_some() => {
                        let (_, second) = self.returns(f.index()).unwrap();
                        fresh |= bit(if matches!(second, Some(RECORDS..=END_RECORDS)) {
                            v + 1
                        } else {
                            v
                        });
                    }
                    Inst::Call(f, _) if self.pair_state(f.index()).is_some() => {
                        fresh |= bit(v) | bit(v + 1);
                    }
                    Inst::Call(f, _) if self.state_arg(f.index()).is_some() => fresh |= bit(v),
                    Inst::Call(f, _) if !self.borrows(f.index()) => {
                        inst.inputs(&ssa.operands, |x| shared |= bit(x));
                    }
                    _ => (),
                }
                inst.inputs(&ssa.operands, |x| used |= bit(x));
            }
            let Jump(to, values) = b.end else { continue };
            let target = &ssa.blocks[to.index()];
            if target.code.is_empty() && matches!(target.end, Return(_)) {
                continue;
            }
            let (to, values) = (to.index(), ssa.args(values));
            for (p, &v) in target.params().zip(values) {
                // An empty or privately copied loop slot can take ownership of a new
                // list produced in the body and handed only to this slot.
                if i < to && initial & bit(v) != 0 {
                    loops |= bit(p);
                } else if i > to
                    && v.index() > crate::ssa::wide(target.params.start)
                    && fresh & !used & bit(v) != 0
                    && values.iter().filter(|&&x| x == v).count() == 1
                {
                    fresh |= loops & bit(p);
                }
                shared |= bit(v);
                used |= bit(v);
            }
        }
        // A moved record takes all of its children. Never move a child
        // separately or while its parent can still be observed.
        if bit(parent) & shared == 0 && bit(parent) != 0 {
            fresh |= fields;
        }
        if stored & (!fresh | shared) == 0 && stored != 0 {
            fresh |= records;
        }
        (fresh & !shared & !stored, fields, records, stored)
    }

    pub(super) fn updates(&mut self, id: usize) {
        let (owners, fields, records, stored) = self.owners(id);
        let parent = bit(self.frame.state);
        let mut borrowed = self.consumes(id).filter(|&x| x > 1).unwrap_or(0);
        let ssa = self.ssa.edit();
        let blocks = &mut ssa.blocks;
        let mut live = vec![(0, 0); blocks.len()];
        for i in (0..blocks.len()).rev() {
            let uses = |args| {
                ssa.operands[Args::range(args)]
                    .iter()
                    .fold(0, |b, &v| b | bit(v))
            };
            let mut needed = match blocks[i].end {
                Branch(_, a, b) => live[a.index()].0 | live[b.index()].0,
                Return(args) => uses(args),
                Jump(to, args) => {
                    let to = to.index();
                    let after = if to > i {
                        live[to].0
                    } else {
                        // Protect captures inside the loop, not in its preheader.
                        let outer = bit(blocks[to].params().next().unwrap()).wrapping_sub(1);
                        for l in &mut live[to..=i] {
                            l.1 |= outer;
                        }
                        0
                    };
                    after | uses(args)
                }
            };
            if borrowed != 0
                && let Jump(_, a) | Return(a) = blocks[i].end
            {
                borrowed &= !uses(a);
            }
            let block = &mut blocks[i];
            let unique = |v, needed| {
                let aliases = if records & bit(v) != 0 {
                    stored | parent
                } else if fields & bit(v) != 0 {
                    parent
                } else {
                    0
                };
                owners & bit(v) != 0 && (needed | live[i].1) & (bit(v) | aliases) == 0
            };
            let code = &mut ssa.code[block.range()];
            let mut kept = code.len();
            for j in (0..code.len()).rev() {
                // Read the old length before the update so it need not
                // keep a second copy of the whole list alive.
                if let Inst::Length(v) = code[j].1
                    && j >= 2
                    && let Inst::Host(Host::Copy, args) = code[j - 2].1
                    && ssa.operands[args.range()][0] == v
                    && matches!(
                        code[j - 1].1,
                        Inst::Host(Host::Append | Host::SetWord | Host::Swap, _)
                    )
                {
                    code[j - 2..=j].rotate_right(1);
                }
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
                    && let Some(dest) = match code[kept..]
                        .iter()
                        .find(|(_, op)| !matches!(op, Inst::Host(Host::Copy, _)))
                    {
                        Some((_, Inst::Call(_, dest) | Inst::Host(_, dest))) => Some(*dest),
                        None => match block.end {
                            Jump(_, args) => Some(args),
                            _ => None,
                        },
                        _ => None,
                    }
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
            live[i].0 = needed;
            // A recursive call may forward a read-only buffer in its original
            // slot. Any other escape or destructive use requires an owned input.
            if borrowed != 0 {
                for &(_, op) in &code[kept..] {
                    match op {
                        Inst::Length(_)
                        | Inst::Read(..)
                        | Inst::Host(Host::Sublist | Host::Copy, _) => (),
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
            }
        }
        if borrowed != 0 {
            self.borrowed.insert(id, borrowed);
        }
    }
}
