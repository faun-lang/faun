//! A call such as put(cache, key, value) can move the buffers inside cache
//! if each field has one owner. A caller that keeps cache passes zero, so
//! put and its callees still copy each list before writing.
use super::{Arg, Front, Ty, update::Transfer};
use crate::{
    check::{END_LIST, END_RECORD, INTS, RECORD, TUPLES, payload, scalar},
    ssa::{Args, End, FunId, Host, Inst, Ssa, Val},
};

fn bit(v: Val) -> u128 {
    1 << v.index()
}

#[derive(Default)]
struct Moves {
    dead: u128,
    projected: u128,
    borrowed: u128,
    slots: Vec<(u128, u64)>, // ancestors, projected fields
}

impl Moves {
    fn take(&mut self, v: Val) -> Option<()> {
        let mask = bit(v);
        ((self.dead | self.borrowed | self.projected) & mask == 0).then_some(())?;
        self.dead |= mask | self.slots[v.index()].0;
        Some(())
    }

    fn returns(&self, args: &[Val]) -> Option<()> {
        args.iter()
            .all(|&x| (self.dead | self.borrowed) & bit(x) == 0)
            .then_some(())
    }

    fn field(&mut self, v: Val, p: Val, j: u32) -> Option<()> {
        let fields = &mut self.slots[p.index()].1;
        let slot = 1u64.checked_shl(j)?;
        (*fields & slot == 0).then_some(())?;
        *fields |= slot;
        self.projected |= bit(p);
        self.slots[v.index()].0 = bit(p) | self.slots[p.index()].0;
        if self.borrowed & bit(p) != 0 {
            self.borrowed |= bit(v);
        }
        Some(())
    }
}

impl Front<'_, '_> {
    pub(super) fn immutable(&self, t: Ty) -> bool {
        t == TUPLES || self.plain(t) || payload(t).is_some_and(scalar)
    }

    pub(super) fn movable(&mut self, id: usize, t: Ty) -> bool {
        let t = self.types.layout(t);
        if !matches!(t, RECORD..=END_RECORD) || !self.is_linked(t) {
            return false;
        }
        let [Arg::Data(first), rest @ ..] = &self.args[self.instances[id].args()] else {
            return false;
        };
        self.types.layout(*first) == t
            && rest
                .iter()
                .all(|a| matches!(a, Arg::Data(t) if self.immutable(*t)))
            && !self.closures.contains_key(&self.instances[id].def)
    }

    pub(super) fn moves(&mut self, id: usize) {
        let Some(edits) = self.moves_if_owned() else {
            return;
        };
        let flag = self.ssa.ssa().arity().checked_sub(1).map(Val::new);
        if flag.is_some() {
            self.aggregates.get_mut(&id).unwrap().transfer = Some(Transfer::Move(true));
        }
        for i in edits {
            let ssa = self.ssa.edit();
            match ssa.code[i].1 {
                Inst::Host(Host::CopyList, a) => {
                    let args = ssa.arguments([ssa.args(a)[0], flag.unwrap()]);
                    ssa.code[i].1 = Inst::Host(Host::Claim, args);
                }
                Inst::Call(_, a) => {
                    let last = &mut ssa.operands[a.range().end - 1];
                    if let Some(p) = flag {
                        *last = p;
                    } else {
                        let v = *last;
                        self.ssa.set_int(v, 1);
                    }
                }
                _ => unreachable!(),
            }
        }
    }

    // On failure every call still borrows and every update copies.
    fn moves_if_owned(&self) -> Option<Vec<usize>> {
        let ssa = self.ssa.ssa();
        let n = ssa.repr.len();
        (n <= 128).then_some(())?;
        let mut moves = Moves {
            slots: vec![(0, 0); n],
            ..Moves::default()
        };
        let mut dead = vec![0; ssa.blocks.len()];
        let mut edits = vec![];
        for (i, b) in ssa.blocks.iter().enumerate() {
            moves.dead = dead[i];
            for k in b.range() {
                let (v, op) = ssa.code[k];
                if self.move_op(&mut moves, ssa, v, op)? {
                    edits.push(k);
                }
            }
            match b.end {
                End::Branch(_, a, b) => {
                    dead[a.index()] |= moves.dead;
                    dead[b.index()] |= moves.dead;
                }
                End::Return(a) => moves.returns(ssa.args(a))?,
                End::Jump(to, a) => {
                    let t = &ssa.blocks[to.index()];
                    if t.code.is_empty() && matches!(t.end, End::Return(_)) {
                        moves.returns(ssa.args(a))?;
                    } else {
                        self.move_args(&mut moves, ssa, a)?;
                    }
                    if to.index() <= i {
                        // Every iteration can still read the captures.
                        let outer = bit(t.params().next()?) - 1;
                        ((moves.dead & !dead[to.index()]) & outer == 0).then_some(())?;
                    } else {
                        dead[to.index()] |= moves.dead;
                    }
                }
            }
        }
        Some(edits)
    }

    fn move_args(&self, moves: &mut Moves, ssa: &Ssa, a: Args) -> Option<()> {
        for &x in ssa.args(a) {
            if !self.immutable(ssa.repr[x.index()].ty()) {
                moves.take(x)?;
            }
        }
        Some(())
    }

    fn move_op(&self, moves: &mut Moves, ssa: &Ssa, v: Val, op: Inst) -> Option<bool> {
        let ty = |x: Val| ssa.repr[x.index()].ty();
        let plain = |x| self.immutable(ty(x));
        // A list update leaves the scalar fields of its parent intact.
        if matches!(op, Inst::Field(..)) && plain(v) {
            return Some(false);
        }
        let mut inputs = 0;
        op.inputs(&ssa.operands, |x| inputs |= bit(x));
        (moves.dead & inputs == 0).then_some(())?;
        match op {
            Inst::Field(p, j) => moves.field(v, p, j)?,
            Inst::Read(..) if !plain(v) => moves.borrowed |= bit(v),
            Inst::Store(to, _, x) if !plain(x) => {
                if moves.borrowed & bit(x) == 0 {
                    moves.take(x)?;
                } else if !matches!(ty(to), INTS..=END_LIST) {
                    return None;
                }
            }
            Inst::Record(a, _) | Inst::Host(Host::Append | Host::SetWord | Host::Swap, a) => {
                self.move_args(moves, ssa, a)?;
            }
            Inst::Call(f, a) => return self.move_call(moves, ssa, v, f, a),
            Inst::Host(Host::CopyList, a) => {
                let x = ssa.args(a)[0];
                if moves.borrowed & bit(x) == 0 && ssa.arity() != 0 {
                    moves.take(x)?;
                    return Some(true);
                }
            }
            Inst::Host(Host::RepeatWord, a) if plain(ssa.args(a)[0]) => (),
            Inst::Host(Host::Cell | Host::Array | Host::Concat | Host::Suffix, _) => (),
            Inst::Host(..) | Inst::Second | Inst::Third if !plain(v) => return None,
            _ => (),
        }
        Some(false)
    }

    fn move_call(&self, moves: &mut Moves, ssa: &Ssa, v: Val, f: FunId, a: Args) -> Option<bool> {
        let transfer = self.aggregates.get(&f.index()).and_then(|a| a.transfer);
        match transfer {
            Some(Transfer::Move(true)) => {
                moves.take(ssa.args(a)[0])?;
                return Some(true);
            }
            Some(Transfer::Fill(mask) | Transfer::Lists(mask, 0)) => {
                if matches!(transfer, Some(Transfer::Fill(_))) {
                    moves.borrowed |= bit(v);
                }
                if self.is_linked(ssa.repr[v.index()].ty()) {
                    return None;
                }
                for (j, &x) in ssa.args(a).iter().enumerate().take(128) {
                    if mask >> j & 1 != 0 {
                        moves.take(x)?;
                    }
                }
            }
            _ if self.immutable(ssa.repr[v.index()].ty()) => (),
            _ => return None,
        }
        Some(false)
    }
}
