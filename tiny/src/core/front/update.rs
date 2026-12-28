// A list transformer takes ownership of its input. Other functions borrow it.
// Copy by default, then remove the copy on a proven final use.
use super::{Arg, Front, Type};
use crate::check::{BOOL, END_RECORDS, F64, FLAGS, INT, NAT, RECORDS, Ty, U16, U32, U64, WORDS};
use crate::ssa::{
    Args,
    End::{Branch, Jump, Return},
    Host, Inst, Val,
};

// Higher values keep their copy. A loop back edge borrows every capture.
fn bit(v: Val) -> u128 {
    let v = v.index();
    if v < 128 { 1 << v } else { 0 }
}

fn scalar(t: Ty) -> bool {
    matches!(t, INT | NAT | U16 | U32 | U64 | F64 | BOOL)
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

    pub(super) fn consumes(&self, id: usize) -> Option<Ty> {
        let args = &self.args[self.instances[id].args()];
        let [Arg::Data(list @ WORDS..=END_RECORDS), rest @ ..] = args else {
            return None;
        };
        let (out, second) = self.returns(id)?;
        ((out == *list && second.is_none_or(scalar)
            || element(out, *list) && second == Some(*list))
            && rest
                .iter()
                .all(|a| matches!(*a, Arg::Data(t) if scalar(t) || element(t, *list))))
        .then_some(*list)
    }

    // Distinct element types prevent the two results from sharing a buffer.
    pub(super) fn pair_state(&self, id: usize) -> Option<[Ty; 2]> {
        let [Arg::Pair(a @ WORDS..=FLAGS, b @ WORDS..=FLAGS), rest @ ..] =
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

    fn borrows(&self, id: usize) -> bool {
        let Some((out, None)) = self.returns(id) else {
            return false;
        };
        scalar(out)
            || self
                .fields(out)
                .is_some_and(|fields| fields.iter().all(|f| scalar(f.1)))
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
    fn owners(&self, id: usize) -> u128 {
        let mut fresh = if self.pair_state(id).is_some() {
            3
        } else {
            u128::from(self.consumes(id).is_some())
        };
        let (mut shared, mut used, mut initial, mut loops) = (0, 0, 0, 0);
        let ssa = self.ssa.ssa();
        for (i, b) in ssa.blocks.iter().enumerate() {
            for &(v, inst) in &ssa.code[b.range()] {
                match inst {
                    Inst::Literal(a, b) if a == b => initial |= bit(v),
                    Inst::Host(Host::Copy, _) => initial |= bit(v),
                    Inst::Store(_, _, x) => shared |= bit(x),
                    Inst::Host(Host::Restore, _) => continue,
                    // ASCII validation returns one of its two inputs unchanged.
                    Inst::Host(Host::FromAscii, _) => {
                        inst.inputs(&ssa.operands, |x| shared |= bit(x))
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
                        fresh |= bit(v) | bit(v + 1)
                    }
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
        fresh & !shared
    }

    pub(super) fn updates(&mut self, id: usize) -> Option<()> {
        let owners = self.owners(id);
        let ssa = self.ssa.edit();
        let blocks = &mut ssa.blocks;
        let mut live = vec![0; blocks.len()];
        for i in (0..blocks.len()).rev() {
            let uses = |args| {
                ssa.operands[Args::range(args)]
                    .iter()
                    .fold(0, |b, &v| b | bit(v))
            };
            let mut needed = match blocks[i].end {
                Branch(_, a, b) => live[a.index()] | live[b.index()],
                Return(args) => uses(args),
                Jump(to, args) => {
                    let to = to.index();
                    let after = if to > i {
                        live[to]
                    } else {
                        // Everything defined before the loop
                        bit(blocks[to].params().next().unwrap()).wrapping_sub(1)
                    };
                    after | uses(args)
                }
            };
            let block = &mut blocks[i];
            let code = &mut ssa.code[block.range()];
            let mut kept = code.len();
            for j in (0..code.len()).rev() {
                let inst = code[j].1;
                if let Inst::Host(Host::Sublist, args) = inst
                    && owners & !needed & bit(ssa.operands[args.range()][0]) != 0
                {
                    code[j].1 = Inst::Host(Host::Trim, args);
                }
                if let Inst::Host(Host::Copy, args) = inst
                    && let v = ssa.operands[args.range()][0]
                    && owners & !needed & bit(v) != 0
                    && let Some((_, Inst::Call(_, dest) | Inst::Host(_, dest))) = code[kept..]
                        .iter()
                        .find(|(_, op)| !matches!(op, Inst::Host(Host::Copy, _)))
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
            live[i] = needed;
        }
        Some(())
    }
}
