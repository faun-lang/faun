// A list transformer takes ownership of its input. Other functions borrow it.
// Copy by default, then remove the copy on a proven final use.
use super::{Arg, Front, Type, loops::RESTORE};
use crate::check::{BOOL, F64, INT, LONGS, NAT, Ty, U32, U64, WORDS};
use crate::{
    End::{Branch, Jump, Pair, Return, ReturnPair, Triple},
    Inst,
    native::{ARG_NAT, COUNT, GET},
};

const COPY: usize = ARG_NAT + 23;

// Higher values keep their copy. A loop back edge borrows every capture.
const fn bit(v: usize) -> u128 {
    if v < 128 { 1 << v } else { 0 }
}

impl Front<'_, '_> {
    fn returns(&self, id: usize) -> Option<(Ty, Option<Ty>)> {
        let (file, d) = self.definition(self.instances[id].def);
        match file.signature(d)?.result {
            Type::Data(t) => Some((t.into(), None)),
            Type::Pair(a, b) => Some((a.into(), Some(b.into()))),
            _ => None,
        }
    }
    pub(super) fn consumes(&self, id: usize) -> bool {
        let args = &self.args[self.instances[id].args()];
        let [Arg::Data(WORDS..=LONGS), rest @ ..] = args else {
            return false;
        };
        rest.iter()
            .all(|a| matches!(a, Arg::Data(INT | NAT | U32 | U64 | F64 | BOOL)))
            && matches!(
                self.returns(id),
                Some((
                    WORDS..=LONGS,
                    None | Some(INT | NAT | U32 | U64 | BOOL | F64)
                ))
            )
    }
    pub(super) fn copy_list(&mut self, v: usize) -> usize {
        self.ssa.copies = true;
        self.ssa.call(COPY, &[v], self.ssa.types[v])
    }
    // Keep the proof local. A pointer escaping to another aggregate, call
    // or join can have a hidden alias even after its own last visible use.
    fn owners(&self, id: usize) -> u128 {
        let mut fresh = u128::from(self.consumes(id));
        let (mut shared, mut used, mut initial, mut loops) = (0, 0, 0, 0);
        for (i, b) in self.ssa.blocks.iter().enumerate() {
            for (v, inst) in &self.ssa.code[b.range()] {
                match inst {
                    Inst::Literal(a, b) if a == b => initial |= bit(*v),
                    Inst::Call(COPY, _) => initial |= bit(*v),
                    Inst::Store(_, _, x) => shared |= bit(crate::wide(*x)),
                    Inst::Call(RESTORE, _) => continue,
                    // ASCII validation returns one of its two inputs unchanged.
                    Inst::Call(crate::native::FROM_ASCII, _) => {
                        inst.inputs(&self.ssa.operands, |x| shared |= bit(x));
                    }
                    Inst::Call(f, _) if *f >= ARG_NAT || self.consumes(*f) => fresh |= bit(*v),
                    Inst::Call(f, _)
                        if !matches!(
                            self.returns(*f),
                            Some((INT | NAT | U32 | U64 | BOOL | F64, None))
                        ) =>
                    {
                        inst.inputs(&self.ssa.operands, |x| shared |= bit(x));
                    }
                    _ => (),
                }
                inst.inputs(&self.ssa.operands, |x| used |= bit(x));
            }
            let (to, values) = match b.end {
                Jump(to, x) => (to, [x, usize::MAX, usize::MAX]),
                Pair(to, x, y) => (to, [x, y, usize::MAX]),
                Triple(to, x, y, z) => (to, [x, y, z]),
                _ => continue,
            };
            let target = &self.ssa.blocks[to];
            if target.code.is_empty() && matches!(target.end, Return(_) | ReturnPair(..)) {
                continue;
            }
            let base = target.param.unwrap();
            for (offset, v) in values.into_iter().enumerate() {
                // An empty or privately copied loop slot can take ownership of a new
                // list produced in the body and handed only to this slot.
                if i < to && initial & bit(v) != 0 {
                    loops |= bit(base + offset);
                } else if i > to
                    && v > base
                    && fresh & !used & bit(v) != 0
                    && values.iter().filter(|&&x| x == v).count() == 1
                {
                    fresh |= loops & bit(base + offset);
                }
                shared |= bit(v);
                used |= bit(v);
            }
        }
        fresh & !shared
    }

    pub(super) fn updates(&mut self, id: usize) -> Option<()> {
        let flags = std::mem::take(&mut self.flags);
        let owners = if self.ssa.copies { self.owners(id) } else { 0 };
        let blocks = &mut self.ssa.blocks;
        let mut live = vec![0; blocks.len()];
        for i in (0..blocks.len()).rev() {
            let edge = |to: usize| {
                if to > i {
                    live[to]
                } else {
                    bit(blocks[to].param.unwrap()).wrapping_sub(1)
                }
            };
            let mut needed = match blocks[i].end {
                Branch(_, a, b) => live[a] | live[b],
                Return(x) => bit(x),
                ReturnPair(x, y) => bit(x) | bit(y),
                Jump(to, x) if live[to] & bit(x) & flags != 0 => {
                    return self.types.fail("shared list at branch join");
                }
                Pair(..) | Triple(..) if flags != 0 => {
                    return self.types.fail("shared list at branch join");
                }
                Jump(to, x) => edge(to) | bit(x),
                Pair(to, x, y) => edge(to) | bit(x) | bit(y),
                Triple(to, x, y, z) => edge(to) | bit(x) | bit(y) | bit(z),
            };
            let block = &mut blocks[i];
            let code = &mut self.ssa.code[block.range()];
            let mut kept = code.len();
            for j in (0..code.len()).rev() {
                let inst = &code[j].1;
                if let Inst::Call(COPY, args) = inst
                    && owners & !needed & bit(self.ssa.operands[args.first()]) != 0
                    && let Some((_, Inst::Call(_, dest))) = code.get(kept)
                    && dest.get(&self.ssa.operands).first() == Some(&code[j].0)
                {
                    let v = self.ssa.operands[args.first()];
                    self.ssa.operands[dest.first()] = v;
                    needed |= bit(v);
                    continue;
                }
                let takes = matches!(inst, Inst::Call(f, _) if !matches!(*f, GET | COUNT));
                let mut conflict = false;
                inst.inputs(&self.ssa.operands, |x| {
                    conflict |= takes && flags & needed & bit(x) != 0;
                    needed |= bit(x);
                });
                if conflict {
                    return self.types.fail("list used after ownership transfer");
                }
                kept -= 1;
                code.swap(j, kept);
            }
            block.code.start += u32::try_from(kept).unwrap();
            live[i] = needed;
        }
        Some(())
    }
}
