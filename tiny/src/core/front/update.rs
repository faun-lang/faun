// A list transformer takes ownership of its input. Other functions borrow it.
// Copy by default, then remove the copy on a proven final use.
use super::{Arg, Front, Type};
use crate::check::{BOOL, F64, INT, LONGS, NAT, Ty, U32, U64, WORDS};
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
    pub(super) fn copy_list(&mut self, v: Val, t: Ty) -> Val {
        self.ssa.copies = true;
        self.ssa.host(Host::Copy, &[v], t)
    }
    // Keep the proof local. A pointer escaping to another aggregate, call
    // or join can have a hidden alias even after its own last visible use.
    fn owners(&self, id: usize) -> u128 {
        let mut fresh = u128::from(self.consumes(id));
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
                        inst.inputs(&ssa.operands, |x| shared |= bit(x));
                    }
                    Inst::Host(..) => fresh |= bit(v),
                    Inst::Call(f, _) if self.consumes(f.index()) => fresh |= bit(v),
                    Inst::Call(f, _)
                        if !matches!(
                            self.returns(f.index()),
                            Some((INT | NAT | U32 | U64 | BOOL | F64, None))
                        ) =>
                    {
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
        let flags = std::mem::take(&mut self.flags);
        let owners = if self.ssa.copies { self.owners(id) } else { 0 };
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
                    if flags != 0 && (args.len() > 1 || live[to] & uses(args) & flags != 0) {
                        return self.types.fail("shared list at branch join");
                    }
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
                if let Inst::Host(Host::Copy, args) = inst
                    && let v = ssa.operands[args.range()][0]
                    && owners & !needed & bit(v) != 0
                    && let Some((_, Inst::Call(_, dest) | Inst::Host(_, dest))) = code.get(kept)
                    && let Some(first) = ssa.operands[dest.range()].first_mut()
                    && *first == code[j].0
                {
                    *first = v;
                    needed |= bit(v);
                    continue;
                }
                let takes = match inst {
                    Inst::Call(..) => true,
                    Inst::Host(f, _) => !matches!(f, Host::Get | Host::Count),
                    _ => false,
                };
                let mut conflict = false;
                inst.inputs(&ssa.operands, |x| {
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
