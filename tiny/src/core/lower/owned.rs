//! Parameters and unpacked fields can have multiple uses. Every other
//! pointer goes straight to a constructor, a call, a join or the caller.

use super::{End, Inst, Ssa, id, wide};

type Edits = Vec<(usize, Inst)>;

#[derive(Clone, Copy, Default)]
struct Plan {
    live: u128,
    dead: u128,
    start: usize,
}

pub(super) fn insert(ssa: &mut Ssa, params: u64, pattern: Option<(u8, u8)>) {
    let params = u128::from(params);
    let children = pattern.map_or(0, |(mask, _)| u128::from(mask) << ssa.arity);
    let owned = params | children;
    let mut local = [Plan::default(); 8];
    let mut spill;
    let plan = if ssa.blocks.len() <= local.len() {
        &mut local[..]
    } else {
        spill = vec![Plan::default(); ssa.blocks.len()];
        &mut spill[..]
    };
    let edits = &mut ssa.edits;
    for (i, block) in ssa.blocks.iter().enumerate().rev() {
        plan[i].start = edits.len();
        let mut needed = match block.end {
            End::Branch(_, yes, no) => {
                let (a, b) = (plan[yes].live, plan[no].live);
                let null = u128::from(i == 0 && pattern.is_some());
                plan[yes].dead = b & !a;
                plan[no].dead = a & !b & !null;
                a | b
            }
            End::Return(v) => bit(v, owned),
            End::ReturnPair(..) => 0, // pair fields cannot own recursive values
            End::Pair(to, ..) if to > i => plan[to].live,
            End::Jump(next, v) => {
                let mut needed = plan[next].live;
                consume(edits, wide(block.code.end), &mut needed, owned, &[v]);
                needed
            }
            End::Pair(header, ..) | End::Triple(header, ..) => {
                // A fold cannot capture owners. Both edges into its header
                // carry the owners needed after the loop.
                let End::Branch(_, _, done) = ssa.blocks[header].end else {
                    unreachable!()
                };
                plan[done].live
            }
        };
        for j in block.range().rev() {
            match &ssa.code[j].1 {
                Inst::Alloc(args, _) | Inst::Call(_, args) => {
                    consume(edits, j, &mut needed, owned, args.get(&ssa.operands))
                }
                Inst::Recycle(base) => {
                    // Recycling transfers the node's references to its fields.
                    release(edits, j + 1, children & !needed);
                    consume(edits, j, &mut needed, owned, &[*base]);
                    needed &= !children;
                }
                _ => (),
            }
        }
        plan[i].live = needed;
    }
    plan[0].dead = params & !plan[0].live;
    // Rebuild changed blocks once. Walking the edits backwards restores source order.
    for (block, p) in ssa.blocks.iter_mut().zip(plan) {
        if p.dead == 0 && p.start == edits.len() {
            continue;
        }
        let first = ssa.code.len();
        release(edits, wide(block.code.start), p.dead);
        let mut from = wide(block.code.start);
        while edits.len() > p.start {
            let (at, inst) = edits.pop().unwrap();
            ssa.code.extend_from_within(from..at);
            ssa.code.push((usize::MAX, inst));
            from = at;
        }
        ssa.code.extend_from_within(from..wide(block.code.end));
        block.code = id(first)..id(ssa.code.len());
    }
}

const fn bit(value: usize, owned: u128) -> u128 {
    if value < 128 { (1 << value) & owned } else { 0 }
}

// The final use on each path takes the reference. Earlier uses need a copy.
fn consume(edits: &mut Edits, at: usize, live: &mut u128, owned: u128, args: &[usize]) {
    let first = edits.len();
    for &value in args {
        let mask = bit(value, owned);
        if *live & mask != 0 {
            edits.push((at, Inst::Retain(value)));
        }
        *live |= mask;
    }
    edits[first..].reverse();
}

fn release(edits: &mut Edits, at: usize, mut dead: u128) {
    while dead != 0 {
        let value = usize::try_from(dead.trailing_zeros()).unwrap();
        edits.push((at, Inst::Release(value)));
        dead &= dead - 1;
    }
}
