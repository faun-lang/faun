//! Parameters and unpacked fields can have multiple uses. Every other
//! pointer goes straight to a constructor, a call, a join or the caller.

use super::Ssa;
use crate::ssa::{End, Inst, ix};

pub(super) fn insert(ssa: &mut Ssa, params: u64, pattern: Option<(u8, u8)>) {
    let params = u128::from(params);
    let children = pattern.map_or(0, |(mask, _)| u128::from(mask) << ssa.arity);
    let owned = params | children;
    let mut local = [0; 8];
    let mut spill;
    let live = if ssa.blocks.len() <= local.len() {
        &mut local[..]
    } else {
        spill = vec![0; ssa.blocks.len()];
        &mut spill[..]
    };
    for i in (0..ssa.blocks.len()).rev() {
        let range = ssa.range(i);
        let mut needed = match ssa.blocks[i].end {
            End::Branch(_, yes, no) => {
                let (yes, no) = (ix(yes), ix(no));
                release(ssa, yes, None, live[no] & !live[yes]);
                let null = u128::from(i == 0 && pattern.is_some());
                release(ssa, no, None, live[yes] & !live[no] & !null);
                live[yes] | live[no]
            }
            End::Return(v) => bit(v, owned),
            End::ReturnPair(..) => 0, // pair fields cannot own recursive values
            End::Pair(to, ..) if ix(to) > i => live[ix(to)],
            End::Jump(next, v) => {
                let mut needed = live[ix(next)];
                if consume(&mut needed, bit(v, owned)) {
                    ssa.insert(i, range.end, Inst::Retain(v));
                }
                needed
            }
            End::Pair(header, ..) | End::Triple(header, ..) => {
                // A fold cannot capture owners. Both edges into its header
                // carry the owners needed after the loop.
                let End::Branch(_, _, done) = ssa.blocks[ix(header)].end else {
                    unreachable!()
                };
                live[ix(done)]
            }
        };
        // A case starts the function. Its fields immediately follow the
        // parameters. Recycling transfers the node's references to them.
        let opened = match (pattern, ssa.blocks[0].end) {
            (Some((_, fields)), End::Branch(0, node, _)) if ix(node) == i => {
                range.start + usize::from(fields)
            }
            _ => usize::MAX,
        };
        for at in range.rev() {
            if at + 1 == opened {
                open(ssa, i, opened, children, &mut needed);
            }
            scan(ssa, i, at, owned, &mut needed);
        }
        live[i] = needed;
    }
    release(ssa, 0, None, params & !live[0]);
    ssa.apply();
}

fn open(ssa: &mut Ssa, block: usize, at: usize, children: u128, live: &mut u128) {
    release(ssa, block, Some(at), children & !*live);
    ssa.insert(block, at, Inst::Recycle(0));
    if consume(live, 1) {
        ssa.insert(block, at, Inst::Retain(0));
    }
    *live &= !children;
}

fn scan(ssa: &mut Ssa, block: usize, at: usize, owned: u128, live: &mut u128) {
    let (Inst::Alloc(run, _) | Inst::Call(_, run)) = ssa.all()[at].1 else {
        return;
    };
    for i in 0..ix(run.len()) {
        let v = ssa.operands(run)[i];
        if consume(live, bit(v, owned)) {
            ssa.insert(block, at, Inst::Retain(v));
        }
    }
}

const fn bit(value: u32, owned: u128) -> u128 {
    if value < 128 { (1 << value) & owned } else { 0 }
}

// The final use on each path takes the reference. Earlier uses need a copy.
const fn consume(live: &mut u128, mask: u128) -> bool {
    let shared = *live & mask != 0;
    *live |= mask;
    shared
}

fn release(ssa: &mut Ssa, block: usize, at: Option<usize>, mut dead: u128) {
    let at = at.unwrap_or(ssa.range(block).start);
    while dead != 0 {
        ssa.insert(block, at, Inst::Release(dead.trailing_zeros()));
        dead &= dead - 1;
    }
}
