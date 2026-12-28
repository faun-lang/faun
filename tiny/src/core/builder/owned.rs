//! Parameters and unpacked fields can have multiple uses. Every other
//! pointer goes straight to a constructor, a call, a join or the caller.

#![expect(
    clippy::too_many_lines,
    reason = "functions here predate the limits and are still to split"
)]

use super::{End, Inst, Ssa, Val, narrow, wide};

pub(super) type Edits = Vec<(usize, Inst)>;

#[derive(Clone, Copy, Default)]
struct Plan {
    live: u128,
    dead: u128,
    start: usize,
}

pub(super) fn insert(ssa: &mut Ssa, edits: &mut Edits, params: u64, pattern: Option<(u8, u8)>) {
    let params = u128::from(params);
    let children = pattern.map_or(0, |(mask, _)| u128::from(mask) << ssa.arity());
    let owned = params | children;
    let mut local = [Plan::default(); 8];
    let mut spill;
    let plan = if ssa.blocks.len() <= local.len() {
        &mut local[..]
    } else {
        spill = vec![Plan::default(); ssa.blocks.len()];
        &mut spill[..]
    };
    for (i, block) in ssa.blocks.iter().enumerate().rev() {
        plan[i].start = edits.len();
        let mut needed = match block.end {
            End::Branch(_, yes, no) => {
                let (a, b) = (plan[yes.index()].live, plan[no.index()].live);
                let null = u128::from(i == 0 && pattern.is_some());
                plan[yes.index()].dead = b & !a;
                plan[no.index()].dead = a & !b & !null;
                a | b
            }
            // The fields of a pair cannot own recursive values.
            End::Return(args) => ssa.args(args).iter().fold(0, |b, &v| b | bit(v, owned)),
            End::Jump(to, args) if to.index() > i => {
                let mut needed = plan[to.index()].live;
                consume(
                    edits,
                    wide(block.code.end),
                    &mut needed,
                    owned,
                    ssa.args(args),
                );
                needed
            }
            // A fold cannot capture owners. The edge back to its header
            // carries the owners needed after the loop.
            End::Jump(header, _) => match ssa.blocks[header.index()].end {
                End::Branch(_, _, done) => plan[done.index()].live,
                _ => unreachable!(),
            },
        };
        for j in block.range().rev() {
            match ssa.code[j].1 {
                Inst::Alloc(args, _) | Inst::Call(_, args) | Inst::Host(_, args) => {
                    consume(edits, j, &mut needed, owned, ssa.args(args));
                }
                Inst::Recycle(base) => {
                    // Recycling transfers the node's references to its fields.
                    release(edits, j + 1, children & !needed);
                    consume(edits, j, &mut needed, owned, &[base]);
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
            ssa.code.push((Val::NONE, inst));
            from = at;
        }
        ssa.code.extend_from_within(from..wide(block.code.end));
        block.code = narrow(first)..narrow(ssa.code.len());
    }
}

fn bit(value: Val, owned: u128) -> u128 {
    let value = value.index();
    if value < 128 { (1 << value) & owned } else { 0 }
}

// The final use on each path takes the reference. Earlier uses need a copy.
fn consume(edits: &mut Edits, at: usize, live: &mut u128, owned: u128, args: &[Val]) {
    for &value in args {
        let mask = bit(value, owned);
        if *live & mask != 0 {
            edits.push((at, Inst::Retain(value)));
        }
        *live |= mask;
    }
}

fn release(edits: &mut Edits, at: usize, mut dead: u128) {
    while dead != 0 {
        let value = Val::new(wide(dead.trailing_zeros()));
        edits.push((at, Inst::Release(value)));
        dead &= dead - 1;
    }
}
