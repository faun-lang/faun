//! Parameters and unpacked fields can have multiple uses. Every other
//! pointer goes straight to a constructor, a call, a join or the caller.

use super::{End, Inst, Ssa};

type Code = Vec<(usize, Inst)>;

pub(super) fn insert(ssa: &mut Ssa, params: u64, pattern: Option<(u8, u8)>) {
    let params = u128::from(params);
    let children = unpack(ssa, pattern);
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
        let mut needed = match ssa.blocks[i].end {
            End::Branch(_, yes, no) => {
                release(&mut ssa.blocks[yes].code, 0, live[no] & !live[yes]);
                let null = u128::from(i == 0 && pattern.is_some());
                release(&mut ssa.blocks[no].code, 0, live[yes] & !live[no] & !null);
                live[yes] | live[no]
            }
            End::Return(v) => bit(v, owned),
            End::ReturnPair(..) => 0, // pair fields cannot own recursive values
            End::Pair(to, ..) if to > i => live[to],
            End::Jump(next, v) => {
                let mut needed = live[next];
                let code = &mut ssa.blocks[i].code;
                code.extend(consume(&mut needed, owned, &[v]));
                needed
            }
            End::Pair(header, ..) | End::Triple(header, ..) => {
                // A fold cannot capture owners. Both edges into its header
                // carry the owners needed after the loop.
                let End::Branch(_, _, done) = ssa.blocks[header].end else {
                    unreachable!()
                };
                live[done]
            }
        };
        scan(
            &mut ssa.blocks[i].code,
            &ssa.operands,
            owned,
            children,
            &mut needed,
        );
        live[i] = needed;
    }
    release(&mut ssa.blocks[0].code, 0, params & !live[0]);
}

// A case starts the function. Its fields immediately follow the parameters.
fn unpack(ssa: &mut Ssa, pattern: Option<(u8, u8)>) -> u128 {
    let Some((mask, fields)) = pattern else {
        return 0;
    };
    let End::Branch(0, node, _) = ssa.blocks[0].end else {
        unreachable!()
    };
    ssa.blocks[node]
        .code
        .insert(usize::from(fields), (usize::MAX, Inst::Recycle(0)));
    u128::from(mask) << ssa.arity
}

fn scan(code: &mut Code, operands: &[usize], owned: u128, children: u128, live: &mut u128) {
    for i in (0..code.len()).rev() {
        let retain = match &code[i].1 {
            Inst::Alloc(args, _) | Inst::Call(_, args) => consume(live, owned, args.get(operands)),
            Inst::Recycle(base) => {
                let retain = consume(live, owned, &[*base]);
                // Recycling transfers the node's references to its fields.
                release(code, i + 1, children & !*live);
                *live &= !children;
                retain
            }
            _ => continue,
        };
        if !retain.is_empty() {
            code.splice(i..i, retain);
        }
    }
}

const fn bit(value: usize, owned: u128) -> u128 {
    if value < 128 { (1 << value) & owned } else { 0 }
}

// The final use on each path takes the reference. Earlier uses need a copy.
fn consume(live: &mut u128, owned: u128, args: &[usize]) -> Code {
    let mut retain = Vec::new();
    for &value in args {
        let mask = bit(value, owned);
        if *live & mask != 0 {
            retain.push((usize::MAX, Inst::Retain(value)));
        }
        *live |= mask;
    }
    retain
}

fn release(code: &mut Code, at: usize, mut dead: u128) {
    while dead != 0 {
        let value = usize::try_from(dead.trailing_zeros()).unwrap();
        code.insert(at, (usize::MAX, Inst::Release(value)));
        dead &= dead - 1;
    }
}
