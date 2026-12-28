//! Read a value from the record that contains it.
//!
//! After `next = {clauses, *solver}`, code that uses `clauses` again reads
//! `next.clauses`. The value then has one owner while `next` is unused.

use super::Layouts;
use crate::ssa::{Block, BlockId, End, Inst, Ssa, Val, narrow, wide};

/// Find the dominators, which only depend on the jumps to later blocks.
fn dominators(blocks: &[Block]) -> Vec<usize> {
    let mut known: Vec<Option<usize>> = vec![None; blocks.len()];
    for (i, block) in blocks.iter().enumerate() {
        let next = match block.end {
            End::Return(_) => [None; 2],
            End::Jump(to, _) => [Some(to), None],
            End::Branch(_, yes, no) => [Some(yes), Some(no)],
        };
        for to in next.into_iter().flatten().map(BlockId::index) {
            if to > i {
                let (mut a, mut b) = (i, known[to].unwrap_or(i));
                while a != b {
                    let last = if a > b { &mut a } else { &mut b };
                    *last = known[*last].unwrap_or(0);
                }
                known[to] = Some(a);
            }
        }
    }
    known.into_iter().map(Option::unwrap_or_default).collect()
}

struct Field {
    source: Val,
    read: Val,
    block: usize,
    at: usize,
    inst: Inst,
    used: bool,
}

pub(super) fn read(ssa: &mut Ssa, layouts: &Layouts) {
    let mut parents = None;
    let mut fields = vec![];
    for (i, b) in ssa.blocks.iter().enumerate() {
        let mut rename = |x, fields: &mut [Field]| {
            for f in fields.iter_mut().rev().filter(|f| f.source == x) {
                let mut block = i;
                while block > f.block {
                    block = parents.get_or_insert_with(|| dominators(&ssa.blocks))[block];
                }
                if block == f.block {
                    f.used = true;
                    return f.read;
                }
            }
            x
        };
        for j in b.range() {
            let previous = fields.len();
            remember(ssa, layouts, i, j, &mut fields);
            if previous == 0 {
                continue;
            }
            let mut input = |x| rename(x, &mut fields[..previous]);
            let inst = &mut ssa.code[j].1;
            if let Some(args) = inst.args() {
                for x in &mut ssa.operands[args.range()] {
                    *x = input(*x);
                }
            } else {
                inst.rename(input);
            }
        }
        if let End::Jump(_, args) | End::Return(args) = b.end {
            for x in &mut ssa.operands[args.range()] {
                *x = rename(*x, &mut fields);
            }
        }
    }
    write(ssa, &fields);
}

fn remember(ssa: &Ssa, layouts: &Layouts, block: usize, at: usize, fields: &mut Vec<Field>) {
    let (record, Inst::Record(args, mask)) = ssa.code[at] else {
        return;
    };
    let mask = ssa.literals[wide(mask)];
    for (n, slot) in args.pointers(mask).enumerate() {
        let source = ssa.args(args)[slot];
        if source != Val::NONE && layouts.of(ssa.repr[source.index()].ty()).is_some() {
            fields.push(Field {
                source,
                read: record + (n + 1),
                block,
                at: at + 1,
                inst: Inst::Field(record, narrow(slot)),
                used: false,
            });
        }
    }
}

fn write(ssa: &mut Ssa, fields: &[Field]) {
    if !fields.iter().any(|f| f.used) {
        return;
    }
    let mut edits = vec![];
    let mut starts = vec![0; ssa.blocks.len()];
    let mut used = fields.iter().rev().filter(|f| f.used).peekable();
    for (i, start) in starts.iter_mut().enumerate().rev() {
        *start = edits.len();
        while let Some(f) = used.next_if(|f| f.block == i) {
            ssa.repr[f.read.index()] = ssa.repr[f.source.index()];
            edits.push((f.at, (f.read, f.inst)));
        }
    }
    super::rebuild(ssa, &starts, &mut edits);
}
