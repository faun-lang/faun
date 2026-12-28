//! Read a value from the record that contains it.
//!
//! After `next = {clauses, *solver}`, code that uses `clauses` again reads
//! `next.clauses`. The value then has one owner while `next` is unused.

use super::Layouts;
use crate::ssa::{Args, BlockId, End, Inst, Ssa, Val, narrow, wide};

/// A field of a record that contains a value.
struct Field {
    value: Val,
    record: Val,
    index: u32,
    /// The block and the position of the record.
    block: usize,
    at: usize,
    /// The value of the field, if a later use needs it.
    read: Option<Val>,
}

struct Fields<'s> {
    ssa: &'s mut Ssa,
    /// The last block that every path to each block goes through.
    dominators: Vec<usize>,
    known: Vec<Field>,
}

pub(super) fn read(ssa: &mut Ssa, layouts: &Layouts) {
    let record = |c: &(Val, Inst)| matches!(c.1, Inst::Record(..));
    let mut blocks = ssa.blocks.iter();
    if !blocks.any(|b| ssa.code[b.range()].iter().any(record)) {
        return;
    }
    let mut fields = Fields {
        dominators: dominators(ssa),
        ssa,
        known: vec![],
    };
    for i in 0..fields.ssa.blocks.len() {
        fields.block(i, layouts);
    }
    fields.write();
}

/// Find the dominators, which only depend on the jumps to later blocks.
fn dominators(ssa: &Ssa) -> Vec<usize> {
    let mut known: Vec<Option<usize>> = vec![None; ssa.blocks.len()];
    for (i, block) in ssa.blocks.iter().enumerate() {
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

impl Fields<'_> {
    fn block(&mut self, i: usize, layouts: &Layouts) {
        for j in self.ssa.blocks[i].range() {
            let (record, mut inst) = self.ssa.code[j];
            if self.known.is_empty() && !matches!(inst, Inst::Record(..)) {
                continue;
            }
            let args = inst.args().map(|args| *args);
            if let Some(args) = args {
                let values = self.ssa.args(args).to_vec();
                *inst.args().unwrap() = self.arguments(i, args);
                if let Inst::Record(..) = inst {
                    for (index, value) in values.into_iter().enumerate() {
                        if value != Val::NONE
                            && layouts.of(self.ssa.repr[value.index()].ty()).is_some()
                        {
                            self.known.push(Field {
                                value,
                                record,
                                index: narrow(index),
                                block: i,
                                at: j,
                                read: None,
                            });
                        }
                    }
                }
            } else {
                inst.rename(|x| self.value(i, x));
            }
            self.ssa.code[j].1 = inst;
        }
        let end = match self.ssa.blocks[i].end {
            End::Jump(to, args) => End::Jump(to, self.arguments(i, args)),
            End::Return(args) => End::Return(self.arguments(i, args)),
            end @ End::Branch(..) => end,
        };
        self.ssa.blocks[i].end = end;
    }

    fn arguments(&mut self, block: usize, args: Args) -> Args {
        if self.known.is_empty() {
            return args;
        }
        let old = self.ssa.args(args).to_vec();
        let new: Vec<_> = old.iter().map(|&x| self.value(block, x)).collect();
        if old == new {
            args
        } else {
            self.ssa.arguments(new)
        }
    }

    /// What to use for a value in a block.
    fn value(&mut self, block: usize, x: Val) -> Val {
        let dominators = &self.dominators;
        let reaches = |from: usize| {
            let mut i = block;
            while i > from {
                i = dominators[i];
            }
            i == from
        };
        let mut known = self.known.iter_mut().rev();
        let Some(field) = known.find(|f| f.value == x && reaches(f.block)) else {
            return x;
        };
        let ssa = &mut *self.ssa;
        *field.read.get_or_insert_with(|| {
            ssa.repr.push(ssa.repr[x.index()]);
            Val::new(ssa.repr.len() - 1)
        })
    }

    /// Add the reads, and number the values in the order of the code again.
    fn write(&mut self) {
        if self.known.iter().all(|f| f.read.is_none()) {
            return;
        }
        let ssa = &mut *self.ssa;
        let old = std::mem::take(&mut ssa.code);
        let mut order = vec![];
        let mut known = self.known.iter().peekable();
        for block in &mut ssa.blocks {
            let params = narrow(order.len());
            order.extend(block.params());
            block.params = params..narrow(order.len());
            let first = narrow(ssa.code.len());
            for j in block.range() {
                ssa.code.push(old[j]);
                while let Some(f) = known.next_if(|f| f.at == j) {
                    let read = f.read.map(|v| (v, Inst::Field(f.record, f.index)));
                    ssa.code.extend(read);
                }
            }
            block.code = first..narrow(ssa.code.len());
            let code = ssa.code[wide(first)..].iter().map(|c| c.0);
            order.extend(code.filter(|&v| v != Val::NONE));
        }
        self.number(&order);
    }

    fn number(&mut self, order: &[Val]) {
        let ssa = &mut *self.ssa;
        let mut names = vec![Val::NONE; ssa.repr.len()];
        for (i, v) in order.iter().enumerate() {
            names[v.index()] = Val::new(i);
        }
        let name = |v: Val| names.get(v.index()).copied().unwrap_or(v);
        ssa.repr = order.iter().map(|v| ssa.repr[v.index()]).collect();
        ssa.operands.iter_mut().for_each(|v| *v = name(*v));
        for (v, inst) in &mut ssa.code {
            *v = name(*v);
            inst.rename(name);
        }
        for block in &mut ssa.blocks {
            if let End::Branch(test, ..) = &mut block.end {
                *test = name(*test);
            }
        }
    }
}
