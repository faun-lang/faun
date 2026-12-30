//! When the only reader of a tree folds it, build the answer at each
//! constructor. Recursive calls then return the answers for the children.
use super::{Body, Functions, LARGE, Writer};
use crate::check::{BOOL, END_RECORD, INT, NUM, RECORD};
use crate::ssa::{Bin, End, FunId, Inst, Repr, Ssa, Val, narrow, wide};

/// Positions in the shared arrays of a tree and the call that makes it.
pub(super) struct Site {
    value: usize,
    call: usize,
}

impl Functions {
    /// The reader must follow the builder immediately and be its only use.
    pub(super) fn site(&mut self, f: &Ssa, i: usize, uses: &mut Vec<u8>) {
        let tree = f.code[i].0;
        let (v, Inst::Call(_, args)) = f.code[i + 1] else {
            return;
        };
        if f.args(args) != [tree] || !f.repr.get(v.index()).is_some_and(|r| r.exact()) {
            return;
        }
        if uses.is_empty() {
            uses.resize(f.repr.len(), 0);
            f.inputs(0, f.blocks.len() - 1, |x| {
                let n = &mut uses[x.index()];
                *n = n.saturating_add(1);
            });
        }
        if uses[tree.index()] == 1 {
            self.trees.push(Site {
                value: self.all.all.repr.len() + tree.index(),
                call: self.all.all.code.len() + i,
            });
        }
    }

    /// Visit only the candidate pairs saved while counting calls.
    pub(super) fn fuse(&mut self) {
        let mut workers = rustc_hash::FxHashMap::default();
        for Site { value, call } in std::mem::take(&mut self.trees) {
            let code = &self.all.all.code;
            let (Inst::Call(build, args), Inst::Call(fold, _)) = (code[call].1, code[call + 1].1)
            else {
                unreachable!()
            };
            if !self.table[build.index()].recursive || !self.table[fold.index()].recursive {
                continue;
            }
            let worker = workers
                .entry((build, fold))
                .or_insert_with(|| self.worker(build, fold));
            if let Some(id) = *worker {
                let all = &mut self.all.all;
                all.repr[value] = Repr::NUMERAL;
                all.code[call].1 = Inst::Num(0);
                all.code[call + 1].1 = Inst::Call(id, args);
            }
        }
    }

    fn worker(&mut self, build: FunId, fold: FunId) -> Option<FunId> {
        let body = |id: FunId| self.all.get(wide(self.table[id.index()].body));
        let (make, read) = (body(build), body(fold));
        let tree = make.result()?;
        if !matches!(tree.ty(), RECORD..=END_RECORD)
            || read.arity() != 1
            || read.repr[0].owned() != tree
            || !read.result()?.exact()
            || make.code.len() + read.code.len() > LARGE
            || make.repr[..make.arity()].iter().any(|r| r.is_record())
            || make
                .repr
                .iter()
                .chain(read.repr)
                .any(|r| r.owned() != tree && !matches!(r.ty(), INT..=NUM | BOOL))
            || self.table[build.index()].framed
            || self.table[fold.index()].framed
        {
            return None;
        }
        let id = FunId::new(self.table.len());
        let mut writer = Writer::default();
        writer.build(id, build, make, fold, read)?;
        self.add(id.index(), &writer.ssa);
        // Fused callers keep the builder's arguments.
        self.table[id.index()].large |= self.table[build.index()].large;
        Some(id)
    }
}

impl Body<'_> {
    /// Each recursive call has to read a child of the root.
    fn child(self, x: Val) -> Option<u64> {
        if !self.repr[x.index()].is_record() {
            return None;
        }
        self.code.iter().find_map(|&(v, inst)| match inst {
            Inst::Field(p, i) if v == x && p.index() == 0 => 1u64.checked_shl(i),
            _ => None,
        })
    }

    fn result(self) -> Option<Repr> {
        let End::Return(args) = self.blocks.last()?.end else {
            return None;
        };
        let &[v] = self.args(args) else { return None };
        Some(self.repr[v.index()].owned())
    }
}

impl Writer {
    fn build(
        &mut self,
        id: FunId,
        build: FunId,
        f: Body<'_>,
        fold: FunId,
        read: Body<'_>,
    ) -> Option<()> {
        let tree = f.result()?;
        let result = read.result()?;
        let ty = |x: Val| f.repr[x.index()];
        let output = |x: Val| if ty(x).owned() == tree { result } else { ty(x) };
        self.names.resize(f.repr.len(), Val::NONE);
        for block in f.blocks {
            let first = self.start(block.params().map(output));
            for (i, p) in block.params().enumerate() {
                self.names[p.index()] = first + i;
            }
            self.nodes(id, build, f, fold, read, &f.code[block.range()])?;
            let end = match block.end {
                End::Jump(to, args) => End::Jump(to, self.renamed(f, 0, args)),
                End::Branch(v, a, b) => End::Branch(self.names[v.index()], a, b),
                End::Return(args) => End::Return(self.renamed(f, 0, args)),
            };
            self.end(end, !block.code.is_empty());
        }
        self.close();
        (self.ssa.code.len() <= LARGE).then_some(())
    }

    fn nodes(
        &mut self,
        id: FunId,
        build: FunId,
        f: Body<'_>,
        fold: FunId,
        read: Body<'_>,
        code: &[(Val, Inst)],
    ) -> Option<()> {
        let ty = |x: Val| f.repr[x.index()];
        let tree = f.result()?;
        let result = read.result()?;
        for &(v, inst) in code {
            f.repr.get(v.index())?;
            (self.ssa.code.len() <= LARGE).then_some(())?;
            let name = |x: Val| self.names[x.index()];
            let value = match inst {
                Inst::Num(_) if !ty(v).is_record() => self.pure(inst, ty(v)),
                Inst::Binary(op, a, b) if !ty(a).is_record() && !ty(b).is_record() => {
                    self.pure(Inst::Binary(op, name(a), name(b)), ty(v))
                }
                Inst::Call(to, args) if to == build && ty(v).owned() == tree => {
                    let args = self.renamed(f, 0, args);
                    self.pure(Inst::Call(id, args), result)
                }
                Inst::Literal(i, j) if ty(v).owned() == tree && j == i + 1 => {
                    let tag = self.pure(Inst::Num(f.literals[wide(i)]), Repr::NUMERAL);
                    self.fold(fold, read, &[tag], 0)?
                }
                Inst::Record(args) if ty(v).owned() == tree => {
                    let fields = f.args(args).iter().copied().map(name).collect::<Vec<_>>();
                    let mut children = 0;
                    for (i, &x) in f.args(args).iter().enumerate() {
                        if ty(x).is_record() {
                            children |= 1u64.checked_shl(narrow(i))?;
                        }
                    }
                    self.fold(fold, read, &fields, children)?
                }
                _ => return None,
            };
            self.names[v.index()] = value;
        }
        Some(())
    }

    /// Follow the fold's tag tests. A recursive read of a field already
    /// has its answer, since the builder computed it when it made the field.
    fn fold(&mut self, fold: FunId, f: Body<'_>, fields: &[Val], mut children: u64) -> Option<Val> {
        let mut values = vec![Val::NONE; f.repr.len()];
        let mut at = 0;
        loop {
            for &(v, inst) in &f.code[f.blocks[at].range()] {
                let ty = *f.repr.get(v.index())?;
                let value = |x: Val| values[x.index()];
                values[v.index()] = match inst {
                    Inst::Field(p, i) if p.index() == 0 => *fields.get(wide(i))?,
                    Inst::Num(_) => self.pure(inst, ty),
                    Inst::Call(to, args) if to == fold => {
                        let &[x] = f.args(args) else { return None };
                        children &= !f.child(x)?;
                        value(x)
                    }
                    Inst::Binary(op @ (Bin::Eq | Bin::Add | Bin::Sub | Bin::Mul), a, b)
                        if !f.repr[a.index()].is_record() && !f.repr[b.index()].is_record() =>
                    {
                        self.pure(Inst::Binary(op, value(a), value(b)), ty)
                    }
                    _ => return None,
                };
            }
            let next = match f.blocks[at].end {
                End::Branch(v, a, b) => match self.number(values[v.index()])? {
                    0 => b,
                    _ => a,
                },
                End::Jump(to, args) => {
                    for (p, x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        values[p.index()] = values[x.index()];
                    }
                    to
                }
                End::Return(args) => {
                    return (children == 0).then_some(values[f.args(args)[0].index()]);
                }
            };
            (next.index() > at).then_some(())?;
            at = next.index();
        }
    }

    fn number(&self, v: Val) -> Option<i64> {
        self.ssa
            .code
            .iter()
            .rev()
            .find_map(|&(x, inst)| match inst {
                Inst::Num(n) if x == v => Some(n),
                _ => None,
            })
    }

    /// Share equal subtrees within a block. All the operations here are pure.
    fn pure(&mut self, mut inst: Inst, ty: Repr) -> Val {
        if let Inst::Binary(Bin::Eq, a, b) = inst
            && let (Some(a), Some(b)) = (self.number(a), self.number(b))
        {
            inst = Inst::Num(i64::from(a == b));
        }
        let first = self.ssa.blocks.last().unwrap().range().start;
        for &(v, other) in &self.ssa.code[first..] {
            let same = match (inst, other) {
                (Inst::Num(a), Inst::Num(b)) => a == b,
                (Inst::Binary(op, a, b), Inst::Binary(other, x, y)) => (op, a, b) == (other, x, y),
                (Inst::Call(_, a), Inst::Call(_, b)) => self.ssa.args(a) == self.ssa.args(b),
                _ => false,
            };
            if same && ty == self.ssa.repr[v.index()] {
                return v;
            }
        }
        self.push(inst, ty)
    }
}
