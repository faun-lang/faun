//! When the readers of a tree fold it, build their answers at each
//! constructor. Recursive calls then return the answers for the children.
use super::{Body, Functions, LARGE, Writer};
use crate::check::{BOOL, END_RECORD, INT, NUM, RECORD};
use crate::ssa::{Args, Bin, BlockId, End, FunId, Inst, Repr, Val, narrow, wide};

impl Body<'_> {
    fn tree_builder(self, tree: Val, read: usize) -> Option<(usize, FunId, Args)> {
        let build = self.code.iter().position(|c| c.0 == tree)?;
        let Inst::Call(make, args) = self.code[build].1 else {
            return None;
        };
        self.reaches(build, read).then_some((build, make, args))
    }

    /// A loop between the two calls may jump back within the interval,
    /// but no branch may skip the reader.
    fn reaches(self, build: usize, fold: usize) -> bool {
        let first = self.blocks.partition_point(|b| b.range().end <= build);
        let within =
            |to: BlockId| (build + 1..=fold).contains(&self.blocks[to.index()].range().start);
        self.blocks[first..]
            .iter()
            .take_while(|b| b.range().end <= fold)
            .all(|b| match b.end {
                End::Return(_) => false,
                End::Jump(to, _) => within(to),
                End::Branch(_, yes, no) => within(yes) && within(no),
            })
    }
}

impl Functions {
    pub(super) fn fuse(&mut self) {
        let mut workers = rustc_hash::FxHashMap::default();
        let mut indexed = None;
        let mut uses = Vec::new();
        for (caller, read) in std::mem::take(&mut self.trees) {
            let body = wide(self.table[caller].body);
            let f = self.all.get(body);
            let (_, Inst::Call(fold, operands)) = f.code[read] else {
                continue;
            };
            let tree = f.args(operands)[0];
            if f.repr[tree.index()].streamable() {
                self.stream(body, read, fold, tree);
                continue;
            }
            if !self.table[fold.index()].recursive {
                continue;
            }
            if indexed != Some(body) {
                uses = f.read_counts();
                indexed = Some(body);
            }
            let Some((build, make, args)) = f.tree_builder(tree, read) else {
                continue;
            };
            let second = match uses[tree.index()] {
                1 => None,
                2 if read > build + 1 => {
                    let Some(id) = f.adjacent_fold(build) else {
                        continue;
                    };
                    Some(id)
                }
                _ => continue,
            };
            let worker = workers
                .entry((make, fold, second))
                .or_insert_with(|| self.worker(make, fold, second));
            if let Some(id) = *worker {
                self.replace_tree(body, build, read, Inst::Call(id, args), second.is_some());
            }
        }
    }

    fn replace_tree(&mut self, body: usize, build: usize, read: usize, call: Inst, pair: bool) {
        let [values, _, code, ..] = self.all.start(body);
        let all = &mut self.all.all;
        let tree = all.code[code + build].0;
        let result = all.code[code + read].0;
        if pair {
            // The first reader keeps its value number as the extra result.
            // The later reader gets the main result, in place of the tree.
            all.repr[values + tree.index()] = all.repr[values + result.index()];
            all.code[code + build].1 = call;
            all.code[code + build + 1].1 = Inst::Result(1);
            all.code[code + read].1 = Inst::Binary(Bin::To, tree, tree);
        } else {
            all.repr[values + tree.index()] = Repr::NUMERAL;
            all.code[code + build] = (result, call);
            all.code[code + read] = (tree, Inst::Num(0));
        }
    }

    fn recursive_body(&self, id: FunId) -> Option<Body<'_>> {
        let f = &self.table[id.index()];
        (f.recursive && !f.framed).then(|| self.all.get(wide(f.body)))
    }

    fn worker(&mut self, build: FunId, fold: FunId, second: Option<FunId>) -> Option<FunId> {
        let make = self.recursive_body(build)?;
        let tree = make.result()?;
        let eligible = |r: &Repr| r.owned() == tree || matches!(r.ty(), INT..=NUM | BOOL);
        if !matches!(tree.ty(), RECORD..=END_RECORD)
            || make.repr[..make.arity()].iter().any(|r| r.is_record())
            || !make.repr.iter().all(eligible)
        {
            return None;
        }
        let mut cost = make.code.len();
        let mut readers = Vec::new();
        for id in [Some(fold), second].into_iter().flatten() {
            let read = self.recursive_body(id)?;
            let result = read.result()?;
            cost += read.code.len();
            if read.arity() != 1
                || read.repr[0].owned() != tree
                || !result.exact()
                || !read.repr.iter().all(eligible)
                || cost > LARGE
            {
                return None;
            }
            readers.push(Fold {
                id,
                read,
                result,
                names: vec![Val::NONE; make.repr.len()],
            });
        }
        let id = FunId::new(self.table.len());
        let mut writer = Writer::default();
        writer.build(id, build, make, &mut readers)?;
        self.add(id.index(), &writer.ssa);
        Some(id)
    }
}

struct Fold<'a> {
    id: FunId,
    read: Body<'a>,
    result: Repr,
    names: Vec<Val>,
}

impl Body<'_> {
    /// A second result needs the next instruction in the same block.
    fn adjacent_fold(self, build: usize) -> Option<FunId> {
        let tree = self.code[build].0;
        let (v, Inst::Call(id, xs)) = self.code[build + 1] else {
            return None;
        };
        let block = self.blocks.partition_point(|b| b.range().end <= build);
        (v == tree + 1
            && self.repr[v.index()].exact()
            && self.args(xs) == [tree]
            && self.blocks[block].range().end > build + 1)
            .then_some(id)
    }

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

    pub(super) fn final_value(self) -> Option<Val> {
        let End::Return(args) = self.blocks.last()?.end else {
            return None;
        };
        let &[v] = self.args(args) else { return None };
        Some(v)
    }

    pub(super) fn result(self) -> Option<Repr> {
        Some(self.repr[self.final_value()?.index()].owned())
    }
}

impl Writer {
    fn build(
        &mut self,
        id: FunId,
        build: FunId,
        f: Body<'_>,
        folds: &mut [Fold<'_>],
    ) -> Option<()> {
        let ty = |x: Val| f.repr[x.index()];
        let count = folds.len();
        let width = |v: Val| if ty(v).is_record() { count } else { 1 };
        for block in f.blocks {
            let mut first = self.start(block.params().flat_map(|v| {
                folds.iter().take(width(v)).map(move |fold| {
                    if ty(v).is_record() {
                        fold.result
                    } else {
                        ty(v)
                    }
                })
            }));
            for p in block.params() {
                for (i, fold) in folds.iter_mut().enumerate() {
                    fold.names[p.index()] = first + if ty(p).is_record() { i } else { 0 };
                }
                first = first + width(p);
            }
            self.nodes(id, build, f, folds, &f.code[block.range()])?;
            let mut pass = |args| {
                self.ssa.arguments(f.args(args).iter().flat_map(|x| {
                    folds
                        .iter()
                        .take(width(*x))
                        .map(|fold| fold.names[x.index()])
                }))
            };
            let end = match block.end {
                End::Jump(to, args) => End::Jump(to, pass(args)),
                End::Branch(v, a, b) => End::Branch(folds[0].names[v.index()], a, b),
                End::Return(args) => End::Return(pass(args)),
            };
            self.end(end, !block.code.is_empty());
        }
        self.close();
        (self.ssa.code.len() <= LARGE).then_some(())
    }

    fn subtree(&mut self, id: FunId, args: &[Val], folds: &mut [Fold<'_>], v: Val) {
        let args = self
            .ssa
            .arguments(args.iter().map(|x| folds[0].names[x.index()]));
        let call = Inst::Call(id, args);
        let first = self.previous(call, folds[0].result).unwrap_or_else(|| {
            let first = self.push(call, folds[0].result);
            for (i, fold) in folds.iter().enumerate().skip(1) {
                self.push(Inst::Result(narrow(i)), fold.result);
            }
            first
        });
        for (i, fold) in folds.iter_mut().enumerate() {
            fold.names[v.index()] = first + i;
        }
    }

    fn nodes(
        &mut self,
        id: FunId,
        build: FunId,
        f: Body<'_>,
        folds: &mut [Fold<'_>],
        code: &[(Val, Inst)],
    ) -> Option<()> {
        let tree = f.result()?;
        let ty = |x: Val| f.repr[x.index()];
        for &(v, inst) in code {
            f.repr.get(v.index())?;
            (self.ssa.code.len() <= LARGE).then_some(())?;
            if let Inst::Call(to, args) = inst {
                (to == build && ty(v).owned() == tree).then_some(())?;
                self.subtree(id, f.args(args), folds, v);
                continue;
            }
            for fold in &mut *folds {
                let name = |x: Val| fold.names[x.index()];
                fold.names[v.index()] = match inst {
                    Inst::Num(_) if !ty(v).is_record() => self.pure(inst, ty(v)),
                    Inst::Binary(op, a, b) if !ty(a).is_record() && !ty(b).is_record() => {
                        self.pure(Inst::Binary(op, name(a), name(b)), ty(v))
                    }
                    Inst::Literal(i, j) if ty(v).owned() == tree && j == i + 1 => {
                        let tag = self.pure(Inst::Num(f.literals[wide(i)]), Repr::NUMERAL);
                        self.fold(fold.id, fold.read, &[tag], 0)?
                    }
                    Inst::Record(args) if ty(v).owned() == tree => {
                        let fields = f.args(args).iter().copied().map(name).collect::<Vec<_>>();
                        let mut children = 0;
                        for (i, &x) in f.args(args).iter().enumerate() {
                            if ty(x).is_record() {
                                children |= 1u64.checked_shl(narrow(i))?;
                            }
                        }
                        self.fold(fold.id, fold.read, &fields, children)?
                    }
                    _ => return None,
                };
            }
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

    /// Share equal subtrees within a block. All the operations here are pure.
    fn pure(&mut self, inst: Inst, ty: Repr) -> Val {
        let inst = self.evaluate(inst, ty);
        self.previous(inst, ty)
            .unwrap_or_else(|| self.push(inst, ty))
    }
}
