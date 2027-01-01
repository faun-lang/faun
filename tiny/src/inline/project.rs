//! Values that meet at calls and jumps must agree on their layout. A field
//! read in any caller or recursive step belongs in every producer's record.
use super::{Args, Body, End, Functions, Inst, Val, wide};
use crate::check::{END_RECORD, RECORD};
use crate::ssa::Ssa;

const WHOLE: u64 = u64::MAX;

struct Reads {
    parent: Vec<usize>,
    fields: Vec<u64>,
    sites: Vec<(usize, usize, usize)>,
}

impl Reads {
    fn root(&mut self, mut x: usize) -> usize {
        while x != self.parent[x] {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn join(&mut self, x: usize, y: usize) {
        let (a, b) = (self.root(x), self.root(y));
        self.parent[b] = a;
        self.fields[a] |= self.fields[b];
    }

    fn pass(&mut self, all: &Ssa, a: usize, b: usize) {
        let ty = all.repr[a];
        if ty.ty() != all.repr[b].ty() {
            self.require(a, WHOLE);
            self.require(b, WHOLE);
        } else if ty.is_record() {
            self.join(a, b);
        }
    }

    fn require(&mut self, x: usize, mask: u64) {
        let i = self.root(x);
        self.fields[i] |= mask;
    }

    fn body(&mut self, fs: &Functions, id: usize) {
        let entry = fs.table[id];
        let body = wide(entry.body);
        let f = fs.all.get(body);
        let [base, _, code, operands, ..] = fs.all.start(body);
        let fixed = id == 0 || entry.constant || entry.framed;
        if fixed {
            for x in f.blocks[0].params() {
                self.require(base + x.index(), WHOLE);
            }
        }
        for b in f.blocks {
            match b.end {
                End::Jump(to, args) => {
                    for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        self.pass(&fs.all.all, base + p.index(), base + x.index());
                    }
                }
                End::Return(args) if fixed || args.len() != 1 => {
                    for x in f.args(args) {
                        self.require(base + x.index(), WHOLE);
                    }
                }
                _ => (),
            }
        }
        for (i, &(v, inst)) in f.code.iter().enumerate() {
            if let Inst::Call(to, args) = inst {
                self.call(fs, wide(fs.table[to.index()].body), base, v, f.args(args));
            } else {
                self.instruction(f, base, code + i, operands, v, inst);
            }
        }
    }

    fn call(&mut self, fs: &Functions, body: usize, base: usize, v: Val, args: &[Val]) {
        let f = fs.all.get(body);
        let start = fs.all.start(body)[0];
        for (n, x) in args.iter().enumerate() {
            self.pass(&fs.all.all, start + n, base + x.index());
        }
        let End::Return(out) = f.blocks.last().unwrap().end else {
            unreachable!()
        };
        if let &[x] = f.args(out)
            && v != Val::NONE
        {
            self.pass(&fs.all.all, start + x.index(), base + v.index());
        } else if v != Val::NONE {
            self.require(base + v.index(), WHOLE);
        }
    }

    fn instruction(
        &mut self,
        f: Body<'_>,
        base: usize,
        at: usize,
        operands: usize,
        v: Val,
        inst: Inst,
    ) {
        let id = |x: Val| base + x.index();
        let record = |x: Val| (RECORD..=END_RECORD).contains(&f.repr[x.index()].ty());
        if let Inst::Field(x, n) = inst
            && record(x)
        {
            self.require(id(x), 1u64.checked_shl(n).unwrap_or(WHOLE));
            self.sites.push((at, operands, id(x)));
        } else {
            inst.inputs(f.operands, |x| {
                if f.repr[x.index()].is_record() {
                    self.require(id(x), WHOLE);
                }
            });
        }
        if v != Val::NONE && f.repr[v.index()].is_record() {
            if let Inst::Record(args) = inst
                && record(v)
                && args.len() <= 64
            {
                self.sites.push((at, operands, id(v)));
            } else {
                self.require(id(v), WHOLE);
            }
        }
    }
}

impl Functions {
    pub(super) fn project(&mut self) {
        let n = self.all.all.repr.len();
        let mut reads = Reads {
            parent: (0..n).collect(),
            fields: vec![0; n],
            sites: vec![],
        };
        for id in 0..self.table.len() {
            reads.body(self, id);
        }
        let f = &mut self.all.all;
        for (at, base, x) in std::mem::take(&mut reads.sites) {
            let root = reads.root(x);
            let mask = reads.fields[root];
            if mask == WHOLE || mask == 0 || self.out.tagged.has(f.repr[x]) {
                continue;
            }
            match &mut f.code[at].1 {
                Inst::Record(args) if args.len() > wide(mask.count_ones()) => {
                    let start = args.range().start;
                    let mut j = start;
                    for (i, at) in args.range().enumerate() {
                        if mask >> i & 1 != 0 {
                            f.operands[base + j] = f.operands[base + at];
                            j += 1;
                        }
                    }
                    *args = Args::new(start..j);
                }
                Inst::Field(_, i) => *i = (mask & ((1 << *i) - 1)).count_ones(),
                _ => (),
            }
        }
    }
}
