//! Values that meet at calls and jumps must agree on their layout. A field
//! read in any caller or recursive step belongs in every producer's record.
use super::{Args, Body, End, Functions, Inst, Val, wide};
use crate::check::{BYTES, END_RECORD, RECORD, SHORTS, TEXT, TEXTS};
use crate::ssa::{Bin, Host, Repr, Ssa};
use rustc_hash::FxHashMap;

const WHOLE: u64 = u64::MAX;
const LENGTH: u64 = 1;
const EQUALITY: u64 = 2;
const ARRAY: u64 = 4;

const fn pack(needs: u64) -> bool {
    needs != WHOLE && needs & ARRAY != 0 && needs & (LENGTH | EQUALITY) != 0
}

/// Each group needs either a set of fields, the length or identity of a
/// name, or the whole value if something else can read it.
#[derive(Default)]
struct Reads {
    columns: super::columns::Columns,
    parent: Vec<usize>,
    fields: Vec<u64>,
    sites: Vec<(usize, usize, usize)>,
    literals: Vec<(usize, usize, std::ops::Range<usize>)>,
    tests: Vec<(usize, usize, usize, Inst)>,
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
        } else if ty.is_record() || matches!(ty.ty(), TEXT | TEXTS) {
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
        let [base, _, code, operands, data, _] = fs.all.start(body);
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
        let mut uses = None;
        for (i, &(v, inst)) in f.code.iter().enumerate() {
            self.columns.note(f, base, code, i, &mut uses);
            if let Inst::Call(to, args) = inst {
                self.call(fs, wide(fs.table[to.index()].body), base, v, f.args(args));
            } else if let Inst::Literal(a, b) = inst
                && f.repr[v.index()].ty() == TEXT
            {
                self.literals
                    .push((base + v.index(), code + i, data + wide(a)..data + wide(b)));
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
        if self.text(f, base, at, v, inst) {
            return;
        }
        if let Inst::Field(x, n) = inst
            && record(x)
        {
            self.require(id(x), 1u64.checked_shl(n).unwrap_or(WHOLE));
            self.sites.push((at, operands, id(x)));
        } else {
            inst.inputs(f.operands, |x| {
                if f.repr[x.index()].is_record() || matches!(f.repr[x.index()].ty(), TEXT | TEXTS) {
                    self.require(id(x), WHOLE);
                }
            });
        }
        if v != Val::NONE
            && (f.repr[v.index()].is_record() || matches!(f.repr[v.index()].ty(), TEXT | TEXTS))
        {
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
        if !self.projects {
            return;
        }
        let n = self.all.all.repr.len();
        let mut reads = Reads {
            parent: (0..n).collect(),
            fields: vec![0; n],
            ..Reads::default()
        };
        for id in 0..self.table.len() {
            reads.body(self, id);
        }
        let f = &mut self.all.all;
        if !reads.tests.is_empty() {
            reads.names(f);
        }
        std::mem::take(&mut reads.columns).apply(f);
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

impl Reads {
    fn text(&mut self, f: Body<'_>, base: usize, at: usize, v: Val, inst: Inst) -> bool {
        let ty = |v: Val| f.repr[v.index()].ty();
        let id = |v: Val| base + v.index();
        match inst {
            Inst::Host(Host::Array, _) if ty(v) == TEXTS => self.require(id(v), ARRAY),
            Inst::Read(x, _, 0) if ty(x) == TEXTS && ty(v) == TEXT => self.join(id(x), id(v)),
            Inst::Store(x, _, y, 0) if ty(x) == TEXTS && ty(y) == TEXT => self.join(id(x), id(y)),
            Inst::Length(x) if ty(x) == TEXT => {
                self.require(id(x), LENGTH);
                self.tests
                    .push((id(x), at, id(v), Inst::Binary(Bin::To, x, x)));
            }
            Inst::Length(_) => (),
            Inst::Host(Host::EqualWords, args)
                if let &[x, y] = f.args(args)
                    && ty(x) == TEXT
                    && ty(y) == TEXT =>
            {
                self.join(id(x), id(y));
                self.require(id(x), EQUALITY);
                self.tests
                    .push((id(x), at, id(v), Inst::Binary(Bin::Eq, x, y)));
            }
            _ => return false,
        }
        true
    }
    fn names(&mut self, all: &mut Ssa) {
        for i in 0..self.parent.len() {
            self.parent[i] = self.root(i);
        }
        let mut groups = FxHashMap::default();
        let mut words = vec![];
        for (v, at, range) in &self.literals {
            let root = self.parent[*v];
            let needs = &mut self.fields[root];
            if !pack(*needs) {
                continue;
            }
            let names = groups.entry(root).or_default();
            if let Some(word) = encode(*needs, &all.literals[range.clone()], names) {
                words.push((root, *at, word));
            } else {
                *needs |= WHOLE;
            }
        }
        // One long name or a 257th name can still rule out the entire group.
        for (root, at, word) in words {
            if pack(self.fields[root]) {
                all.code[at].1 = Inst::Num(word);
            }
        }
        self.finish(all);
    }

    fn finish(&self, all: &mut Ssa) {
        for (i, repr) in all.repr.iter_mut().enumerate() {
            let need = self.fields[self.parent[i]];
            if matches!(repr.ty(), TEXT | TEXTS) && pack(need) {
                let both = need == (ARRAY | LENGTH | EQUALITY);
                *repr = if repr.ty() == TEXTS {
                    Repr::of(if both { SHORTS } else { BYTES })
                } else if both {
                    Repr::U16
                } else {
                    Repr::U8
                };
            }
        }
        for &(x, at, v, new) in &self.tests {
            let need = self.fields[self.parent[x]];
            if pack(need) {
                if matches!(new, Inst::Binary(Bin::To, ..)) {
                    all.repr[v] = Repr::U8;
                }
                all.code[at].1 = new;
            }
        }
    }
}

fn encode<'a>(
    needs: u64,
    bytes: &'a [i64],
    names: &mut FxHashMap<&'a [i64], usize>,
) -> Option<i64> {
    let id = if needs & EQUALITY == 0 {
        0
    } else {
        let next = names.len();
        u8::try_from(*names.entry(bytes).or_insert(next)).ok()?
    };
    if needs & LENGTH == 0 {
        return Some(i64::from(id));
    }
    let len = u8::try_from(bytes.len()).ok()?;
    Some(i64::from(u16::from_le_bytes([len, id])))
}

impl Ssa {
    pub(super) fn projects(&self, v: Val, inst: Inst) -> bool {
        match inst {
            Inst::Record(args) => args.len() > 1,
            Inst::Words(..) => true,
            Inst::Read(x, ..) | Inst::Store(x, ..) | Inst::Replace(x, ..) => {
                self.repr[x.index()].packed()
            }
            Inst::Host(Host::Array, _) => self.repr[v.index()].ty() == TEXTS,
            _ => false,
        }
    }
}
