//! Compare short literals in one read and store choices of literals by number.
use super::{Body, Functions, Writer};
use crate::check::{BYTES, SHORTS, TEXT, TEXTS, U8};
use crate::ssa::{Args, Bin, End, Host, Inst, Repr, Ssa, Val, wide};
use rustc_hash::FxHashMap;

impl Writer {
    /// The same as `EqualWords` or `EqualPart` with these arguments, if one is a short
    /// literal. The read ends where the literal does. What comes before the text can be
    /// in it too, and is shifted out.
    pub(super) fn equals_literal(&mut self, args: Args) -> Option<Inst> {
        let (list, part, literal) = match *self.ssa.args(args) {
            [list, start, count, literal] => (list, Some((start, count)), literal),
            [a, b] if self.short(b).is_some() => (a, None, b),
            [a, b] => (b, None, a),
            _ => return None,
        };
        let (from, to) = self.short(literal)?;
        if self.ssa.repr[list.index()].stride() != 1 {
            return None;
        }
        let bytes = self.ssa.literals[wide(from)..wide(to)].iter().rev();
        let bytes = bytes.fold(0, |word, &byte| word << 8 | byte);
        let n = i64::from(to - from);
        let length = self.push(Inst::Length(list), Repr::WORD);
        let items = self.push(Inst::Num(n), Repr::WORD);
        let size = part.map_or(length, |part| part.1);
        if n == 0 {
            return Some(Inst::Binary(Bin::Eq, size, items));
        }
        let same = self.reads((list, length), part.map(|part| part.0), (items, n, bytes));
        let long = self.push(Inst::Binary(Bin::Eq, size, items), Repr::BOOL);
        Some(Inst::Binary(Bin::And, long, same))
    }

    /// Whether `n` bytes of a list, from `start` or the first one, are these. If the
    /// text is shorter, either answer will do.
    fn reads(
        &mut self,
        (list, length): (Val, Val),
        start: Option<Val>,
        (items, n, bytes): (Val, i64, i64),
    ) -> Val {
        let (width, field, ty) = match n {
            1 => (1, 0, Repr::of(U8)),
            2..=4 => (4, 4, Repr::HALF),
            _ => (8, 8, Repr::WORD),
        };
        let at = if let Some(start) = start {
            // A part that is as long ends by the end of the list.
            let end = self.word_of(Bin::Add, start, items);
            let end = self.word_of(Bin::Min, end, length);
            let width = self.push(Inst::Num(width), Repr::WORD);
            self.word_of(Bin::Sub, end, width)
        } else {
            self.push(Inst::Num(n - width), Repr::WORD)
        };
        let mut found = self.push(Inst::Read(list, at, field), ty);
        if n != width {
            let by = self.push(Inst::Num(8 * (width - n)), Repr::WORD);
            found = self.push(Inst::Binary(Bin::Shr, found, by), ty);
        }
        let bytes = self.push(Inst::Num(bytes), ty);
        self.push(Inst::Binary(Bin::Eq, found, bytes), Repr::BOOL)
    }

    fn word_of(&mut self, op: Bin, a: Val, b: Val) -> Val {
        self.push(Inst::Binary(op, a, b), Repr::WORD)
    }

    /// Where the bytes of a literal are, if they fit in a word.
    fn short(&self, v: Val) -> Option<(u32, u32)> {
        match self.ssa.earlier(v)? {
            Inst::Literal(from, to) if to - from <= 8 => Some((from, to)),
            _ => None,
        }
    }
}

const LENGTH: u8 = 1;
const EQUALITY: u8 = 2;
const ARRAY: u8 = 4;
const WHOLE: u8 = 8;

const fn pack(needs: u8) -> bool {
    needs & (ARRAY | WHOLE) == ARRAY && needs & (LENGTH | EQUALITY) != 0
}

/// One group for each set of lists, their items and the names compared with
/// them. Every member must agree on how to store a name.
#[derive(Default)]
struct Names {
    parents: Vec<usize>,
    needs: Vec<u8>,
    literals: Vec<(usize, usize, std::ops::Range<usize>)>,
    reads: Vec<(usize, usize, usize, Inst)>,
}

impl Functions {
    pub(super) fn pack_names(&mut self) {
        if !self.names {
            return;
        }
        let n = self.all.all.repr.len();
        let mut names = Names {
            parents: (0..n).collect(),
            needs: vec![0; n],
            ..Names::default()
        };
        for (id, f) in self.table.iter().enumerate() {
            names.function(self, wide(f.body), id == 0 || f.constant || f.framed);
        }
        names.write(&mut self.all.all);
    }
}

impl Names {
    fn group(&mut self, mut x: usize) -> usize {
        while self.parents[x] != x {
            self.parents[x] = self.parents[self.parents[x]];
            x = self.parents[x];
        }
        x
    }

    fn join(&mut self, x: usize, y: usize) {
        let (a, b) = (self.group(x), self.group(y));
        self.parents[b] = a;
    }

    fn pass(&mut self, all: &Ssa, x: usize, y: usize) {
        let a = all.repr[x].ty();
        let b = all.repr[y].ty();
        if a != b {
            self.needs[x] |= WHOLE;
            self.needs[y] |= WHOLE;
        } else if matches!(a, TEXT | TEXTS) {
            self.join(x, y);
        }
    }

    fn call(&mut self, fs: &Functions, target: usize, base: usize, args: &[Val], v: Val) {
        let f = fs.all.get(target);
        let start = fs.all.start(target)[0];
        for (i, &x) in args.iter().enumerate() {
            self.pass(&fs.all.all, base + x.index(), start + i);
        }
        if v == Val::NONE {
            return;
        }
        if let End::Return(out) = f.blocks.last().unwrap().end
            && let &[x] = f.args(out)
        {
            self.pass(&fs.all.all, base + v.index(), start + x.index());
        } else {
            self.needs[base + v.index()] |= WHOLE;
        }
    }

    fn function(&mut self, fs: &Functions, body: usize, fixed: bool) {
        let f = fs.all.get(body);
        let [base, _, code, _, data, _] = fs.all.start(body);
        if fixed {
            self.needs[base..base + f.arity()].fill(WHOLE);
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
                        self.needs[base + x.index()] |= WHOLE;
                    }
                }
                _ => {}
            }
        }
        for (i, &(v, inst)) in f.code.iter().enumerate() {
            if let Inst::Call(to, args) = inst {
                self.call(fs, wide(fs.table[to.index()].body), base, f.args(args), v);
            } else if let (Inst::Literal(a, b), Some(r)) = (inst, f.repr.get(v.index()))
                && r.ty() == TEXT
            {
                self.literals
                    .push((base + v.index(), code + i, data + wide(a)..data + wide(b)));
            } else {
                self.use_value(f, base, code + i, v, inst);
            }
        }
    }

    fn use_value(&mut self, f: Body<'_>, base: usize, at: usize, v: Val, inst: Inst) {
        let ty = |v: Val| f.repr[v.index()].ty();
        let id = |v: Val| base + v.index();
        match inst {
            Inst::Host(Host::Array, _) if ty(v) == TEXTS => self.needs[id(v)] |= ARRAY,
            Inst::Read(x, _, 0) if ty(x) == TEXTS && ty(v) == TEXT => self.join(id(x), id(v)),
            Inst::Store(x, _, y, 0) if ty(x) == TEXTS && ty(y) == TEXT => self.join(id(x), id(y)),
            Inst::Length(x) if ty(x) == TEXT => {
                self.needs[id(x)] |= LENGTH;
                self.reads
                    .push((id(x), at, id(v), Inst::Binary(Bin::To, x, x)));
            }
            Inst::Length(_) => (),
            Inst::Host(Host::EqualWords, args)
                if let &[x, y] = f.args(args)
                    && ty(x) == TEXT
                    && ty(y) == TEXT =>
            {
                self.join(id(x), id(y));
                self.needs[id(x)] |= EQUALITY;
                self.reads
                    .push((id(x), at, id(v), Inst::Binary(Bin::Eq, x, y)));
            }
            _ => {
                if v != Val::NONE {
                    self.needs[id(v)] |= WHOLE;
                }
                inst.inputs(f.operands, |x| self.needs[id(x)] |= WHOLE);
            }
        }
    }

    fn write(mut self, all: &mut Ssa) {
        for i in 0..self.parents.len() {
            let root = self.group(i);
            self.parents[i] = root;
            self.needs[root] |= self.needs[i];
        }
        let mut groups = FxHashMap::default();
        let mut words = vec![];
        for (v, at, range) in &self.literals {
            let root = self.parents[*v];
            let needs = &mut self.needs[root];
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
            if pack(self.needs[root]) {
                all.code[at].1 = Inst::Num(word);
            }
        }
        self.finish(all);
    }

    fn finish(&self, all: &mut Ssa) {
        for (i, repr) in all.repr.iter_mut().enumerate() {
            let need = self.needs[self.parents[i]];
            if pack(need) {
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
        for &(x, at, v, new) in &self.reads {
            let need = self.needs[self.parents[x]];
            if pack(need) {
                if matches!(new, Inst::Binary(Bin::To, ..)) {
                    all.repr[v] = Repr::U8;
                }
                all.code[at].1 = new;
            }
        }
    }
}

fn encode<'a>(needs: u8, bytes: &'a [i64], names: &mut FxHashMap<&'a [i64], usize>) -> Option<i64> {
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
