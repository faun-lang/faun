//! A length is constant if every way of reaching it gives the same number.
//! Calls and jumps pass lengths in exactly the same way.
use super::{Body, End, Functions, Host, Inst, Val, wide};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Size {
    Pending,
    Known(u32),
    Unknown,
    Header,
}

use Size::{Known, Pending, Unknown};

struct Lengths {
    sizes: Vec<Size>,
    edges: Vec<(usize, usize)>,
    reads: Vec<(usize, usize)>,
}

impl Functions {
    /// Use the original value numbers, before copying or unpacking functions.
    /// Each function has one extra slot for the length of its result.
    pub(super) fn sizes(&mut self) {
        let mut sizes = vec![Unknown; self.all.all.repr.len()];
        sizes.resize(self.result(self.table.len()), Pending);
        let mut lengths = Lengths {
            sizes,
            edges: Vec::new(),
            reads: Vec::new(),
        };
        for (id, entry) in self.table.iter().enumerate() {
            let f = self.all.get(wide(entry.body));
            let [base, _, code, ..] = self.all.start(wide(entry.body));
            lengths.blocks(f, base, self.result(id));
            for (i, &(v, inst)) in f.code.iter().enumerate() {
                if let Inst::Call(to, args) = inst {
                    let target = self.all.start(wide(self.table[to.index()].body))[0];
                    for (j, &x) in f.args(args).iter().enumerate() {
                        if self.all.all.repr[target + j].pointer() {
                            lengths.edges.push((base + x.index(), target + j));
                        }
                    }
                }
                if v != Val::NONE {
                    lengths.define(self, f, base, code + i, v, inst);
                }
            }
        }
        if lengths.settle() {
            for (i, v) in lengths.reads {
                if let Known(n) = lengths.sizes[v] {
                    self.all.all.code[i].1 = Inst::Num(i64::from(n));
                }
            }
        }
    }

    const fn result(&self, id: usize) -> usize {
        self.all.all.repr.len() + id
    }
}

fn list(f: Body<'_>, v: Val) -> bool {
    let r = f.repr[v.index()];
    r.pointer() && !r.is_record()
}

impl Lengths {
    fn blocks(&mut self, f: Body<'_>, base: usize, result: usize) {
        for b in f.blocks {
            for p in b.params().filter(|&p| list(f, p)) {
                self.sizes[base + p.index()] = Pending;
            }
            match b.end {
                End::Jump(to, args) => {
                    for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        if list(f, p) {
                            self.edges.push((base + x.index(), base + p.index()));
                        }
                    }
                }
                End::Return(args) if !args.is_empty() => {
                    self.edges.push((base + f.args(args)[0].index(), result));
                }
                _ => {}
            }
        }
    }

    fn define(
        &mut self,
        functions: &Functions,
        f: Body<'_>,
        base: usize,
        i: usize,
        v: Val,
        inst: Inst,
    ) {
        let at = |x: Val| base + x.index();
        let mut link = |x| {
            self.edges.push((x, at(v)));
            Pending
        };
        self.sizes[at(v)] = match inst {
            Inst::Num(-1) => Size::Header,
            Inst::Num(n) => u32::try_from(n).map_or(Unknown, Known),
            Inst::Literal(start, end) => Known(end - start),
            Inst::Host(Host::Array | Host::RepeatWord, args) => {
                self.sizes[at(*f.args(args).last().unwrap())]
            }
            Inst::Host(Host::Swap | Host::SetWord | Host::Private, args) => {
                link(at(f.args(args)[0]))
            }
            Inst::Call(to, _) if list(f, v) => link(functions.result(to.index())),
            Inst::Global(slot) if list(f, v) => {
                link(functions.result(functions.constants[usize::from(slot) - 1]))
            }
            Inst::Length(x) => {
                self.reads.push((i, at(x)));
                Unknown
            }
            // Filtering shortens the new array with a write to its header.
            Inst::Store(x, index, ..) if self.sizes[at(index)] == Size::Header => {
                self.sizes[at(x)] = Unknown;
                Unknown
            }
            _ => return,
        };
    }

    /// A recursive step may carry a length back to itself. Wait for the
    /// outside calls, and abandon the optimization on long chains.
    fn settle(&mut self) -> bool {
        for _ in 0..16 {
            let mut changed = false;
            for &(x, y) in &self.edges {
                let (a, b) = (self.sizes[x], self.sizes[y]);
                if a != Pending && b != Unknown && a != b {
                    self.sizes[y] = if b == Pending { a } else { Unknown };
                    changed = true;
                }
            }
            if !changed {
                return true;
            }
        }
        false
    }
}
