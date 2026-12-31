//! A group of lists that must agree gets one length or none. This gives
//! up a fact upstream too if another input to a join disagrees.
use super::{Body, End, Functions, Host, Inst, Val, narrow, wide};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Size {
    Open,
    Known(u32),
    Unknown,
    Header,
    Link(u32),
}

use Size::{Header, Known, Link, Open, Unknown};

struct Lengths(Vec<Size>);

impl Lengths {
    fn root(&mut self, mut v: usize) -> usize {
        while let Link(next) = self.0[v] {
            if let link @ Link(_) = self.0[wide(next)] {
                self.0[v] = link;
            }
            v = wide(next);
        }
        v
    }

    fn set(&mut self, v: usize, size: Size) {
        let root = self.root(v);
        let old = self.0[root];
        self.0[root] = if old == Open || old == size {
            size
        } else {
            Unknown
        };
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.root(a), self.root(b));
        if a != b {
            if self.0[a] != Open {
                self.set(b, self.0[a]);
            }
            self.0[a] = Link(narrow(b));
        }
    }

    fn blocks(&mut self, f: Body<'_>, base: usize, result: usize) {
        for b in f.blocks {
            match b.end {
                End::Jump(to, args) => {
                    for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        if f.repr[p.index()].pointer() {
                            self.join(base + x.index(), base + p.index());
                        }
                    }
                }
                End::Return(args) if !args.is_empty() => {
                    let v = f.args(args)[0];
                    if f.repr[v.index()].pointer() {
                        self.join(base + v.index(), result);
                    }
                }
                _ => {}
            }
        }
    }
}

impl Functions {
    fn start(&self, id: usize) -> usize {
        self.all.start(wide(self.table[id].body))[0]
    }

    pub(super) fn sizes(&mut self) {
        let result = self.all.all.repr.len();
        let mut sizes = Lengths(vec![Open; result + self.table.len()]);
        let mut reads = Vec::new();
        for (id, entry) in self.table.iter().enumerate() {
            let f = self.all.get(wide(entry.body));
            let [base, _, code, ..] = self.all.start(wide(entry.body));
            let at = |v: Val| base + v.index();
            for (i, &(v, inst)) in f.code.iter().enumerate() {
                if let Inst::Call(to, args) = inst {
                    let target = self.start(to.index());
                    for (j, &x) in f.args(args).iter().enumerate() {
                        if self.all.all.repr[target + j].pointer() {
                            sizes.join(at(x), target + j);
                        }
                    }
                }
                if v != Val::NONE {
                    match inst {
                        Inst::Length(x) => reads.push((code + i, at(x))),
                        Inst::Global(n) if f.repr[v.index()].pointer() => {
                            sizes.join(at(v), result + self.constants[usize::from(n) - 1]);
                        }
                        Inst::Call(to, _) if f.repr[v.index()].pointer() => {
                            sizes.join(at(v), result + to.index());
                        }
                        _ => sizes.define(f, base, at(v), inst),
                    }
                }
            }
            sizes.blocks(f, base, result + id);
        }
        for (i, x) in reads {
            let v = sizes.root(x);
            if let Known(n) = sizes.0[v] {
                self.all.all.code[i].1 = Inst::Num(i64::from(n));
            }
        }
    }
}

impl Lengths {
    fn define(&mut self, f: Body<'_>, base: usize, v: usize, inst: Inst) {
        let at = |x: Val| base + x.index();
        match inst {
            Inst::Num(-1) => self.0[v] = Header,
            Inst::Num(n) => self.0[v] = u32::try_from(n).map_or(Unknown, Known),
            Inst::Literal(start, end) => self.set(v, Known(end - start)),
            Inst::Host(Host::Array | Host::RepeatWord, args) => {
                let count = at(*f.args(args).last().unwrap());
                self.set(
                    v,
                    match self.0[count] {
                        Known(n) => Known(n),
                        _ => Unknown,
                    },
                );
            }
            Inst::Host(Host::Private | Host::Swap | Host::SetWord, args) => {
                self.join(v, at(f.args(args)[0]));
            }
            // Filtering overwrites the capacity with a shorter length.
            Inst::Store(x, index, ..) if self.0[at(index)] == Header => self.set(at(x), Unknown),
            _ => self.set(v, Unknown),
        }
    }
}
