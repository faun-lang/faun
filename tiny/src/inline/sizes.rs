//! List lengths and indices before inlining. A call can give its parameter a
//! bound even when the other calls give the same parameter different values.
use super::{Bin, Body, End, Functions, Host, Inst, Repr, Val, wide};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Size {
    /// No source yet. A back edge can supply one later.
    Open,
    Known(u32),
    AtMost(u32),
    Unknown,
    /// A store at index -1 writes the length word.
    Header,
}
use Size::{AtMost, Header, Known, Open, Unknown};

impl Size {
    pub(super) fn below(self, n: i64) -> bool {
        matches!(self, Known(a) | AtMost(a) if i64::from(a) < n)
    }

    fn join(&mut self, source: Self) -> bool {
        let next = match (*self, source) {
            (Open, size) | (size, Open) => size,
            (a, b) if a == b => a,
            (Known(a) | AtMost(a), Known(b) | AtMost(b)) => AtMost(a.max(b)),
            _ => Unknown,
        };
        let changed = next != *self;
        *self = next;
        changed
    }

    fn combine(self, other: Self, op: fn(u32, u32) -> Option<u32>) -> Self {
        match (self, other) {
            (Known(a), Known(b)) => op(a, b).map_or(Unknown, Known),
            (Open, _) | (_, Open) => Open,
            _ => Unknown,
        }
    }
}

enum Source {
    Value(Val),
    Add(Val, Val),
    Sub(Val, Val),
    Min(Val, Val),
    Slice(Val, Val, Val),
}

impl Source {
    fn size(&self, sizes: &[Size]) -> Size {
        let get = |x: Val| sizes[x.index()];
        let min = |a: u32, b| Some(a.min(b));
        match *self {
            Self::Value(x) => get(x),
            Self::Add(a, b) => get(a).combine(get(b), u32::checked_add),
            Self::Sub(a, b) => get(a).combine(get(b), u32::checked_sub),
            Self::Min(a, b) => get(a).combine(get(b), min),
            Self::Slice(x, from, n) => get(x)
                .combine(get(from), |a, b| Some(a.saturating_sub(b)))
                .combine(get(n), min),
        }
    }
}

#[derive(Default)]
struct Lengths {
    sizes: Vec<Size>,
    sources: Vec<(Val, Source)>,
    reads: Vec<(usize, Val)>,
}

impl Lengths {
    /// Bound the cost of very long call chains. Only a fixed point is safe.
    fn solve(&mut self) -> bool {
        for _ in 0..32 {
            let mut changed = false;
            self.sources.retain(|(v, source)| {
                let size = source.size(&self.sizes);
                let old = &mut self.sizes[v.index()];
                changed |= old.join(size);
                *old != Unknown
            });
            if !changed {
                return true;
            }
        }
        false
    }

    fn blocks(&mut self, f: Body<'_>, base: usize, result: Val) {
        let mut blocks = f.blocks.iter().enumerate();
        while let Some((index, block)) = blocks.next() {
            match block.end {
                End::Jump(to, args) => {
                    for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        if f.repr[p.index()].pointer() {
                            self.sources.push((p + base, Source::Value(x + base)));
                        } else {
                            self.sizes[base + p.index()] = Unknown;
                        }
                    }
                }
                End::Return(args) if !args.is_empty() => {
                    self.sources
                        .push((result, Source::Value(f.args(args)[0] + base)));
                }
                End::Branch(test, yes, no)
                    if yes.index() == index + 1 && no.index() == index + 2 =>
                {
                    if let Some((p, a, b)) = minimum(f, index, test) {
                        self.sources
                            .push((p + base, Source::Min(a + base, b + base)));
                        blocks.nth(1);
                    }
                }
                _ => {}
            }
        }
    }

    fn define(&mut self, f: Body<'_>, base: usize, v: Val, inst: Inst) {
        let target = base + v.index();
        let ty = f.repr[v.index()];
        let source = match inst {
            Inst::Length(x) => Source::Value(x + base),
            Inst::Binary(Bin::Sub, a, b) if ty == Repr::WORD => Source::Sub(a + base, b + base),
            Inst::Host(Host::Array | Host::RepeatWord, args) => {
                Source::Value(*f.args(args).last().unwrap() + base)
            }
            Inst::Host(Host::Private | Host::Swap | Host::SetWord, args) => {
                Source::Value(f.args(args)[0] + base)
            }
            Inst::Host(Host::Concat, args) => {
                Source::Add(f.args(args)[0] + base, f.args(args)[1] + base)
            }
            Inst::Host(Host::Sublist, args) => {
                let xs = f.args(args);
                Source::Slice(xs[0] + base, xs[1] + base, xs[2] + base)
            }
            _ => {
                self.sizes[target] = match inst {
                    Inst::Num(-1) => Header,
                    Inst::Num(n) if ty.exact() || matches!(ty, Repr::NUMERAL | Repr::WORD) => {
                        u32::try_from(n).map_or(Unknown, Known)
                    }
                    Inst::Literal(start, end) => Known(end - start),
                    Inst::Store(x, index, ..) if self.sizes[base + index.index()] == Header => {
                        self.sizes[base + x.index()] = Unknown;
                        Unknown
                    }
                    _ => Unknown,
                };
                return;
            }
        };
        self.sources.push((v + base, source));
    }

    fn function(&mut self, fs: &Functions, id: usize, body: usize) {
        let result = Val::new(fs.all.all.repr.len());
        let f = fs.all.get(body);
        let [base, _, code, ..] = fs.all.start(body);
        if id == 0 || fs.table[id].constant {
            self.sizes[base..base + f.arity()].fill(Unknown);
        }
        for (i, &(v, inst)) in f.code.iter().enumerate() {
            if let Inst::Call(to, args) = inst {
                let target = Val::new(fs.all.start(wide(fs.table[to.index()].body))[0]);
                for (j, &x) in f.args(args).iter().enumerate() {
                    self.sources.push((target + j, Source::Value(x + base)));
                }
            }
            if v == Val::NONE {
                continue;
            }
            match inst {
                Inst::Global(n) => {
                    let id = fs.constants[usize::from(n) - 1];
                    self.sources.push((v + base, Source::Value(result + id)));
                }
                Inst::Call(to, _) => self
                    .sources
                    .push((v + base, Source::Value(result + to.index()))),
                _ => {
                    if let Inst::Length(x) = inst {
                        self.reads.push((code + i, x + base));
                    }
                    self.define(f, base, v, inst);
                }
            }
        }
        self.blocks(f, base, result + id);
    }
}

// Both arms have a single predecessor, so the two jumps together
// contribute the smaller input to the join.
fn minimum(f: Body<'_>, index: usize, test: Val) -> Option<(Val, Val, Val)> {
    let &(v, Inst::Binary(Bin::Lt, a, b)) = f.code[f.blocks[index].range()].last()? else {
        return None;
    };
    let End::Jump(left, xs) = f.blocks[index + 1].end else {
        return None;
    };
    let End::Jump(right, ys) = f.blocks[index + 2].end else {
        return None;
    };
    if test == v && left == right && f.args(xs) == [a] && f.args(ys) == [b] {
        Some((f.blocks[left.index()].params().next()?, a, b))
    } else {
        None
    }
}

impl Functions {
    pub(super) fn sizes(&mut self) {
        // Function results follow all the original values.
        let count = self.all.all.repr.len() + self.table.len();
        crate::ssa::fits(count);
        let mut lengths = Lengths::default();
        lengths.sizes.resize(count, Open);
        for (id, entry) in self.table.iter().enumerate() {
            lengths.function(self, id, wide(entry.body));
        }
        if lengths.solve() {
            for (i, source) in lengths.reads {
                if let Known(n) = lengths.sizes[source.index()] {
                    self.all.all.code[i].1 = Inst::Num(i64::from(n));
                }
            }
            self.out.bounds = lengths.sizes;
        }
    }
}
