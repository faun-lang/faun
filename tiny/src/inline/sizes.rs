//! List lengths, indices and natural items before inlining. A function can
//! have a bound on a parameter even when its callers pass different values.
use super::{Args, Bin, Body, End, Functions, Host, Inst, Repr, Val, wide};
use crate::check::{FAILED, NAT, NATS, NUMS, TRY_NAT, payload};
use crate::range::Range;
use crate::range::{Contents, FIELDS};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Size {
    /// No source yet. A back edge can supply one later.
    Open,
    Known(u32),
    AtMost(u32),
    /// A natural that needs at most this many bits when present.
    Bits(u32),
    Unknown,
    /// A store at index -1 writes the length word.
    Header,
}
use Size::{AtMost, Bits, Header, Known, Open, Unknown};

impl Size {
    fn literal(n: i64) -> Self {
        if (0..crate::check::SMALL).contains(&n) {
            Bits(64 - n.leading_zeros())
        } else {
            Unknown
        }
    }

    const fn bits(self) -> u32 {
        match self {
            Known(n) | AtMost(n) => 32 - n.leading_zeros(),
            Bits(n) => n,
            _ => 64,
        }
    }

    pub(super) fn below(self, n: i64) -> bool {
        matches!(self, Known(a) | AtMost(a) if i64::from(a) < n)
    }

    fn join(&mut self, source: Self) -> bool {
        let next = match (*self, source) {
            (Open, size) | (size, Open) => size,
            (a, b) if a == b => a,
            (Known(a) | AtMost(a), Known(b) | AtMost(b)) => AtMost(a.max(b)),
            (Bits(_), b) | (b, Bits(_)) if b.bits() < 64 => Bits(self.bits().max(source.bits())),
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
    Width(Bin, Val, Val),
    Limit(Val),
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
            Self::Limit(x) => match get(x) {
                Open => Open,
                a if a.bits() <= 61 => Bits(a.bits()),
                _ => Unknown,
            },
            Self::Width(op, a, b) => {
                let (a, b) = (get(a), get(b));
                if a == Open || b == Open {
                    return Open;
                }
                let bits = if op == Bin::Mul {
                    a.bits() + b.bits()
                } else {
                    a.bits().max(b.bits()) + 1
                };
                if bits < 61 { Bits(bits) } else { Unknown }
            }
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
    contents: Contents,
    sizes: Vec<Size>,
    sources: Vec<(Val, Source)>,
    rewrites: Vec<(usize, Val)>,
}

impl Lengths {
    /// One last slot joins all writes to lists of naturals. This also
    /// covers aliases through records, nested lists and recursive calls.
    const fn items(&self) -> Val {
        Val::new(self.sizes.len() - 1)
    }

    fn field(&self, repr: Repr, i: usize) -> Val {
        Val::new(self.items().index() - FIELDS + self.contents.slot(repr, i))
    }

    /// Bound the cost of very long call chains. Only a fixed point is safe.
    fn solve(&mut self) -> bool {
        for _ in 0..32 {
            let mut changed = false;
            self.sources.retain(|(v, source)| {
                let mut size = source.size(&self.sizes);
                let old = &mut self.sizes[v.index()];
                // Don't count to 61 bits on a growing recurrence.
                if matches!(source, Source::Width(..)) && *old != Open && old.bits() < size.bits() {
                    size = Unknown;
                }
                changed |= old.join(size);
                *old != Unknown
            });
            if !changed {
                return true;
            }
        }
        false
    }

    /// Only successful jumps supply a number. As in exact arithmetic, a
    /// word in place of a natural must be a length or an index.
    fn natural(&mut self, target: Val, source: Val, ty: Repr) {
        if ty == Repr::WORD {
            self.sizes[target.index()].join(Bits(Range::INDEX.bits()));
        } else if ty.ty() != FAILED {
            self.sources.push((target, Source::Value(source)));
        }
    }

    fn blocks(&mut self, f: Body<'_>, base: usize) {
        let mut blocks = f.blocks.iter().enumerate();
        while let Some((index, block)) = blocks.next() {
            match block.end {
                End::Jump(to, args) => {
                    for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        if matches!(f.repr[p.index()].ty(), NAT | TRY_NAT) {
                            self.natural(p + base, x + base, f.repr[x.index()]);
                        } else if f.repr[p.index()].pointer() {
                            self.sources.push((p + base, Source::Value(x + base)));
                        } else {
                            self.sizes[base + p.index()] = Unknown;
                        }
                    }
                }
                End::Branch(..) => {
                    if let Some((p, a, b)) = minimum(f, index) {
                        self.sources
                            .push((p + base, Source::Min(a + base, b + base)));
                        blocks.nth(1);
                    }
                }
                End::Return(_) => {}
            }
        }
    }

    fn define(&mut self, f: Body<'_>, base: usize, v: Val, inst: Inst) {
        let target = base + v.index();
        let ty = f.repr[v.index()];
        let source = match inst {
            Inst::Field(r, i) if ty == Repr::NAT => {
                Source::Value(self.field(f.repr[r.index()], wide(i)))
            }
            Inst::Read(r, _, i) if ty == Repr::NAT && f.repr[r.index()].packed() => {
                Source::Value(self.field(f.repr[r.index()], usize::from(i)))
            }
            Inst::Length(x) => Source::Value(x + base),
            Inst::Read(x, _, 0) | Inst::MoveItem(x, _)
                if ty == Repr::NAT && f.repr[x.index()].ty() == NATS =>
            {
                Source::Value(self.items())
            }
            Inst::Binary(Bin::Sub | Bin::Div | Bin::Rem | Bin::Shr, a, _) if ty == Repr::NAT => {
                Source::Limit(a + base)
            }
            Inst::Binary(op @ (Bin::Mul | Bin::Add), a, b) if ty == Repr::NAT => {
                Source::Width(op, a + base, b + base)
            }
            Inst::Binary(Bin::To, a, _) if ty == Repr::NAT && f.repr[a.index()] == Repr::WORD => {
                Source::Value(a + base)
            }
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
                self.sizes[target] = self.initial(base, ty, inst);
                return;
            }
        };
        self.sources.push((v + base, source));
    }

    fn initial(&mut self, base: usize, ty: Repr, inst: Inst) -> Size {
        match inst {
            Inst::Num(-1) => Header,
            Inst::Binary(op @ (Bin::Rem | Bin::Shr), _, b) if ty == Repr::WORD => {
                match (op, self.sizes[base + b.index()]) {
                    (Bin::Rem, Known(n)) if n > 0 => Bits(32 - (n - 1).leading_zeros()),
                    (Bin::Shr, Known(n @ 3..64)) => Bits(64 - n),
                    _ => Unknown,
                }
            }
            Inst::Num(n) if ty.exact() || matches!(ty, Repr::NUMERAL | Repr::WORD) => {
                u32::try_from(n).map_or(Unknown, Known)
            }
            Inst::Literal(start, end) => Known(end - start),
            Inst::Store(x, index, ..) if self.sizes[base + index.index()] == Header => {
                self.sizes[base + x.index()] = Unknown;
                Unknown
            }
            _ => Unknown,
        }
    }

    fn write_packed(&mut self, f: Body<'_>, base: usize, code: usize, list: Repr, inst: Inst) {
        match inst {
            Inst::Store(_, _, x, i) | Inst::Replace(_, _, x, i) => {
                let target = self.field(list, usize::from(i));
                if matches!(inst, Inst::Replace(..)) {
                    self.rewrites.push((code, target));
                }
                self.natural(target, x + base, f.repr[x.index()]);
            }
            Inst::Literal(a, b) if a == b => {}
            Inst::Host(host, _) if copies(host) => {}
            _ => {
                for i in 0..list.stride() / 8 {
                    let target = self.field(list, usize::from(i));
                    self.sizes[target.index()] = Unknown;
                }
            }
        }
    }

    /// A record can reach a read through a list, a recursive call or
    /// another record. Include all its constructors in the same proof.
    fn record(&mut self, f: Body<'_>, base: usize, v: Val, args: Args) {
        for (i, &x) in f.args(args).iter().enumerate() {
            let ty = f.repr[x.index()];
            if matches!(ty, Repr::NUMERAL | Repr::WORD) || ty.number() {
                self.natural(self.field(f.repr[v.index()], i), x + base, ty);
            }
        }
    }

    fn write(&mut self, f: Body<'_>, base: usize, code: usize, at: usize) {
        let (v, inst) = f.code[at];
        let list = match inst {
            Inst::Store(x, ..) | Inst::Replace(x, ..) => x,
            Inst::Record(args) => return self.record(f, base, v, args),
            Inst::Literal(..) | Inst::Host(..) => v,
            _ => return,
        };
        let list = f.repr[list.index()];
        if list.packed() {
            return self.write_packed(f, base, code + at, list, inst);
        }
        let t = list.ty();
        if !matches!(payload(t).unwrap_or(t), NATS | NUMS) {
            return;
        }
        let target = self.items();
        let slot = &mut self.sizes[target.index()];
        let x = match inst {
            Inst::Replace(_, index, x, _) if t == NATS => {
                self.rewrites.push((code + at, target));
                if f.repr[x.index()] == Repr::NAT && at_most_index(f, at, index, x) {
                    slot.join(Bits(Range::INDEX.bits()));
                    return;
                }
                x
            }
            Inst::Store(_, _, x, _) | Inst::Replace(_, _, x, _) => x,
            Inst::Host(Host::SetWord, args) => f.args(args)[2],
            Inst::Host(Host::RepeatWord, args) => f.args(args)[0],
            Inst::Literal(start, end) => {
                for &n in &f.literals[wide(start)..wide(end)] {
                    slot.join(Size::literal(n));
                }
                return;
            }
            Inst::Host(host, _) if copies(host) => return,
            _ => {
                *slot = Unknown;
                return;
            }
        };
        self.natural(target, x + base, f.repr[x.index()]);
    }

    fn function(&mut self, fs: &Functions, id: usize, body: usize) {
        let mut callee = 0;
        let f = fs.all.get(body);
        let [base, _, code, ..] = fs.all.start(body);
        if id == 0 || fs.table[id].constant {
            self.sizes[base..base + f.arity()].fill(Unknown);
        }
        for (i, &(v, inst)) in f.code.iter().enumerate() {
            if let Inst::Call(to, args) = inst {
                callee = to.index();
                let to = wide(fs.table[callee].body);
                let target = Val::new(fs.all.start(to)[0]);
                for (j, &x) in f.args(args).iter().enumerate() {
                    if fs.all.get(to).repr[j] == Repr::NAT && f.repr[x.index()] == Repr::WORD {
                        self.sizes[target.index() + j].join(Bits(Range::INDEX.bits()));
                    } else {
                        self.sources.push((target + j, Source::Value(x + base)));
                    }
                }
            }
            self.write(f, base, code, i);
            if v == Val::NONE {
                continue;
            }
            match inst {
                Inst::Global(n) => {
                    let id = fs.constants[usize::from(n) - 1];
                    self.sources.push((v + base, fs.result(id, 0)));
                }
                Inst::Call(..) => self.sources.push((v + base, fs.result(callee, 0))),
                Inst::Result(j) => self.sources.push((v + base, fs.result(callee, wide(j)))),
                _ => {
                    if let Inst::Length(x) = inst {
                        self.rewrites.push((code + i, x + base));
                    }
                    self.define(f, base, v, inst);
                }
            }
        }
        self.blocks(f, base);
    }
}

/// A store runs only if its index fits. In `if x <= i then xs.set(i, x)`,
/// `x` must therefore fit too. Follow the chain of single-entry arms.
fn at_most_index(f: Body<'_>, at: usize, index: Val, x: Val) -> bool {
    if x == index {
        return true;
    }
    let mut block = f.blocks.partition_point(|b| b.range().end <= at);
    while block != 0 {
        let Some((op, a, b, yes, no)) = f.blocks[block - 1].test(f.code) else {
            break;
        };
        if yes.index() != block || yes == no {
            break;
        }
        if matches!(op, Bin::Le | Bin::Lt | Bin::Eq) && (a, b) == (x, index)
            || matches!(op, Bin::Ge | Bin::Gt | Bin::Eq) && (a, b) == (index, x)
        {
            return true;
        }
        block -= 1;
    }
    false
}

// Each item of the result already belonged to a list or comes from an
// explicit store. A new routine that can supply its own items needs a bound.
const fn copies(host: Host) -> bool {
    matches!(
        host,
        Host::Array
            | Host::Append
            | Host::Cons
            | Host::Concat
            | Host::Swap
            | Host::Suffix
            | Host::Sublist
            | Host::Private
            | Host::Sort
            | Host::SortNumbers
            | Host::Flatten
    )
}

// Both arms have a single predecessor, so the two jumps together
// contribute the smaller input to the join.
fn minimum(f: Body<'_>, index: usize) -> Option<(Val, Val, Val)> {
    let (Bin::Lt, a, b, yes, no) = f.blocks[index].test(f.code)? else {
        return None;
    };
    if yes.index() != index + 1 || no.index() != index + 2 {
        return None;
    }
    let End::Jump(left, xs) = f.blocks[index + 1].end else {
        return None;
    };
    let End::Jump(right, ys) = f.blocks[index + 2].end else {
        return None;
    };
    if left == right && f.args(xs) == [a] && f.args(ys) == [b] {
        Some((f.blocks[left.index()].params().next()?, a, b))
    } else {
        None
    }
}

impl Functions {
    /// Every function has a single return. Each result names an existing
    /// value, including the later fields of a tuple returned in registers.
    fn result(&self, id: usize, index: usize) -> Source {
        let body = wide(self.table[id].body);
        let f = self.all.get(body);
        let End::Return(args) = f.blocks.last().unwrap().end else {
            unreachable!()
        };
        Source::Value(f.args(args)[index] + self.all.start(body)[0])
    }

    pub(super) fn sizes(&mut self, types: &crate::check::Types) {
        let count = self.all.all.repr.len() + FIELDS + 1;
        crate::ssa::fits(count);
        let mut lengths = Lengths::default();
        lengths.contents.templates.extend(types.templates());
        lengths.sizes.resize(count, Open);
        lengths.sizes[count - FIELDS - 1..].fill(Bits(0));
        for (id, entry) in self.table.iter().enumerate() {
            lengths.function(self, id, wide(entry.body));
        }
        if lengths.solve() {
            for (i, source) in lengths.rewrites {
                let op = &mut self.all.all.code[i].1;
                match (*op, lengths.sizes[source.index()]) {
                    (Inst::Length(_), Known(n)) => *op = Inst::Num(i64::from(n)),
                    (Inst::Replace(to, at, x, field), Bits(_)) => {
                        *op = Inst::Store(to, at, x, field);
                    }
                    _ => {}
                }
            }
            self.share.contents = lengths.contents;
            self.share.contents.fields.resize(FIELDS, None);
            if let Bits(bits) = lengths.sizes[count - 1] {
                self.share.contents.items = Some(Range::new(0, (1 << bits) - 1));
            }
            for (i, slot) in self.share.contents.fields.iter_mut().enumerate() {
                if let Bits(bits) = lengths.sizes[count - FIELDS - 1 + i] {
                    *slot = Some(Range::new(0, (1 << bits) - 1));
                }
            }
            for entry in &mut self.table {
                let body = wide(entry.body);
                let base = self.all.start(body)[0];
                let f = self.all.get(body);
                for p in f.blocks[0].params().take(64) {
                    if f.repr[p.index()] == Repr::NAT
                        && lengths.sizes[base + p.index()].bits() <= 61
                    {
                        entry.small |= p.bit();
                    }
                }
            }
            self.out.bounds = lengths.sizes;
        }
    }
}
