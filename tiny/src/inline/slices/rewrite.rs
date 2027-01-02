//! Write every function again with the lists that `Flow` found as parts.
use super::super::{Bodies, Body, Function};
use super::late::END;
use super::splits::Split;
use super::{SIZE, START, cuts, list, record};
use crate::ssa::{Args, Bin, Block, End, FunId, Host, Inst, Repr, Ssa, Val, narrow, wide};

/// What a value becomes: a list, where a part of it starts and how long that is. What
/// it doesn't need is missing.
pub(super) type Slice = [Val; 3];

pub(super) const fn whole(v: Val) -> Slice {
    [v, Val::NONE, Val::NONE]
}

fn words(slice: Slice) -> impl Iterator<Item = Val> {
    slice.into_iter().filter(|&v| v != Val::NONE)
}

pub(super) struct Rewriter<'a> {
    pub functions: &'a [Function],
    /// The list and the place that some functions walk from, by their parameters.
    pub walks: &'a [Option<[usize; 2]>],
    pub old: &'a Bodies,
    /// What every value and field needs to say, by its number in `Flow`.
    pub parts: &'a [u8],
    /// Every field that is a part, by its record and number, and what it says.
    pub fields: &'a [(u32, u32, u8)],
    /// Which fields each value has, if it's a record.
    pub kinds: &'a [u32],
    /// The places of the uses that copy a part, and the part. Places and values have
    /// their numbers in `Bodies`.
    pub late: &'a [(u32, u32)],
    /// The parts that the next instruction takes as lists.
    pub lists: Vec<(Val, Slice)>,
    /// The splits in this function that only give the places of their parts.
    pub splits: Vec<Split>,
    pub ssa: Ssa,
    pub names: Vec<Slice>,
    pub f: Body<'a>,
    /// The number of its first value.
    pub start: usize,
}

impl<'a> Rewriter<'a> {
    /// Write function `n`, or only its parameters if nothing calls it.
    pub(super) fn function(&mut self, n: usize, called: bool) {
        self.f = self.old.get(n);
        self.start = self.old.start(n)[0];
        let f = self.f;
        self.splits = f.splits();
        self.ssa.clear();
        self.ssa.literals.extend_from_slice(f.literals);
        self.names.clear();
        self.names.resize(f.repr.len(), whole(Val::NONE));
        let [_, first, start, ..] = self.old.start(n);
        let count = if called { f.blocks.len() } else { 1 };
        for (i, block) in f.blocks[..count].iter().enumerate() {
            let params = narrow(self.ssa.repr.len());
            for p in block.params() {
                let first = self.value(f.repr[p.index()]);
                self.names[p.index()] = self.others(self.needs(p), first, |_| None);
            }
            let params = params..narrow(self.ssa.repr.len());
            let code = narrow(self.ssa.code.len());
            let end = if called {
                self.block(block, start, END + narrow(first + i))
            } else {
                End::Return(Args::default())
            };
            self.ssa.blocks.push(Block {
                params,
                code: code..narrow(self.ssa.code.len()),
                end,
            });
        }
        if called {
            for &(status, field) in f.absent {
                let pair = (self.name(status), self.name(field));
                self.ssa.absent.push(pair);
            }
        }
    }

    /// Write the code of a block and return its end, with the places of both.
    fn block(&mut self, block: &Block, start: usize, last: u32) -> End {
        for at in block.range() {
            let (v, inst) = self.f.code[at];
            self.copy(narrow(start + at));
            self.instruction(v, inst);
            self.restore();
        }
        self.copy(last);
        let end = self.end(block.end);
        self.restore();
        end
    }

    /// Make lists of the parts that the instruction at this place needs as lists.
    fn copy(&mut self, at: u32) {
        let first = self.late.partition_point(|l| l.0 < at);
        for &(_, x) in self.late[first..].iter().take_while(|l| l.0 == at) {
            let v = Val::new(wide(x) - self.start);
            let part = self.names[v.index()];
            let list = self.listed(part, self.f.repr[v.index()]);
            self.lists.push((v, part));
            self.names[v.index()] = whole(list);
        }
    }

    fn restore(&mut self) {
        for (v, part) in self.lists.drain(..) {
            self.names[v.index()] = part;
        }
    }

    fn end(&mut self, end: End) -> End {
        match end {
            End::Return(args) => End::Return(self.arguments(args)),
            End::Jump(to, args) => {
                let params = self.start + wide(self.f.blocks[to.index()].params.start);
                End::Jump(to, self.passed(args, params))
            }
            End::Branch(v, yes, no) => End::Branch(self.name(v), yes, no),
        }
    }

    pub(super) fn part(&self, v: Val) -> bool {
        self.needs(v) != 0
    }

    fn needs(&self, v: Val) -> u8 {
        self.parts[self.start + v.index()]
    }

    pub(super) fn name(&self, v: Val) -> Val {
        self.names[v.index()][0]
    }

    pub(super) fn args(&self, args: Args) -> &'a [Val] {
        &self.f.operands[args.range()]
    }

    fn value(&mut self, repr: Repr) -> Val {
        self.ssa.repr.push(repr);
        Val::new(self.ssa.repr.len() - 1)
    }

    pub(super) fn push(&mut self, inst: Inst, repr: Repr) -> Val {
        let v = self.value(repr);
        self.ssa.code.push((v, inst));
        v
    }

    pub(super) fn word(&mut self, op: Bin, a: Val, b: Val) -> Val {
        self.push(Inst::Binary(op, a, b), Repr::WORD)
    }

    /// What to pass for these values.
    fn arguments(&mut self, args: Args) -> Args {
        let values = self.args(args).iter();
        let words = values.flat_map(|x| words(self.names[x.index()]));
        self.ssa.arguments(words)
    }

    /// What to pass for these values to the parameters from `first`.
    fn passed(&mut self, args: Args, first: usize) -> Args {
        let start = self.ssa.operands.len();
        for (i, &x) in self.args(args).iter().enumerate() {
            let part = self.take(x, self.parts[first + i]);
            self.ssa.operands.extend(words(part));
        }
        Args::new(start..self.ssa.operands.len())
    }

    /// Say all of this about a list or a part.
    pub(super) fn take(&mut self, x: Val, needs: u8) -> Slice {
        let [list, mut start, mut size] = self.names[x.index()];
        if needs & SIZE != 0 {
            size = self.size(x);
        }
        if needs & START != 0 && start == Val::NONE {
            start = self.push(Inst::Num(0), Repr::WORD);
        }
        [list, start, size]
    }

    /// The words of `v` after the first. `inst` makes each from its number, if it isn't
    /// a parameter.
    fn others(&mut self, needs: u8, first: Val, inst: impl Fn(u32) -> Option<Inst>) -> Slice {
        let mut i = 0;
        let [start, size] = [START, SIZE].map(|part| {
            if needs & part == 0 {
                return Val::NONE;
            }
            i += 1;
            let v = self.value(Repr::WORD);
            self.ssa.code.extend(inst(i).map(|inst| (v, inst)));
            v
        });
        [first, start, size]
    }

    /// A number of items, which fits in a word whatever type it has.
    fn index(&mut self, v: Val) -> Val {
        let v = self.name(v);
        if matches!(self.ssa.repr[v.index()], Repr::WORD | Repr::NUMERAL) {
            v
        } else {
            self.word(Bin::To, v, v)
        }
    }

    /// The place `n` items after the start of `v`, in the list it's from.
    fn after(&mut self, v: Val, n: Val) -> Val {
        let start = self.names[v.index()][1];
        let zero = |v| matches!(self.ssa.earlier(v), Some(Inst::Num(0)));
        if start == Val::NONE || zero(start) {
            n
        } else if zero(n) {
            start
        } else {
            self.word(Bin::Add, start, n)
        }
    }

    fn size(&mut self, v: Val) -> Val {
        let [list, start, size] = self.names[v.index()];
        if size != Val::NONE {
            return size;
        }
        let size = self.push(Inst::Length(list), Repr::WORD);
        if start == Val::NONE {
            size
        } else {
            self.word(Bin::Sub, size, start)
        }
    }

    /// Take a part of a list. One that has to be a list gets a new one.
    fn cut(&mut self, v: Val, op: Host, args: &[Val]) -> Slice {
        let (x, mut n) = (args[0], self.index(args[1]));
        let (list, needs) = (self.name(x), self.needs(v));
        let ends = self.needs(x) & SIZE == 0;
        let mut count = args.get(2).map(|&count| self.index(count));
        // The runtime stops at the end of the list, which can be after that of a part.
        if op == Host::Sublist && !(needs == 0 && ends) {
            let size = self.size(x);
            n = self.word(Bin::Min, n, size);
            let rest = self.word(Bin::Sub, size, n);
            count = count.map(|count| self.word(Bin::Min, count, rest));
        }
        let start = match op {
            Host::Prefix => self.names[x.index()][1],
            _ => self.after(x, n),
        };
        let repr = self.f.repr[v.index()];
        if op == Host::Suffix && needs == 0 && ends {
            let args = self.ssa.arguments([list, start]);
            return whole(self.push(Inst::Host(op, args), repr));
        }
        let size = match op {
            _ if needs != 0 && needs & SIZE == 0 => Val::NONE,
            Host::Prefix => n,
            Host::Suffix => {
                let size = self.size(x);
                self.word(Bin::Sub, size, n)
            }
            _ => count.unwrap(),
        };
        let start = match start {
            Val::NONE if needs == 0 || needs & START != 0 => self.push(Inst::Num(0), Repr::NUMERAL),
            start => start,
        };
        if needs != 0 {
            return [list, start, size];
        }
        let args = self.ssa.arguments([list, start, size]);
        whole(self.push(Inst::Host(Host::Sublist, args), repr))
    }

    fn instruction(&mut self, v: Val, inst: Inst) {
        let repr = self.f.repr.get(v.index()).copied().unwrap_or_default();
        let slice = match inst {
            _ if let Some(slice) = self.split(v, inst) => slice,
            Inst::Length(x) if self.part(x) => whole(self.size(x)),
            Inst::Host(op, args) if cuts(op) && (self.part(v) || self.part(self.args(args)[0])) => {
                self.cut(v, op, self.args(args))
            }
            Inst::Call(to, args) => {
                let args = self.call(to, args);
                let first = self.push(Inst::Call(to, args), repr);
                let part = self.others(self.result(to), first, |i| Some(Inst::Result(i)));
                self.copied(v, part)
            }
            Inst::Field(x, i) if record(self.f.repr[x.index()]).is_some() => {
                // An unreachable arm can read a number where the only
                // constructor left in the program stores a slice.
                let needs = if list(repr) {
                    self.field_needs(x, i)
                } else {
                    0
                };
                let (x, i) = (self.name(x), self.field(x, i));
                let first = self.push(Inst::Field(x, i), repr);
                let part = self.others(needs, first, |n| Some(Inst::Field(x, i + n)));
                self.copied(v, part)
            }
            inst => {
                let inst = self.renamed(inst, v);
                if v == Val::NONE {
                    self.ssa.code.push((v, inst));
                    return;
                }
                whole(self.push(inst, repr))
            }
        };
        self.names[v.index()] = slice;
    }

    /// What the result of a function says, if it's a part.
    fn result(&self, to: FunId) -> u8 {
        let body = wide(self.functions[to.index()].body);
        let f = self.old.get(body);
        match f.blocks.last().map(|b| b.end) {
            Some(End::Return(results)) if let &[r] = f.args(results) => {
                self.parts[self.old.start(body)[0] + r.index()]
            }
            _ => 0,
        }
    }

    fn field_needs(&self, x: Val, i: u32) -> u8 {
        let key = (self.kinds[self.start + x.index()], i);
        let found = self.fields.binary_search_by_key(&key, |f| (f.0, f.1));
        found.map_or(0, |at| self.fields[at].2)
    }

    /// A part that `v` is, or the list for it if that has to be one.
    pub(super) fn copied(&mut self, v: Val, part: Slice) -> Slice {
        if self.part(v) {
            return part;
        }
        let list = self.listed(part, self.f.repr[v.index()]);
        whole(list)
    }

    /// A list with the items of a part, which is new unless the part has them all.
    fn listed(&mut self, [list, mut start, size]: Slice, repr: Repr) -> Val {
        if start == Val::NONE && size == Val::NONE {
            return list;
        }
        if size == Val::NONE {
            let args = self.ssa.arguments([list, start]);
            return self.push(Inst::Host(Host::Suffix, args), repr);
        }
        if start == Val::NONE {
            start = self.push(Inst::Num(0), Repr::NUMERAL);
        }
        let args = self.ssa.arguments([list, start, size]);
        self.push(Inst::Host(Host::Sublist, args), repr)
    }

    /// Compare a part with another list. If that's a part too, it gets a new one.
    fn equal(&mut self, a: Val, b: Val) -> Inst {
        let other = if self.part(b) {
            self.listed(self.names[b.index()], self.f.repr[b.index()])
        } else {
            self.name(b)
        };
        let [list, start, size] = self.take(a, START | SIZE);
        let args = self.ssa.arguments([list, start, size, other]);
        Inst::Host(Host::EqualPart, args)
    }

    /// Compare a part of what can be a part itself.
    fn equal_later(&mut self, args: Args) -> Inst {
        let &[x, at, n, y] = self.args(args) else {
            unreachable!()
        };
        let at = self.after(x, self.name(at));
        let args = [self.name(x), at, self.name(n), self.name(y)];
        Inst::Host(Host::EqualPart, self.ssa.arguments(args))
    }

    /// An instruction that has one result either way.
    fn renamed(&mut self, mut inst: Inst, v: Val) -> Inst {
        let record = || record(self.f.repr[v.index()]).is_some();
        match inst {
            Inst::Read(x, at, i) => {
                let at = self.after(x, self.name(at));
                return Inst::Read(self.name(x), at, i);
            }
            Inst::Host(Host::EqualWords, args)
                if let &[a, b] = self.args(args)
                    && (self.part(a) || self.part(b)) =>
            {
                return if self.part(a) {
                    self.equal(a, b)
                } else {
                    self.equal(b, a)
                };
            }
            Inst::Host(Host::Concat, args)
                if let &[a, b] = self.args(args)
                    && self.part(b) =>
            {
                let [list, start, size] = self.take(b, START | SIZE);
                let args = [self.name(a), list, start, size];
                return Inst::Host(Host::ConcatPart, self.ssa.arguments(args));
            }
            Inst::Host(Host::EqualPart, args) => return self.equal_later(args),
            Inst::Record(args) if record() => {
                return Inst::Record(self.record(v, args));
            }
            Inst::Literal(from, to) if record() => return self.literal(v, from, to),
            _ => {}
        }
        if let Some(args) = inst.args() {
            *args = self.arguments(*args);
        } else {
            inst.rename(|x| self.names[x.index()][0]);
        }
        inst
    }

    /// A record of constants. Only its first word can be more than the zero of a missing
    /// field, if any of its fields is a part.
    fn literal(&mut self, v: Val, from: u32, to: u32) -> Inst {
        let size = self.field(v, to - from);
        if size == to - from {
            return Inst::Literal(from, to);
        }
        let start = self.ssa.literals.len();
        self.ssa.literals.push(self.f.literals[wide(from)]);
        self.ssa.literals.resize(start + wide(size), 0);
        Inst::Literal(narrow(start), narrow(start) + size)
    }

    /// What to pass to a function. One that walks a list from a place takes the list
    /// that a part is from and a later place.
    fn call(&mut self, to: FunId, args: Args) -> Args {
        let first = self.old.start(wide(self.functions[to.index()].body))[0];
        let values = self.args(args);
        let Some([list, place]) = self.walks[to.index()]
            .filter(|walk| self.part(values[walk[0]]) && self.parts[first + walk[0]] == 0)
        else {
            return self.passed(args, first);
        };
        let at = self.after(values[list], self.name(values[place]));
        let start = self.ssa.operands.len();
        for (i, &x) in values.iter().enumerate() {
            let part = match i {
                _ if i == list => whole(self.name(x)),
                _ if i == place => whole(at),
                _ => self.take(x, self.parts[first + i]),
            };
            self.ssa.operands.extend(words(part));
        }
        Args::new(start..self.ssa.operands.len())
    }

    /// Where the new record has field `i`.
    fn field(&self, x: Val, i: u32) -> u32 {
        let kind = self.kinds[self.start + x.index()];
        let first = self.fields.partition_point(|f| *f < (kind, 0, 0));
        let before = self.fields[first..].iter();
        let before = before.take_while(|f| (f.0, f.1) < (kind, i));
        i + before.map(|f| f.2.count_ones() - 1).sum::<u32>()
    }

    /// The fields of a record. A constructor without one has zeros there.
    fn record(&mut self, v: Val, args: Args) -> Args {
        let kind = self.kinds[self.start + v.index()];
        let first = self.fields.partition_point(|f| *f < (kind, 0, 0));
        let mut parts = self.fields[first..].iter().take_while(|f| f.0 == kind);
        let mut part = parts.next();
        let start = self.ssa.operands.len();
        for (i, &x) in (0..).zip(self.args(args)) {
            let Some(&(.., needs)) = part.filter(|f| f.1 == i) else {
                let x = self.name(x);
                self.ssa.operands.push(x);
                continue;
            };
            part = parts.next();
            if self.f.repr[x.index()] == Repr::MISSING {
                let zeros = (0..needs.count_ones()).map(|_| self.names[x.index()][0]);
                self.ssa.operands.extend(zeros);
            } else {
                let x = self.take(x, needs);
                self.ssa.operands.extend(words(x));
            }
        }
        Args::new(start..self.ssa.operands.len())
    }
}
