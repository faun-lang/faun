//! Write every function again with records as plain fields.
use super::few::Few;
use super::layout::{Layout, Layouts, leaf, results};
use crate::check::{BOOL, F64, FAILED, NUM, TUPLES, Ty, U8, U64, integer, item, payload};
use crate::share::managed;
use crate::ssa::{Args, Bin, Block, BlockId, End, Host, Inst, Repr, Ssa, Val, narrow, wide};
use rustc_hash::FxHashMap;

/// The type of a record in memory that has the words of a constant.
const CONSTANT: Repr = Repr::of(TUPLES);

/// What a function takes and returns.
pub(super) struct Signature {
    params: Vec<Ty>,
    results: Vec<Ty>,
    /// Whether it takes or returns records.
    records: bool,
}

/// The signature of each function by its number.
pub(super) type Signatures = FxHashMap<usize, Signature>;

pub(super) fn signatures(program: &[(usize, Ssa)]) -> Signatures {
    let signature = |f: &Ssa| {
        let types = |v: Val| f.repr[v.index()].ty();
        let params: Vec<_> = f.blocks[0].params().map(types).collect();
        let results: Vec<_> = results(f).iter().map(|&v| types(v)).collect();
        let mut all = params.iter().chain(&results);
        Signature {
            records: all.any(|&t| leaf(t).is_some()),
            params,
            results,
        }
    };
    let all = program.iter().map(|(id, f)| (*id, signature(f)));
    all.collect()
}

/// The words of one value of the old function, in `Writer::words`.
#[derive(Clone, Copy, Default)]
struct Bundle {
    ty: Ty,
    at: usize,
    len: usize,
}

pub(super) struct Writer<'a> {
    layouts: &'a Layouts,
    functions: &'a Signatures,
    constants: Vec<Ty>,
    out: Ssa,
    words: Vec<Val>,
    /// The arguments of one jump or call.
    args: Vec<Val>,
    names: Vec<Bundle>,
    /// Where each block of the old function starts.
    starts: Vec<BlockId>,
    /// The instruction that defines each value of the old function.
    definitions: Vec<Option<usize>>,
    /// The closest block of the old function that every path to a block goes through.
    dominators: Vec<usize>,
    block: usize,
    /// The first word of an item, by the index and the size of the item, and the
    /// block that computes it.
    firsts: FxHashMap<(Val, usize), (usize, Val)>,
    /// The items that a block reads, which are in the list.
    read: FxHashMap<(Val, Val), usize>,
    /// The values of the new function that are numbers.
    numbers: FxHashMap<Val, i64>,
}

impl<'a> Writer<'a> {
    pub(super) fn new(
        layouts: &'a Layouts,
        functions: &'a Signatures,
        program: &[(usize, Ssa)],
    ) -> Self {
        let constants = program.iter().filter(|(_, f)| f.constant);
        let constants = constants.map(|(id, _)| functions[id].results[0]);
        Self {
            layouts,
            constants: constants.collect(),
            functions,
            out: Ssa::default(),
            words: vec![],
            args: vec![],
            names: vec![],
            starts: vec![],
            definitions: vec![],
            dominators: vec![],
            block: 0,
            firsts: FxHashMap::default(),
            read: FxHashMap::default(),
            numbers: FxHashMap::default(),
        }
    }

    /// Whether a function or one that it calls has records.
    pub(super) fn changes(&self, f: &Ssa) -> bool {
        f.repr.iter().any(|r| leaf(r.ty()).is_some())
            || f.code.iter().any(|(_, inst)| {
                matches!(inst, Inst::Call(to, _) if self.functions[&to.index()].records)
            })
    }

    pub(super) fn function(&mut self, id: usize, f: &Ssa) -> Ssa {
        self.out = Ssa {
            literals: f.literals.clone(),
            constant: f.constant,
            framed: f.framed,
            ..Ssa::default()
        };
        self.out.reserve(f.repr.len() * 2);
        self.words.clear();
        self.names.clear();
        self.names.resize(f.repr.len(), Bundle::default());
        self.starts.clear();
        self.firsts.clear();
        self.read.clear();
        self.numbers.clear();
        self.dominate(f);
        self.definitions.clear();
        self.definitions.resize(f.repr.len(), None);
        for (i, &(v, _)) in f.code.iter().enumerate() {
            self.definitions[v.index()] = Some(i);
        }
        for (i, block) in f.blocks.iter().enumerate() {
            self.block = i;
            self.enter(f, block);
            for j in block.range() {
                self.instruction(f, j);
            }
            let end = match block.end {
                End::Branch(test, yes, no) => End::Branch(self.one(test), yes, no),
                End::Jump(to, args) => {
                    let params = f.blocks[to.index()].params();
                    let types = params.map(|p| f.repr[p.index()].ty());
                    End::Jump(to, self.pass(f.args(args), types))
                }
                End::Return(args) => {
                    let types = &self.functions[&id].results;
                    let mut words = self.pass(f.args(args), types.iter().copied());
                    if f.constant && words.len() > 1 {
                        let record = self.push(Inst::Record(words), CONSTANT);
                        words = self.out.arguments([record]);
                    }
                    End::Return(words)
                }
            };
            self.end(end, !block.code.is_empty());
        }
        self.close();
        self.targets();
        std::mem::take(&mut self.out)
    }

    /// Find the dominators of all blocks.
    fn dominate(&mut self, f: &Ssa) {
        let found = &mut self.dominators;
        found.clear();
        found.resize(f.blocks.len(), usize::MAX);
        found[0] = 0;
        for (i, block) in f.blocks.iter().enumerate() {
            match block.end {
                End::Jump(to, _) if to.index() > i => {
                    let (mut a, mut b) = (i, found[to.index()]);
                    while a != b && b != usize::MAX {
                        if a > b {
                            a = found[a];
                        } else {
                            b = found[b];
                        }
                    }
                    found[to.index()] = a;
                }
                End::Branch(_, yes, no) => {
                    found[yes.index()] = i;
                    found[no.index()] = i;
                }
                _ => {}
            }
        }
    }

    fn dominates(&self, a: usize) -> bool {
        let mut b = self.block;
        while b > a {
            b = self.dominators[b];
        }
        a == b
    }

    fn enter(&mut self, f: &Ssa, block: &Block) {
        let ty = |p: Val| f.repr[p.index()].ty();
        let layouts = self.layouts;
        let mut first = self.start(block.params().flat_map(|p| layouts.words(ty(p))));
        self.starts.push(BlockId::new(self.out.blocks.len() - 1));
        for p in block.params() {
            let len = layouts.words(ty(p)).len();
            self.names[p.index()] = self.bundle(ty(p), (0..len).map(|i| first + i));
            first = first + len;
        }
    }

    fn start(&mut self, params: impl IntoIterator<Item = Repr>) -> Val {
        self.close();
        let first = self.out.repr.len();
        self.out.repr.extend(params);
        let code = narrow(self.out.code.len());
        self.out.blocks.push(Block {
            params: narrow(first)..narrow(self.out.repr.len()),
            code: code..code,
            end: End::Return(Args::default()),
        });
        Val::new(first)
    }

    fn close(&mut self) {
        let end = narrow(self.out.code.len());
        if let Some(block) = self.out.blocks.last_mut() {
            block.code.end = end;
        }
    }

    /// End a block. One without instructions only passes its parameters on, so
    /// the target can skip it. If a later block can read them, a number that
    /// nothing uses prevents that.
    fn end(&mut self, end: End, read: bool) {
        let block = self.out.blocks.last_mut().unwrap();
        block.end = end;
        if read && !block.params.is_empty() && block.range().start == self.out.code.len() {
            self.number(0);
        }
    }

    /// Correct the jumps between blocks of the old function, one of which can have
    /// become several. The last of those has its end.
    fn targets(&mut self) {
        let ends = self.starts[1..].iter().map(|b| b.index());
        for next in ends.chain([self.out.blocks.len()]) {
            match &mut self.out.blocks[next - 1].end {
                End::Jump(to, _) => *to = self.starts[to.index()],
                End::Branch(_, yes, no) => {
                    *yes = self.starts[yes.index()];
                    *no = self.starts[no.index()];
                }
                End::Return(_) => {}
            }
        }
    }

    fn push(&mut self, inst: Inst, repr: Repr) -> Val {
        let v = Val::new(self.out.repr.len());
        self.out.repr.push(repr);
        self.out.code.push((v, inst));
        if let Inst::Num(n) = inst {
            self.numbers.insert(v, n);
        }
        v
    }

    fn number(&mut self, n: i64) -> Val {
        self.push(Inst::Num(n), Repr::NUMERAL)
    }

    /// What a word holds if nothing reads it.
    fn nothing(&mut self, r: Repr) -> Val {
        let r = if managed(r.ty()) { r.borrowed() } else { r };
        self.push(Inst::Num(0), r)
    }

    fn host(&mut self, op: Host, args: &[Val], repr: Repr) -> Val {
        let args = self.out.arguments(args.iter().copied());
        self.push(Inst::Host(op, args), repr)
    }

    fn bundle(&mut self, ty: Ty, words: impl IntoIterator<Item = Val>) -> Bundle {
        let at = self.words.len();
        self.words.extend(words);
        let len = self.words.len() - at;
        Bundle { ty, at, len }
    }

    fn words(&self, b: Bundle) -> Few<Val> {
        Few::of(&self.words[b.at..b.at + b.len], Val::NONE)
    }

    /// The word that stands for a value. For a result it says if there is an error.
    fn word(&mut self, b: Bundle) -> Val {
        if self.layouts.flat(b.ty).is_some() && payload(b.ty).is_none() {
            return self.number(0);
        }
        let (error, _) = self.layouts.error(b.ty);
        self.words[b.at + error]
    }

    fn one(&mut self, v: Val) -> Val {
        self.word(self.names[v.index()])
    }

    /// Use a word as another type that has the same bits.
    fn like(&mut self, v: Val, r: Repr) -> Val {
        let from = self.out.repr[v.index()];
        let (a, b) = (from.ty(), r.ty());
        let constant = self.numbers.get(&v).copied();
        let same = match b {
            _ if a == b => true,
            F64 => false,
            _ if managed(b) || payload(b).is_some() => a != F64,
            BOOL | U8..=U64 => a == NUM || constant.is_some(),
            _ => integer(a) || a == BOOL || constant.is_some(),
        };
        if same {
            return v;
        }
        if let Some(n) = constant {
            return self.push(Inst::Num(n), r);
        }
        if from.number() && r.number() {
            return self.push(Inst::Binary(Bin::To, v, v), r);
        }
        let zero = self.number(0);
        self.push(Inst::Binary(Bin::Xor, v, zero), r)
    }

    /// A value as one of type `to`.
    fn convert(&mut self, b: Bundle, to: Ty) -> Bundle {
        let layouts = self.layouts;
        let Some(layout) = layouts.flat(to) else {
            let word = self.word(b);
            return self.bundle(to, [word]);
        };
        let (error, front) = layouts.error(to);
        let mut words = self.words(b);
        let class = |t: Ty| layouts.normal(payload(t).unwrap_or(t));
        if layouts.flat(b.ty).is_none() || class(b.ty) != class(to) {
            // Only an error can become a record of another type.
            let mut word = self.word(b);
            if !matches!(self.out.repr[word.index()].ty(), FAILED | NUM) {
                word = self.push(Inst::Binary(Bin::To, word, word), Repr::of(FAILED));
            }
            words = Few::new(Val::NONE);
            for (i, r) in layouts.words(to).into_iter().enumerate() {
                let fails = payload(r.ty()).is_some() || i == error && payload(to).is_some();
                words.push(if fails { word } else { self.nothing(r) });
            }
            return self.bundle(to, words);
        }
        match (payload(b.ty), payload(to)) {
            (None, Some(_)) if front => {
                let good = self.push(Inst::Num(0), Repr::of(FAILED));
                words.insert_first(good);
            }
            (Some(_), None) if front => {
                words.remove_first();
            }
            (Some(_), None) => words[error] = self.like(words[error], layout.slots[error]),
            _ => return Bundle { ty: to, ..b },
        }
        self.bundle(to, words)
    }

    /// The words of these values as others of these types.
    fn pass(&mut self, values: &[Val], types: impl Iterator<Item = Ty>) -> Args {
        self.args.clear();
        for (&v, t) in values.iter().zip(types) {
            let b = self.convert(self.names[v.index()], t);
            self.args.extend_from_slice(&self.words[b.at..b.at + b.len]);
        }
        self.out.arguments(self.args.iter().copied())
    }

    /// The words of a record with these fields.
    fn fields(&mut self, layout: &Layout, args: &[Bundle]) -> Vec<Val> {
        let mut words = vec![None; layout.slots.len()];
        for (i, &b) in args.iter().enumerate() {
            for place in self.layouts.places(layout, i, b.ty) {
                let part = self.convert(b, place.ty);
                let types = self.layouts.words(place.ty);
                for (k, (v, r)) in self.words(part).into_iter().zip(types).enumerate() {
                    words[place.at + k] = Some(self.like(v, r));
                }
            }
        }
        words
            .into_iter()
            .zip(&layout.slots)
            .map(|(v, &r)| v.unwrap_or_else(|| self.nothing(r)))
            .collect()
    }

    /// Make a record of type `t`.
    fn record(&mut self, repr: Repr, args: &[Bundle]) -> Bundle {
        let t = repr.ty();
        let layouts = self.layouts;
        let layout = layouts.record(t);
        let words = self.fields(layout, args);
        if layouts.flat(t).is_some() {
            let b = self.bundle(payload(t).unwrap_or(t), words);
            return self.convert(b, t);
        }
        // Some variants need less memory.
        let last = args.len().checked_sub(1).map_or(0, |_| {
            let ends = (0..args.len()).flat_map(|i| layouts.places(layout, i, args[i].ty));
            ends.map(|p| p.at + p.len).max().unwrap_or(0)
        });
        let args = self.out.arguments(words[..last].iter().copied());
        let v = self.push(Inst::Record(args), layouts.whole(repr));
        self.bundle(t, [v])
    }

    fn field(&mut self, repr: Repr, x: Val, i: u32) -> Bundle {
        let t = repr.ty();
        let layouts = self.layouts;
        let b = self.names[x.index()];
        let layout = layouts.record(b.ty);
        let place = layouts.place_of(layout, wide(i), t);
        let types = layouts.words(place.ty);
        let mut words = Few::new(Val::NONE);
        if layouts.flat(b.ty).is_some() {
            let (_, front) = layouts.error(b.ty);
            let from = b.at + place.at + usize::from(front && payload(b.ty).is_some());
            for (k, &r) in types.iter().enumerate() {
                words.push(self.like(self.words[from + k], r));
            }
        } else {
            let x = self.words[b.at];
            let one = types.len() == 1 && layouts.flat(t).is_none();
            for (k, &r) in types.iter().enumerate() {
                let r = if one { layouts.whole(repr) } else { r };
                words.push(self.push(Inst::Field(x, narrow(place.at + k)), r));
            }
            if one {
                return self.bundle(t, words);
            }
        }
        let part = self.bundle(place.ty, words);
        let part = self.convert(part, t);
        if part.len == 1 && layouts.flat(t).is_none() {
            let word = self.like(self.words[part.at], layouts.whole(repr));
            return self.bundle(t, [word]);
        }
        part
    }

    /// The record that each item of a list is, if it's plain fields.
    fn item(&self, list: Ty) -> Option<Ty> {
        item(payload(list).unwrap_or(list)).filter(|&t| self.layouts.flat(t).is_some())
    }

    /// The first word of an item of a list.
    fn first(&mut self, f: &Ssa, at: Val, size: usize) -> Val {
        if size == 1 {
            return self.one(at);
        }
        let n = i64::try_from(size).unwrap();
        if let Some(Inst::Num(i)) = self.definitions[at.index()].map(|i| f.code[i].1) {
            return self.number(i * n);
        }
        if let Some(&(block, first)) = self.firsts.get(&(at, size))
            && self.dominates(block)
        {
            return first;
        }
        let index = self.one(at);
        let index = self.like(index, Repr::WORD);
        let n = self.number(n);
        let first = self.push(Inst::Binary(Bin::Mul, index, n), Repr::WORD);
        self.firsts.insert((at, size), (self.block, first));
        first
    }

    fn read(&mut self, f: &Ssa, list: Val, at: Val, item: Ty) -> Bundle {
        let known = self.read.get(&(list, at));
        if !known.is_some_and(|&block| self.dominates(block)) {
            self.read.insert((list, at), self.block);
        }
        let layouts = self.layouts;
        let slots = &layouts.flat(item).unwrap().slots;
        let first = self.first(f, at, slots.len());
        let list = self.one(list);
        let mut words = Few::new(Val::NONE);
        for (k, &r) in (0..).zip(slots) {
            words.push(self.push(Inst::Read(list, first, k), r));
        }
        self.bundle(item, words)
    }

    /// Write these words of an item.
    fn write(&mut self, list: Val, first: Val, words: impl IntoIterator<Item = (u8, Val)>) {
        for (k, v) in words {
            self.push(Inst::Store(list, first, v, k), Repr::WORD);
        }
    }

    fn numbered(&self, b: Bundle) -> impl Iterator<Item = (u8, Val)> + use<> {
        (0..).zip(self.words(b))
    }

    /// Replace an item of a list, if the index isn't too large.
    fn set(&mut self, f: &Ssa, args: &[Val], repr: Repr, item: Ty) -> Val {
        let &[from, at, x] = args else { unreachable!() };
        let known = self.read.get(&(from, at));
        let known = known.is_some_and(|&block| self.dominates(block));
        let whole = self.layouts.whole(repr);
        let b = self.convert(self.names[x.index()], item);
        let first = self.first(f, at, b.len);
        let (list, at) = (self.one(from), self.one(at));
        // A word that comes from the same place is already there.
        let there = |k: u8, v: Val| {
            let read = |c: &&(Val, Inst)| c.0 == v;
            let read = self.out.code.iter().rev().take(64).find(read);
            matches!(read, Some((_, Inst::Read(x, i, j))) if (*x, *i, *j) == (list, first, k))
        };
        let words = self.numbered(b);
        let changed: Vec<_> = words.filter(|&(k, v)| !there(k, v)).collect();
        if changed.is_empty() {
            return list;
        }
        let next = self.out.blocks.len();
        if !known {
            let size = self.push(Inst::Length(list), Repr::WORD);
            let test = self.push(Inst::Binary(Bin::Lt, at, size), Repr::BOOL);
            let [yes, no] = [next, next + 1].map(BlockId::new);
            self.end(End::Branch(test, yes, no), true);
            self.start([]);
        }
        let new = self.host(Host::Private, &[list], whole);
        for (k, v) in changed {
            let t = self.layouts.flat(item).unwrap().slots[usize::from(k)];
            let inst = if t.pointer() || t.number() {
                Inst::Replace(new, first, v, k)
            } else {
                Inst::Store(new, first, v, k)
            };
            self.push(inst, Repr::WORD);
        }
        if known {
            return new;
        }
        let join = BlockId::new(next + 2);
        let args = self.out.arguments([new]);
        self.end(End::Jump(join, args), false);
        self.start([]);
        let args = self.out.arguments([list]);
        self.end(End::Jump(join, args), false);
        let result = self.start([whole]);
        self.number(0);
        result
    }

    /// Make a list that has the same item several times.
    fn repeat(&mut self, args: &[Val], repr: Repr, item: Ty) -> Val {
        let &[x, count] = args else { unreachable!() };
        let whole = self.layouts.whole(repr);
        let b = self.convert(self.names[x.index()], item);
        let count = self.one(count);
        if b.len == 1 {
            return self.host(Host::RepeatWord, &[self.words[b.at], count], whole);
        }
        let list = self.host(Host::Array, &[count], whole);
        let zero = self.number(0);
        let header = self.out.blocks.len();
        let [header, body, done] = [header, header + 1, header + 2].map(BlockId::new);
        let args = self.out.arguments([zero]);
        self.end(End::Jump(header, args), true);
        let i = self.start([Repr::WORD]);
        let test = self.push(Inst::Binary(Bin::Lt, i, count), Repr::BOOL);
        self.end(End::Branch(test, body, done), false);
        self.start([]);
        let size = self.number(i64::try_from(b.len).unwrap());
        let first = self.push(Inst::Binary(Bin::Mul, i, size), Repr::WORD);
        self.write(list, first, self.numbered(b));
        let one = self.number(1);
        let next = self.push(Inst::Binary(Bin::Add, i, one), Repr::WORD);
        let args = self.out.arguments([next]);
        self.end(End::Jump(header, args), false);
        self.start([]);
        list
    }

    fn call(&mut self, f: &Ssa, j: usize) {
        let (v, Inst::Call(to, args)) = f.code[j] else {
            unreachable!()
        };
        let Signature {
            params, results, ..
        } = &self.functions[&to.index()];
        let args = self.pass(f.args(args), params.iter().copied());
        let after = &f.code[j + 1..];
        let more = after.iter().take_while(|c| matches!(c.1, Inst::Result(_)));
        let more = more.count();
        let layouts = self.layouts;
        let mut bundles = vec![];
        let mut n = 0;
        for (i, &t) in results.iter().enumerate() {
            let own = (i <= more).then(|| f.repr[v.index() + i]);
            let mut words = layouts.words(t);
            // A caller can know more about the type than the function.
            if let ([word], Some(own)) = (&mut words[..], own)
                && layouts.flat(t).is_none()
                && layouts.flat(own.ty()).is_none()
            {
                *word = layouts.whole(own);
            }
            let first = Val::new(self.out.repr.len());
            for r in words.iter().copied() {
                let inst = match n {
                    0 => Inst::Call(to, args),
                    _ => Inst::Result(n),
                };
                self.push(inst, r);
                n += 1;
            }
            bundles.push((own, self.bundle(t, (0..words.len()).map(|k| first + k))));
        }
        for (i, (own, b)) in bundles.into_iter().enumerate() {
            if let Some(own) = own {
                self.names[v.index() + i] = self.convert(b, own.ty());
            }
        }
    }

    fn global(&mut self, slot: u16, repr: Repr) -> Bundle {
        let layouts = self.layouts;
        let t = self.constants[usize::from(slot) - 1];
        let words = layouts.words(t);
        let inst = Inst::Global(slot);
        if layouts.flat(t).is_none() {
            let v = self.push(inst, layouts.whole(repr));
            let b = self.bundle(t, [v]);
            return self.convert(b, repr.ty());
        }
        let lasts = |r: Repr| if managed(r.ty()) { r.borrowed() } else { r };
        let b = if let [one] = words[..] {
            let v = self.push(inst, lasts(one));
            self.bundle(t, [v])
        } else {
            let from = self.push(inst, CONSTANT.borrowed());
            let mut all = vec![];
            for (k, r) in (0..).zip(words) {
                all.push(self.push(Inst::Field(from, k), lasts(r)));
            }
            self.bundle(t, all)
        };
        self.convert(b, repr.ty())
    }

    fn instruction(&mut self, f: &Ssa, j: usize) {
        let (v, inst) = f.code[j];
        let repr = f.repr[v.index()];
        let ty = |v: Val| f.repr[v.index()].ty();
        let t = repr.ty();
        let flat = self.layouts.flat(t).is_some();
        self.names[v.index()] = match inst {
            Inst::Result(_) => return,
            Inst::Call(..) => return self.call(f, j),
            Inst::Record(args) => {
                let args: Vec<_> = f.args(args).iter().map(|x| self.names[x.index()]).collect();
                self.record(repr, &args)
            }
            // A constructor without fields has only a tag.
            Inst::Literal(start, _) if flat => {
                let tag = self.number(f.literals[wide(start)]);
                let tag = self.bundle(NUM, [tag]);
                self.record(repr, &[tag])
            }
            Inst::Field(x, i) => self.field(repr, x, i),
            Inst::Read(list, at, _) => match self.item(ty(list)).or(flat.then_some(t)) {
                Some(item) => {
                    let b = self.read(f, list, at, payload(item).unwrap_or(item));
                    self.convert(b, t)
                }
                None => self.other(f, inst, repr),
            },
            Inst::Store(list, at, x, _) => match self.item(ty(list)) {
                Some(item) if !self.is_length(f, at) => {
                    let b = self.convert(self.names[x.index()], item);
                    let first = self.first(f, at, b.len);
                    let list = self.one(list);
                    self.write(list, first, self.numbered(b));
                    return;
                }
                _ => self.other(f, inst, repr),
            },
            Inst::Host(op @ (Host::SetWord | Host::RepeatWord), args) => match self.item(t) {
                Some(item) => {
                    let args = f.args(args);
                    let list = match op {
                        Host::SetWord => self.set(f, args, repr, item),
                        _ => self.repeat(args, repr, item),
                    };
                    self.bundle(t, [list])
                }
                None => self.other(f, inst, repr),
            },
            Inst::Global(slot) if slot != 0 => self.global(slot, repr),
            _ => self.other(f, inst, repr),
        };
    }

    /// Whether the index of a store is that of the length.
    fn is_length(&self, f: &Ssa, at: Val) -> bool {
        self.definitions[at.index()].is_some_and(|i| matches!(f.code[i].1, Inst::Num(-1)))
    }

    /// An instruction that uses every value as one word.
    fn other(&mut self, f: &Ssa, mut inst: Inst, repr: Repr) -> Bundle {
        if let Some(args) = inst.args() {
            let words: Vec<_> = f.args(*args).iter().map(|&x| self.one(x)).collect();
            *args = self.out.arguments(words);
        } else {
            inst.rename(|x| self.one(x));
        }
        let t = repr.ty();
        if self.layouts.flat(t).is_none() {
            let v = self.push(inst, self.layouts.whole(repr));
            return self.bundle(t, [v]);
        }
        let v = self.push(inst, Repr::of(FAILED));
        let b = self.bundle(FAILED, [v]);
        self.convert(b, t)
    }
}
