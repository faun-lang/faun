//! Pass a list that the program only reads and cuts as the list it's from, where it
//! starts there and how long it is. Cutting such a list then makes no new one.
//!
//! A parameter, a result or a field that gets a part takes parts, unless something
//! needs it as a list. Then everything that it can come from is a list too, unless
//! only errors do, which then make a [`late`] copy.
use super::{Bodies, Body, Function, Functions};
use crate::check::{END_LIST, FAILED, TEXT, TEXTS, Ty, payload};
use crate::range::template;
use crate::ssa::{Args, Block, End, FunId, Host, Inst, Repr, Ssa, Val, narrow, wide};
use rustc_hash::FxHashMap;

mod late;
mod rewrite;
mod splits;
mod walk;
use late::{END, LIST};
use splits::Split;

/// What a part of a list says besides the list. It can leave out a start at 0 and
/// an end that is also the end of the list.
const PART: u8 = 1;
const START: u8 = 2;
const SIZE: u8 = 4;
/// Later fields of a record stay lists, so that the masks of its fields have room.
const MOST_FIELDS: u32 = 5;

fn list(repr: Repr) -> bool {
    let ty = repr.ty();
    ty == TEXT || (TEXTS..=END_LIST).contains(&ty)
}

/// The type of a record, or of the one in a result.
fn record(repr: Repr) -> Option<Ty> {
    let ty = repr.ty();
    repr.is_record().then(|| payload(ty).unwrap_or(ty))
}

const fn cuts(op: Host) -> bool {
    matches!(op, Host::Suffix | Host::Prefix | Host::Sublist)
}

/// The values of every function by their place in `Bodies`, then fields.
#[derive(Default)]
struct Flow {
    /// Whether something needs a list.
    whole: Vec<bool>,
    /// A tree of the records that take each other's place, and so have the same fields.
    /// The values come first, then a record of each type that something else needs.
    kinds: Vec<u32>,
    types: FxHashMap<Ty, usize>,
    templates: Vec<Ty>,
    /// Each use of a record's field.
    uses: Vec<(usize, u32, Use)>,
    /// The fields by the root of their record and their number.
    fields: FxHashMap<(u32, u32), usize>,
    /// Each list and a value that it becomes, or `LIST`.
    passes: Vec<late::Use>,
    /// The instruction that comes next.
    site: late::Site,
    /// Whether each block ends with an error.
    fails: Vec<bool>,
    /// The same for a value that can be a list even if this is a part, because it gets
    /// its own copy once for each call.
    copies: Vec<(usize, usize)>,
    /// Each list, a part of it and how that was made.
    cuts: Vec<(usize, usize, u8)>,
    /// What a call passes for a list that the function walks from a place, and the
    /// parameter that takes it.
    walked: Vec<late::Use>,
}

#[derive(Clone, Copy)]
enum Use {
    /// The field gets this list.
    From(late::Use),
    /// This is the list in the field.
    To(usize),
    /// This is the list in the field of a record that a call just returned.
    Copy(usize),
    /// Something else is in the field.
    Other,
}

impl Flow {
    fn new(count: usize, templates: Vec<Ty>) -> Self {
        Self {
            whole: vec![false; count],
            kinds: (0..narrow(count)).collect(),
            templates,
            ..Self::default()
        }
    }

    /// Every field that is a part, in order.
    fn parted(&self, parts: &[u8]) -> Vec<(u32, u32, u8)> {
        let fields = self.fields.iter().filter(|f| parts[*f.1] != 0);
        let mut fields: Vec<_> = fields.map(|(&(kind, i), &x)| (kind, i, parts[x])).collect();
        fields.sort_unstable();
        fields
    }

    /// What the next instruction does with a list.
    const fn next(&self, from: usize, to: u32) -> late::Use {
        late::Use {
            from: narrow(from),
            to,
            site: self.site,
        }
    }

    /// The next instruction needs a list.
    fn need(&mut self, x: usize) {
        if self.site.fails {
            self.passes.push(self.next(x, LIST));
        } else {
            self.whole[x] = true;
        }
    }

    fn kind(&mut self, mut x: usize) -> usize {
        while wide(self.kinds[x]) != x {
            self.kinds[x] = self.kinds[wide(self.kinds[x])];
            x = wide(self.kinds[x]);
        }
        x
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.kind(a), self.kind(b));
        self.kinds[b] = narrow(a);
    }

    /// Something needs a record that is like all the others of its type.
    fn need_record(&mut self, x: usize, ty: Ty) {
        let ty = template(&self.templates, ty);
        let next = self.kinds.len();
        let first = *self.types.entry(ty).or_insert(next);
        if first == next {
            self.kinds.push(narrow(next));
        }
        self.join(x, first);
    }

    /// Nothing says which part of a list this is.
    fn fix(&mut self, x: usize, repr: Repr) {
        if list(repr) {
            self.whole[x] = true;
        } else {
            self.need_value(x, repr);
        }
    }

    fn need_value(&mut self, x: usize, repr: Repr) {
        if list(repr) {
            self.need(x);
        } else if let Some(ty) = record(repr) {
            self.need_record(x, ty);
        }
    }

    /// One value takes the place of another.
    fn pass(&mut self, (a, from): (usize, Repr), (b, to): (usize, Repr)) {
        if list(from) && list(to) && from.stride() == to.stride() {
            self.passes.push(self.next(a, narrow(b)));
        } else if record(from).is_some() && record(to).is_some() {
            self.join(a, b);
        } else if from.ty() != FAILED {
            self.need_value(a, from);
            self.fix(b, to);
        }
    }

    /// Find the fields, now that it's known which records have the same ones.
    fn fields(&mut self) {
        for x in 0..self.kinds.len() {
            self.kinds[x] = narrow(self.kind(x));
        }
        for (x, i, how) in std::mem::take(&mut self.uses) {
            let next = self.whole.len();
            let field = *self.fields.entry((self.kinds[x], i)).or_insert(next);
            if field == next {
                self.whole.push(i >= MOST_FIELDS);
            }
            match how {
                Use::From(x) => self.passes.push(late::Use {
                    to: narrow(field),
                    ..x
                }),
                Use::To(x) => self.passes.push(self.next(field, narrow(x))),
                Use::Copy(x) => self.copies.push((field, x)),
                Use::Other => self.whole[field] = true,
            }
        }
    }

    /// What each value says about the part that it is, or 0 for a list. Then the places
    /// of the uses that copy a part, and the part.
    fn parts(&mut self, all: &Bodies) -> (Vec<u8>, Vec<(u32, u32)>) {
        self.fields();
        if self.cuts.is_empty() {
            return (vec![0; self.whole.len()], vec![]);
        }
        // Whether a use of each value can copy it.
        let mut late = vec![false; self.whole.len()];
        let mut lent = vec![];
        loop {
            let mut changed = true;
            while std::mem::take(&mut changed) {
                for i in (0..self.passes.len()).rev() {
                    changed |= self.use_of(all, self.passes[i], &mut late);
                }
                // If everything needs its own copy, make just one at the start.
                lent.clear();
                lent.resize(self.whole.len(), false);
                for &(x, v) in &self.copies {
                    lent[x] |= !self.whole[v];
                }
                for &(x, _) in &self.copies {
                    changed |= !lent[x] && !self.whole[x];
                    self.whole[x] |= !lent[x];
                }
            }
            let parts = self.spread();
            // A function that walks a list can start at a later place, but goes on to
            // the end.
            let passes = &mut self.passes;
            self.walked.retain(|walk| {
                let pass = parts[wide(walk.to)] != 0 || parts[wide(walk.from)] & SIZE != 0;
                if pass {
                    passes.push(*walk);
                    changed = true;
                }
                !pass
            });
            if !changed {
                let copies = self.passes.iter();
                let copies = copies.filter(|u| parts[wide(u.from)] != 0 && self.makes(u));
                let mut copies: Vec<_> = copies.map(|u| (u.site.at, u.from)).collect();
                copies.sort_unstable();
                return (parts, copies);
            }
        }
    }

    /// Whether this use of a part has to copy it.
    fn makes(&self, u: &late::Use) -> bool {
        u.to == LIST || self.whole[wide(u.to)]
    }

    /// Decide whether something has to be a list because of this use, or only the use
    /// copies it. Return whether that's new.
    fn use_of(&mut self, all: &Bodies, u: late::Use, late: &mut [bool]) -> bool {
        let makes = self.makes(&u);
        let from = wide(u.from);
        if self.whole[from] || !makes && !late[wide(u.to)] {
            return false;
        }
        if makes && !u.site.fails || all.repeats(&u) {
            self.whole[from] = true;
            return true;
        }
        !std::mem::replace(&mut late[from], true)
    }

    /// A value that a part can become says all that the part does.
    fn spread(&self) -> Vec<u8> {
        let mut parts = vec![0; self.whole.len()];
        let mut changed = true;
        while std::mem::take(&mut changed) {
            let passes = self.passes.iter().filter(|u| u.to != LIST);
            let passes = passes.map(|u| (wide(u.from), wide(u.to)));
            let passes = passes.chain(self.copies.iter().copied());
            let passes = passes.map(|(x, v)| (x, v, 0));
            for (x, v, needs) in passes.chain(self.cuts.iter().copied()) {
                let needs = parts[v] | parts[x] | needs;
                if !self.whole[v] && parts[v] != needs {
                    parts[v] = needs;
                    changed = true;
                }
            }
        }
        parts
    }
}

/// The function that `flow` looks at.
struct Source<'a> {
    f: Body<'a>,
    /// The number of its first value.
    start: usize,
    /// What its calls so far returned.
    called: Vec<Val>,
    walks: &'a [Option<[usize; 2]>],
    splits: Vec<Split>,
}

impl Source<'_> {
    fn split(&self, list: Val) -> Option<&Split> {
        self.splits.iter().find(|s| s.list == list)
    }

    fn at(&self, v: Val) -> (usize, Repr) {
        (self.start + v.index(), self.f.repr[v.index()])
    }

    fn list(&self, v: Val) -> bool {
        self.f.repr.get(v.index()).is_some_and(|&r| list(r))
    }

    /// It takes this from something that has whole lists.
    fn fix(&self, flow: &mut Flow, v: Val) {
        if v != Val::NONE {
            let (x, repr) = self.at(v);
            flow.fix(x, repr);
        }
    }

    fn need(&self, flow: &mut Flow, v: Val) {
        if v != Val::NONE {
            let (x, repr) = self.at(v);
            flow.need_value(x, repr);
        }
    }
}

impl Functions {
    /// Find the lists to pass in parts and change every function that has one.
    pub(super) fn slices(&mut self, types: &crate::check::Types) {
        let mut flow = Flow::new(self.all.all.repr.len(), types.templates().collect());
        let reached = self.reached();
        let mut walks = vec![None; self.table.len()];
        for &id in &reached {
            if self.table[id].recursive {
                walks[id] = self.all.get(wide(self.table[id].body)).walk(id);
            }
        }
        for &id in &reached {
            self.flow(&mut flow, id, &walks);
        }
        let (parts, late) = flow.parts(&self.all);
        if parts.iter().all(|&p| p == 0) {
            return;
        }
        let old = std::mem::take(&mut self.all);
        let mut called = vec![false; old.ends.len()];
        for id in reached {
            called[wide(self.table[id].body)] = true;
        }
        let mut out = rewrite::Rewriter {
            functions: &self.table,
            walks: &walks,
            old: &old,
            parts: &parts,
            fields: &flow.parted(&parts),
            kinds: &flow.kinds,
            late: &late,
            lists: vec![],
            splits: vec![],
            ssa: Ssa::default(),
            names: vec![],
            f: old.get(0),
            start: 0,
        };
        self.all.reserve();
        for (n, called) in called.into_iter().enumerate() {
            out.function(n, called);
            self.all.push(&out.ssa);
        }
    }

    /// The functions that `main!` and the constants can call.
    fn reached(&self) -> Vec<usize> {
        let mut seen = vec![false; self.table.len()];
        let mut reached = vec![0];
        reached.extend(&self.constants);
        for &id in &reached {
            seen[id] = true;
        }
        let mut next = 0;
        while let Some(&id) = reached.get(next) {
            next += 1;
            for (_, inst) in self.all.get(wide(self.table[id].body)).run() {
                if let Inst::Call(to, _) = inst
                    && !std::mem::replace(&mut seen[to.index()], true)
                {
                    reached.push(to.index());
                }
            }
        }
        reached
    }

    /// Add what a function does with lists.
    fn flow(&self, flow: &mut Flow, id: usize, walks: &[Option<[usize; 2]>]) {
        let Function {
            body,
            constant,
            framed,
            ..
        } = self.table[id];
        let fixed = constant || framed;
        let f = self.all.get(wide(body));
        let [start, block, code, ..] = self.all.start(wide(body));
        let mut from = Source {
            f,
            start,
            called: vec![],
            walks,
            splits: f.splits(),
        };
        if fixed {
            f.blocks[0].params().for_each(|p| from.fix(flow, p));
        }
        f.fails(&mut flow.fails);
        for (i, b) in f.blocks.iter().enumerate() {
            flow.site.block = narrow(block + i);
            flow.site.fails = flow.fails[i];
            for at in b.range() {
                let (v, inst) = f.code[at];
                flow.site.at = narrow(code + at);
                if let Inst::Call(to, args) = inst {
                    flow.site.again = self.table[id].recursive && self.table[to.index()].recursive;
                    self.call_flow(flow, &from, (v, to, args));
                    flow.site.again = false;
                    from.called.push(v);
                } else {
                    from.flow(flow, v, inst);
                }
            }
            flow.site.at = END + flow.site.block;
            from.end(flow, i, fixed);
        }
    }

    fn call_flow(&self, flow: &mut Flow, from: &Source<'_>, (v, to, args): (Val, FunId, Args)) {
        let body = wide(self.table[to.index()].body);
        let (g, first) = (self.all.get(body), self.all.start(body)[0]);
        let walk = from.walks[to.index()].map(|walk| walk[0]);
        for (i, &x) in from.f.args(args).iter().enumerate() {
            if Some(i) == walk {
                flow.walked.push(flow.next(from.at(x).0, narrow(first + i)));
                continue;
            }
            flow.pass(from.at(x), (first + i, g.repr[i]));
            // Each step would add the same start to its place.
            if first == from.start && x.index() == i && from.list(x) && g.scans(x) {
                flow.whole[first + i] = true;
            }
        }
        match g.blocks.last().map(|b| b.end) {
            Some(End::Return(results)) if let &[r] = g.args(results) => {
                let (result, repr) = (first + r.index(), g.repr[r.index()]);
                if list(repr) && from.list(v) && repr.stride() == from.at(v).1.stride() {
                    flow.copies.push((result, from.at(v).0));
                } else {
                    flow.pass((result, repr), from.at(v));
                }
            }
            _ => from.fix(flow, v),
        }
    }
}

impl Source<'_> {
    fn record(&self, v: Val) -> bool {
        self.f
            .repr
            .get(v.index())
            .is_some_and(|&r| record(r).is_some())
    }

    fn make(&self, flow: &mut Flow, v: Val, args: &[Val]) {
        for (i, &x) in (0..).zip(args) {
            let how = if self.list(x) {
                Use::From(flow.next(self.at(x).0, LIST))
            } else if self.f.repr[x.index()] == Repr::MISSING {
                continue;
            } else {
                self.need(flow, x);
                Use::Other
            };
            flow.uses.push((self.at(v).0, i, how));
        }
    }

    fn field(&self, flow: &mut Flow, v: Val, (x, i): (Val, u32)) {
        let ((value, repr), record) = (self.at(v), self.at(x).0);
        if list(repr) {
            let called = self.called.binary_search(&x).is_ok();
            let how = if called { Use::Copy } else { Use::To };
            flow.uses.push((record, i, how(value)));
            return;
        }
        self.fix(flow, v);
        // Another constructor doesn't have the list.
        if payload(repr.ty()).is_some_and(|ty| list(Repr::of(ty))) {
            flow.uses.push((record, i, Use::Other));
        }
    }

    /// Add what the end of a block passes on.
    fn end(&self, flow: &mut Flow, block: usize, fixed: bool) {
        let f = self.f;
        self.kept(flow, &f.blocks[block]);
        match f.blocks[block].end {
            End::Jump(to, args) => {
                flow.site.again = to.index() <= block;
                for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                    flow.pass(self.at(x), self.at(p));
                }
                flow.site.again = false;
            }
            End::Return(args) if fixed || args.len() != 1 => {
                f.args(args).iter().for_each(|&x| self.need(flow, x));
            }
            _ => {}
        }
    }

    /// Taking the start of a list usually needs no copy if a block then passes it on.
    fn kept(&self, flow: &mut Flow, block: &Block) {
        let f = self.f;
        let (End::Jump(_, args) | End::Return(args)) = block.end else {
            return;
        };
        for &(v, inst) in &f.code[block.range()] {
            if let Inst::Host(Host::Sublist, cut) = inst
                && f.args(args).contains(&v)
                && f.run()
                    .any(|c| c.0 == f.args(cut)[1] && matches!(c.1, Inst::Num(0)))
            {
                self.fix(flow, v);
            }
        }
    }

    fn literal(&self, flow: &mut Flow, v: Val, words: std::ops::Range<usize>) {
        let words = (0..).zip(&self.f.literals[words]);
        for (i, _) in words.skip(1).filter(|w| *w.1 != 0) {
            flow.uses.push((self.at(v).0, i, Use::Other));
        }
    }

    /// Add what an instruction does with lists.
    fn flow(&self, flow: &mut Flow, v: Val, inst: Inst) {
        let f = self.f;
        match inst {
            // This tests whether a result is an error or takes the error out.
            Inst::Binary(_, x, _) if self.record(x) => {}
            Inst::Read(list, ..) if let Some(split) = self.split(list) => {
                let needs = PART | START | SIZE;
                flow.cuts.push((self.at(split.text).0, self.at(v).0, needs));
            }
            // The list keeps any record that this gives.
            Inst::Read(..) if !self.list(v) => self.fix(flow, v),
            Inst::Length(_) | Inst::Read(..) => {}
            Inst::Host(Host::SplitText, _) if let Some(split) = self.split(v) => {
                self.need(flow, split.separator);
            }
            Inst::Host(op, args) if cuts(op) && self.list(v) => {
                let needs = match op {
                    Host::Suffix => PART | START,
                    Host::Prefix => PART | SIZE,
                    _ => PART | START | SIZE,
                };
                flow.cuts
                    .push((self.at(f.args(args)[0]).0, self.at(v).0, needs));
            }
            Inst::Host(Host::EqualWords, args) if self.list(f.args(args)[0]) => {}
            Inst::Host(Host::Concat, args) => self.need(flow, f.args(args)[0]),
            Inst::Host(Host::EqualPart, args) => {
                f.args(args)[1..].iter().for_each(|&x| self.need(flow, x));
            }
            Inst::Record(args) if self.record(v) => self.make(flow, v, f.args(args)),
            Inst::Literal(from, to) if self.record(v) => {
                self.literal(flow, v, wide(from)..wide(to));
            }
            Inst::Field(x, i) if self.record(x) => self.field(flow, v, (x, i)),
            _ => {
                inst.inputs(f.operands, |x| self.need(flow, x));
                // A list made here can become a part.
                if !self.list(v) || matches!(inst, Inst::Field(..) | Inst::Result(_)) {
                    self.fix(flow, v);
                }
            }
        }
    }
}

impl Body<'_> {
    /// Whether it reads items of `list` at places that it computes, and never cuts it.
    fn scans(self, list: Val) -> bool {
        let number = |v: Val| self.run().any(|c| c.0 == v && matches!(c.1, Inst::Num(_)));
        let scan =
            |c: &(Val, Inst)| matches!(c.1, Inst::Read(x, at, _) if x == list && !number(at));
        let cut = |c: &(Val, Inst)| matches!(c.1, Inst::Host(op, args) if cuts(op) && self.args(args)[0] == list);
        self.run().any(scan) && !self.run().any(cut)
    }
}
