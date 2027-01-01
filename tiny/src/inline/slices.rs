//! Pass a list that the program only reads and cuts as the list it's from, where it
//! starts there and how long it is. Cutting such a list then makes no new one.
//!
//! A parameter, a result or a field that gets a part takes parts, unless something
//! needs it as a list. Then everything that it can come from is a list too.
use super::{Body, Function, Functions};
use crate::check::{END_LIST, TEXT, TEXTS, Ty, payload};
use crate::ssa::{Args, End, FunId, Host, Inst, Repr, Ssa, Val, wide};
use rustc_hash::FxHashMap;

mod rewrite;
mod walk;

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
    fields: FxHashMap<(Ty, u32), usize>,
    /// Each list and a value that it becomes.
    passes: Vec<(usize, usize)>,
    /// Each list, a part of it and how that was made.
    cuts: Vec<(usize, usize, u8)>,
    /// What a call passes for a list that the function walks from a place, and the
    /// parameter that takes it.
    walked: Vec<(usize, usize)>,
    /// Two types of records, if one passes for the other.
    same: Vec<(Ty, Ty)>,
}

impl Flow {
    fn need(&mut self, x: usize) {
        self.whole[x] = true;
    }

    fn field(&mut self, ty: Ty, i: u32) -> usize {
        let next = self.whole.len();
        let node = *self.fields.entry((ty, i)).or_insert(next);
        if node == next {
            self.whole.push(i >= MOST_FIELDS);
        }
        node
    }

    /// One value takes the place of another.
    fn pass(&mut self, (a, from): (usize, Repr), (b, to): (usize, Repr)) {
        match (list(from), list(to)) {
            (true, true) if from.stride() == to.stride() => self.passes.push((a, b)),
            (false, false) => {
                if let (Some(a), Some(b)) = (record(from), record(to))
                    && a != b
                    && !self.same.contains(&(a, b))
                {
                    self.same.extend([(a, b), (b, a)]);
                }
            }
            (x, y) => {
                for v in [(x, a), (y, b)].into_iter().filter(|v| v.0) {
                    self.need(v.1);
                }
            }
        }
    }

    /// Give the same fields to records that pass for each other.
    fn fields(&mut self) {
        let mut count = usize::MAX;
        while self.fields.len() != count {
            count = self.fields.len();
            for (a, b) in self.same.clone() {
                for i in 0..MOST_FIELDS {
                    if self.fields.contains_key(&(a, i)) {
                        self.field(b, i);
                    }
                }
            }
        }
        for &(a, b) in &self.same {
            for i in 0..MOST_FIELDS {
                if let Some(&x) = self.fields.get(&(a, i)) {
                    self.passes.push((x, self.fields[&(b, i)]));
                }
            }
        }
    }

    /// What each value says about the part that it is, or 0 for a list.
    fn parts(&mut self) -> Vec<u8> {
        self.fields();
        loop {
            let mut changed = true;
            while std::mem::take(&mut changed) {
                for &(x, v) in self.passes.iter().rev() {
                    changed |= self.whole[v] && !self.whole[x];
                    self.whole[x] |= self.whole[v];
                }
            }
            let parts = self.spread();
            // A function that walks a list can start at a later place, but goes on to
            // the end.
            let passes = &mut self.passes;
            self.walked.retain(|&(x, p)| {
                let pass = parts[p] != 0 || parts[x] & SIZE != 0;
                if pass {
                    passes.push((x, p));
                    changed = true;
                }
                !pass
            });
            if !changed {
                return parts;
            }
        }
    }

    /// A value that a part can become says all that the part does.
    fn spread(&self) -> Vec<u8> {
        let mut parts = vec![0; self.whole.len()];
        let mut changed = true;
        while std::mem::take(&mut changed) {
            let passes = self.passes.iter().map(|&(x, v)| (x, v, 0));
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
    walks: &'a [Option<[usize; 2]>],
}

impl Source<'_> {
    fn at(&self, v: Val) -> (usize, Repr) {
        (self.start + v.index(), self.f.repr[v.index()])
    }

    fn list(&self, v: Val) -> bool {
        self.f.repr.get(v.index()).is_some_and(|&r| list(r))
    }

    fn need(&self, flow: &mut Flow, v: Val) {
        if self.list(v) {
            flow.need(self.start + v.index());
        }
    }
}

impl Functions {
    /// Find the lists to pass in parts and change every function that has one.
    pub(super) fn slices(&mut self) {
        let mut flow = Flow::default();
        flow.whole.resize(self.all.all.repr.len(), false);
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
        let parts = flow.parts();
        if parts.iter().all(|&p| p == 0) {
            return;
        }
        let fields = flow.fields.iter().filter(|f| parts[*f.1] != 0);
        let mut fields: Vec<_> = fields.map(|(&(ty, i), &x)| (ty, i, parts[x])).collect();
        fields.sort_unstable();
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
            fields: &fields,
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
        let start = self.all.start(wide(body))[0];
        let from = Source { f, start, walks };
        if fixed {
            f.blocks[0].params().for_each(|p| from.need(flow, p));
        }
        for &(v, inst) in f.run() {
            if let Inst::Call(to, args) = inst {
                self.call_flow(flow, &from, (v, to, args));
            } else {
                from.flow(flow, v, inst);
            }
        }
        for b in f.blocks {
            match b.end {
                End::Jump(to, args) => {
                    for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                        flow.pass(from.at(x), from.at(p));
                    }
                }
                End::Return(args) if fixed || args.len() != 1 => {
                    f.args(args).iter().for_each(|&x| from.need(flow, x));
                }
                _ => {}
            }
        }
    }

    fn call_flow(&self, flow: &mut Flow, from: &Source<'_>, (v, to, args): (Val, FunId, Args)) {
        let body = wide(self.table[to.index()].body);
        let (g, first) = (self.all.get(body), self.all.start(body)[0]);
        let walk = from.walks[to.index()].map(|walk| walk[0]);
        for (i, &x) in from.f.args(args).iter().enumerate() {
            if Some(i) == walk {
                flow.walked.push((from.at(x).0, first + i));
                continue;
            }
            flow.pass(from.at(x), (first + i, g.repr[i]));
            // Each step would add the same start to its place.
            if first == from.start && x.index() == i && from.list(x) && g.scans(x) {
                flow.need(first + i);
            }
        }
        match g.blocks.last().map(|b| b.end) {
            Some(End::Return(results)) if let &[r] = g.args(results) => {
                flow.pass((first + r.index(), g.repr[r.index()]), from.at(v));
            }
            _ => from.need(flow, v),
        }
    }
}

impl Source<'_> {
    fn record(&self, flow: &mut Flow, ty: Ty, args: &[Val]) {
        for (i, &x) in (0..).zip(args) {
            let field = flow.field(ty, i);
            if self.list(x) {
                flow.passes.push((self.at(x).0, field));
            } else if self.f.repr[x.index()] != Repr::MISSING {
                flow.need(field);
            }
        }
    }

    /// Add what an instruction does with lists.
    fn flow(&self, flow: &mut Flow, v: Val, inst: Inst) {
        let f = self.f;
        match inst {
            Inst::Length(_) => {}
            Inst::Read(_, at, _) => self.need(flow, at),
            Inst::Host(op, args) if cuts(op) && self.list(v) => {
                let needs = match op {
                    Host::Suffix => PART | START,
                    Host::Prefix => PART | SIZE,
                    _ => PART | START | SIZE,
                };
                flow.cuts
                    .push((self.at(f.args(args)[0]).0, self.at(v).0, needs));
            }
            Inst::Host(Host::EqualPart, args) => {
                f.args(args)[1..].iter().for_each(|&x| self.need(flow, x));
            }
            Inst::Record(args) if let Some(ty) = record(f.repr[v.index()]) => {
                self.record(flow, ty, f.args(args));
            }
            Inst::Literal(from, to) if let Some(ty) = record(f.repr[v.index()]) => {
                let words = (0..).zip(&f.literals[wide(from)..wide(to)]);
                for (i, _) in words.skip(1).filter(|w| *w.1 != 0) {
                    let field = flow.field(ty, i);
                    flow.need(field);
                }
            }
            Inst::Field(x, i)
                if self.list(v)
                    && let Some(ty) = record(f.repr[x.index()]) =>
            {
                let field = flow.field(ty, i);
                flow.passes.push((field, self.at(v).0));
            }
            Inst::Field(..) | Inst::Result(_) => self.need(flow, v),
            _ => inst.inputs(f.operands, |x| self.need(flow, x)),
        }
    }
}

impl Body<'_> {
    /// The instructions of its blocks. Other code can be left from an earlier version.
    fn run(&self) -> impl Iterator<Item = &(Val, Inst)> {
        self.blocks.iter().flat_map(|b| &self.code[b.range()])
    }

    /// Whether it reads items of `list` at places that it computes, and never cuts it.
    fn scans(self, list: Val) -> bool {
        let number = |v: Val| self.run().any(|c| c.0 == v && matches!(c.1, Inst::Num(_)));
        let scan =
            |c: &(Val, Inst)| matches!(c.1, Inst::Read(x, at, _) if x == list && !number(at));
        let cut = |c: &(Val, Inst)| matches!(c.1, Inst::Host(op, args) if cuts(op) && self.args(args)[0] == list);
        self.run().any(scan) && !self.run().any(cut)
    }
}
