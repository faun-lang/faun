//! Keep the checked functions until all of them are known. Then copy some of them
//! to where they're called and pass the rest on, callees first.

use crate::{
    Emitter,
    check::{END_RECORD, RECORD, Types},
    loops::Loops,
    share::Program,
    ssa::{Args, Block, BlockId, End, Inst, Repr, Ssa, Val, narrow, wide},
};

mod unpack;
use unpack::{Shapes, Source};

/// The most instructions, except numbers, in a function to copy to every call.
const SMALL: usize = 14;
/// The most in one to copy to its only call, or to calls in a loop.
const LARGE: usize = 100;

/// Functions in shared arrays, so that keeping one allocates nothing.
#[derive(Default)]
struct Bodies {
    all: Ssa,
    /// Where each function ends in every array.
    ends: Vec<[usize; 5]>,
}

#[derive(Clone, Copy)]
struct Body<'a> {
    repr: &'a [Repr],
    blocks: &'a [Block],
    code: &'a [(Val, Inst)],
    operands: &'a [Val],
    literals: &'a [i64],
}

impl Bodies {
    /// Leave room for most programs, so that the arrays seldom move.
    fn reserve(&mut self) {
        self.all.reserve(2048);
        self.ends.reserve(64);
    }

    /// Keep a copy of a function. Return its number for `get`.
    fn push(&mut self, f: &Ssa) -> usize {
        let all = &mut self.all;
        all.repr.extend_from_slice(&f.repr);
        all.blocks.extend_from_slice(&f.blocks);
        all.code.extend_from_slice(&f.code);
        all.operands.extend_from_slice(&f.operands);
        all.literals.extend_from_slice(&f.literals);
        self.ends.push([
            all.repr.len(),
            all.blocks.len(),
            all.code.len(),
            all.operands.len(),
            all.literals.len(),
        ]);
        self.ends.len() - 1
    }

    fn get(&self, n: usize) -> Body<'_> {
        let all = &self.all;
        let from = n.checked_sub(1).map_or([0; 5], |n| self.ends[n]);
        let to = self.ends[n];
        Body {
            repr: &all.repr[from[0]..to[0]],
            blocks: &all.blocks[from[1]..to[1]],
            code: &all.code[from[2]..to[2]],
            operands: &all.operands[from[3]..to[3]],
            literals: &all.literals[from[4]..to[4]],
        }
    }
}

impl<'a> Body<'a> {
    fn of(f: &'a Ssa) -> Self {
        Self {
            repr: &f.repr,
            blocks: &f.blocks,
            code: &f.code,
            operands: &f.operands,
            literals: &f.literals,
        }
    }

    fn args(&self, args: Args) -> &[Val] {
        &self.operands[args.range()]
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum State {
    #[default]
    Unseen,
    /// Its callees come first. One of them can call it again.
    Open,
    Done,
    /// Copied to every call. This is its place in `Functions::copied`.
    Small(u32),
    /// Copied only to calls in a loop.
    Large(u32),
}

/// A call to a function.
#[derive(Clone, Copy)]
struct Site {
    to: u32,
    looping: bool,
}

#[derive(Clone, Copy, Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each says something else about it"
)]
struct Function {
    /// Its place in `Functions::all`.
    body: u32,
    state: State,
    /// How many calls to it are outside of loops and how many are in one.
    sites: [u32; 2],
    /// Whether some call remains that it was expected to be copied to.
    called: bool,
    /// Whether a function in the same cycle calls it and came first.
    fixed: bool,
    /// Where `Functions::shapes` has its signature, if it takes or returns the
    /// fields of a record instead.
    signature: Args,
    constant: bool,
    framed: bool,
    /// The calls that it makes, in order.
    calls: Args,
}

#[derive(Default)]
pub(crate) struct Functions {
    all: Bodies,
    copied: Bodies,
    /// Every function by its number.
    table: Vec<Function>,
    calls: Vec<Site>,
    constants: Vec<usize>,
    out: Writer,
    next: Writer,
    shapes: Shapes,
    loops: Loops,
    /// The functions that `flat` hasn't seen, by their numbers.
    whole: Vec<(usize, Ssa)>,
    share: Program,
}

impl Functions {
    pub(crate) fn add(&mut self, id: usize, f: &Ssa) {
        self.whole.push((id, f.clone()));
    }

    fn enter(&mut self, id: usize, f: &Ssa) {
        if self.table.is_empty() {
            self.all.reserve();
            self.out.ssa.reserve(256);
            self.next.ssa.reserve(256);
            self.shapes.reserve();
            self.copied.reserve();
        }
        let first = self.calls.len();
        // The first block of the outermost loop around the current block.
        let mut outer = usize::MAX;
        self.known(id);
        for (i, block) in f.blocks.iter().enumerate().rev() {
            if let End::Jump(to, _) = block.end
                && to.index() <= i
            {
                outer = outer.min(to.index());
            }
            for &(_, inst) in f.code[block.range()].iter().rev() {
                if let Inst::Call(to, _) = inst {
                    self.site(to.index(), outer <= i);
                }
            }
        }
        self.calls[first..].reverse();
        self.table[id] = Function {
            body: narrow(self.all.push(f)),
            constant: f.constant,
            framed: f.framed,
            calls: Args::new(first..self.calls.len()),
            sites: self.table[id].sites,
            ..Function::default()
        };
        if f.constant {
            self.constants.push(id);
        }
    }

    /// Make room for a function in the table.
    fn known(&mut self, id: usize) {
        if self.table.len() <= id {
            self.table.resize(id + 1, Function::default());
        }
    }

    fn site(&mut self, to: usize, looping: bool) {
        self.known(to);
        self.table[to].sites[usize::from(looping)] += 1;
        self.calls.push(Site {
            to: narrow(to),
            looping,
        });
    }

    /// Pass on every function that a constant or `main!` still calls.
    pub(crate) fn finish(&mut self, emitter: &mut dyn Emitter, types: &mut Types) {
        let mut whole = std::mem::take(&mut self.whole);
        crate::flat::flatten(&mut whole, types);
        for (id, f) in &whole {
            self.enter(*id, f);
        }
        for id in std::mem::take(&mut self.constants).into_iter().chain([0]) {
            self.table[id].called = true;
            self.visit(id, emitter);
        }
    }

    fn visit(&mut self, root: usize, emitter: &mut dyn Emitter) {
        let mut open = vec![(root, self.table[root].calls.range())];
        while let Some((id, calls)) = open.last_mut() {
            if let Some(i) = calls.next() {
                let to = wide(self.calls[i].to);
                let f = &mut self.table[to];
                if f.state == State::Unseen {
                    f.state = State::Open;
                    open.push((to, f.calls.range()));
                }
            } else {
                let id = *id;
                open.pop();
                self.function(id, emitter);
            }
        }
    }

    fn function(&mut self, id: usize, emitter: &mut dyn Emitter) {
        let f = self.table[id];
        self.table[id].state = State::Done;
        let body = self.all.get(wide(f.body));
        let mut inlines = false;
        let sites = &self.calls[f.calls.range()];
        for site in sites {
            let to = &mut self.table[wide(site.to)];
            let copied = matches!(to.state, State::Small(_) | State::Large(_));
            to.called |= !copied;
            to.fixed |= to.state == State::Open;
            inlines |= copied || !to.signature.is_empty();
        }
        let recursive = sites.iter().any(|s| wide(s.to) == id);
        let out = &mut self.out;
        if inlines {
            let calls = Calls {
                sites,
                copied: &self.copied,
                functions: &self.table,
                shapes: &self.shapes,
            };
            out.function(body, &calls);
        } else {
            out.whole(body);
        }
        out.ssa.constant = f.constant;
        out.ssa.framed = f.framed;
        if self.keep(id, recursive) {
            self.loops.run(&mut self.out.ssa);
            self.share.add(id, &mut self.out.ssa, emitter);
        }
    }

    /// Decide where to copy the function just written, and return whether some call
    /// to it can remain.
    fn keep(&mut self, id: usize, recursive: bool) -> bool {
        let size = size(&self.out.ssa);
        // Another function in a cycle can have called this one first.
        let Function { called, sites, .. } = self.table[id];
        let [outside, looping] = sites;
        let small = size <= SMALL || size <= LARGE && !called && outside + looping == 1;
        // Taking its records apart would change how the copies have to call it.
        let large = !small && size <= LARGE && looping != 0 && !recursive;
        if small || large {
            let copy = narrow(self.copied.push(&self.out.ssa));
            let state = if small { State::Small } else { State::Large };
            self.table[id].state = state(copy);
        }
        let kept = called || !small && (!large || outside != 0);
        if kept && !small {
            self.unpack(id);
        }
        kept
    }

    /// Take apart the records that the function just written makes, takes or returns.
    fn unpack(&mut self, id: usize) {
        let f = &self.out.ssa;
        let (constant, framed) = (f.constant, f.framed);
        let open = id != 0 && !constant && !framed && !self.table[id].fixed;
        if let Some(signature) = self.shapes.find(f, id, open) {
            self.table[id].signature = signature;
            let shapes = &self.shapes;
            self.next.unpack(Source {
                f,
                id,
                signature,
                shapes,
            });
            std::mem::swap(&mut self.out, &mut self.next);
            self.out.ssa.constant = constant;
            self.out.ssa.framed = framed;
        }
    }
}

/// How many of the instructions after a call read its other results.
fn results_after(code: &[(Val, Inst)]) -> usize {
    code.iter()
        .take_while(|c| matches!(c.1, Inst::Result(_)))
        .count()
}

/// How many blocks and instructions, except numbers, a copy of a function would
/// add. One that can't be copied has no limit.
fn size(f: &Ssa) -> usize {
    let back = |(i, b): (usize, &Block)| matches!(b.end, End::Jump(to, _) if to.index() <= i);
    if f.constant || f.framed || f.code.len() > 2 * LARGE || f.blocks.iter().enumerate().any(back) {
        return usize::MAX;
    }
    let counted = |c: &&(Val, Inst)| !matches!(c.1, Inst::Num(_));
    f.code.iter().filter(counted).count() + f.blocks.len()
}

/// Whether a value can take the place of one with another type, without a
/// change to any instruction that reads it.
fn replaces(value: Repr, other: Repr) -> bool {
    let record = |r: Repr| matches!(r.ty(), RECORD..=END_RECORD);
    value.ty() == other.ty()
        || record(value) && record(other)
        || value == Repr::NUMERAL && (other.exact() || other.wraps())
        || value.wraps() && other == Repr::NAT
}

/// Writes one function, with others copied into it.
#[derive(Default)]
struct Writer {
    ssa: Ssa,
    /// Every record that this makes, in order, with its fields.
    records: Vec<(Val, Args)>,
    /// What the values of the function being copied are called here.
    names: Vec<Val>,
    /// Where the blocks of the function being copied start.
    starts: Vec<BlockId>,
    /// The values that something reads.
    read: Vec<bool>,
    /// What a jump or a call passes.
    passed: Vec<Val>,
    /// How many calls of the function being written came before.
    calls: usize,
}

impl Writer {
    fn clear(&mut self) {
        let ssa = &mut self.ssa;
        ssa.repr.clear();
        ssa.blocks.clear();
        ssa.code.clear();
        ssa.operands.clear();
        ssa.literals.clear();
        self.records.clear();
    }

    /// Write a function as it is.
    fn whole(&mut self, f: Body<'_>) {
        self.clear();
        let ssa = &mut self.ssa;
        ssa.repr.extend_from_slice(f.repr);
        ssa.blocks.extend_from_slice(f.blocks);
        ssa.code.extend_from_slice(f.code);
        ssa.operands.extend_from_slice(f.operands);
        ssa.literals.extend_from_slice(f.literals);
    }

    fn function(&mut self, f: Body<'_>, calls: &Calls<'_>) {
        self.clear();
        self.names.clear();
        self.names.resize(f.repr.len(), Val::NONE);
        let entry = &f.blocks[0];
        self.start(entry.params().map(|p| f.repr[p.index()]));
        for p in entry.params() {
            self.names[p.index()] = p;
        }
        self.calls = 0;
        let results = self.copy(f, 0, Some(calls));
        self.finish(results);
    }

    /// Return from the last block.
    fn finish(&mut self, results: Args) {
        self.ssa.blocks.last_mut().unwrap().end = End::Return(results);
        self.close();
        if !self.records.is_empty() {
            self.prune();
        }
    }

    /// Leave out the records that nothing reads. Reading a field can find what
    /// was put there instead.
    fn prune(&mut self) {
        let ssa = &mut self.ssa;
        self.read.clear();
        self.read.resize(ssa.repr.len(), false);
        for block in &ssa.blocks {
            let (End::Jump(_, args) | End::Return(args)) = block.end else {
                continue;
            };
            for v in &ssa.operands[args.range()] {
                self.read[v.index()] = true;
            }
        }
        for (v, inst) in ssa.code.iter_mut().rev() {
            if matches!(inst, Inst::Record(_)) && !self.read[v.index()] {
                *inst = Inst::Num(0);
                ssa.repr[v.index()] = Repr::NUMERAL;
            }
            inst.inputs(&ssa.operands, |x| self.read[x.index()] = true);
        }
    }

    /// End the instructions of the current block.
    fn close(&mut self) {
        let end = narrow(self.ssa.code.len());
        if let Some(block) = self.ssa.blocks.last_mut() {
            block.code.end = end;
        }
    }

    /// Start a block with these parameters. Return the first.
    fn start(&mut self, params: impl Iterator<Item = Repr>) -> Val {
        self.close();
        let first = self.ssa.repr.len();
        self.ssa.repr.extend(params);
        let code = narrow(self.ssa.code.len());
        self.ssa.blocks.push(Block {
            params: narrow(first)..narrow(self.ssa.repr.len()),
            code: code..code,
            end: End::Return(Args::default()),
        });
        Val::new(first)
    }

    /// End a block that isn't the last. One without instructions only passes its
    /// parameters on, so the target can skip it. If a later block can read them,
    /// a number that nothing uses prevents that.
    fn end(&mut self, end: End, read: bool) {
        let block = self.ssa.blocks.last_mut().unwrap();
        block.end = end;
        if read && !block.params.is_empty() && block.range().start == self.ssa.code.len() {
            self.push(Inst::Num(0), Repr::NUMERAL);
        }
    }

    fn push(&mut self, inst: Inst, repr: Repr) -> Val {
        let v = Val::new(self.ssa.repr.len());
        self.ssa.repr.push(repr);
        self.ssa.code.push((v, inst));
        v
    }

    const fn block(&self) -> BlockId {
        BlockId::new(self.ssa.blocks.len() - 1)
    }

    /// Append a function to the current block. Its values are called what `names`
    /// says from `base`, which has its arguments. Return its results.
    fn copy(&mut self, f: Body<'_>, base: usize, calls: Option<&Calls<'_>>) -> Args {
        let first = self.starts.len();
        let literals = narrow(self.ssa.literals.len());
        self.ssa.literals.extend_from_slice(f.literals);
        let mut results = Args::default();
        for (i, block) in f.blocks.iter().enumerate() {
            if i != 0 {
                let new = self.start(block.params().map(|p| f.repr[p.index()]));
                for (i, p) in block.params().enumerate() {
                    self.names[base + p.index()] = new + i;
                }
            }
            self.starts.push(self.block());
            self.code(f, base, literals, &f.code[block.range()], calls);
            let end = match block.end {
                End::Return(args) => {
                    results = self.renamed(f, base, args);
                    continue;
                }
                End::Jump(to, args) => End::Jump(to, self.renamed(f, base, args)),
                End::Branch(test, yes, no) => End::Branch(self.names[base + test.index()], yes, no),
            };
            self.end(end, !block.code.is_empty());
        }
        self.targets(first);
        self.starts.truncate(first);
        results
    }

    /// Correct the jumps of a function whose blocks start at `starts[first..]`.
    /// A block can have become several. The last has its end.
    fn targets(&mut self, first: usize) {
        let starts = &self.starts[first..];
        for next in &starts[1..] {
            match &mut self.ssa.blocks[next.index() - 1].end {
                End::Jump(to, _) => *to = starts[to.index()],
                End::Branch(_, yes, no) => {
                    *yes = starts[yes.index()];
                    *no = starts[no.index()];
                }
                End::Return(_) => {}
            }
        }
    }

    /// Append the instructions of one block.
    fn code(
        &mut self,
        f: Body<'_>,
        base: usize,
        literals: u32,
        code: &[(Val, Inst)],
        calls: Option<&Calls<'_>>,
    ) {
        let mut code = code.iter();
        while let Some(&(v, inst)) = code.next() {
            let (Some(calls), Inst::Call(to, args)) = (calls, inst) else {
                self.instruction(f, base, literals, (v, inst));
                continue;
            };
            let Function {
                state, signature, ..
            } = calls.functions[to.index()];
            let looping = calls.sites[self.calls].looping;
            self.calls += 1;
            if let Some(body) = calls.body(state, looping) {
                let more = results_after(code.as_slice());
                self.inline(f, body, args, v, more);
                code = code.as_slice()[more..].iter();
            } else if signature.is_empty() {
                self.instruction(f, base, literals, (v, inst));
            } else {
                let more = self.call(f, base, (v, to, args), signature, calls.shapes);
                code = code.as_slice()[more..].iter();
            }
        }
    }

    fn renamed(&mut self, f: Body<'_>, base: usize, args: Args) -> Args {
        let names = &self.names[base..];
        self.ssa
            .arguments(f.args(args).iter().map(|v| names[v.index()]))
    }

    /// Copy the body of a function that `f` calls. `v` and the `more` values after
    /// it are the results.
    fn inline(&mut self, f: Body<'_>, body: Body<'_>, args: Args, v: Val, more: usize) {
        let base = self.names.len();
        self.names.reserve(body.repr.len());
        for x in f.args(args) {
            self.names.push(self.names[x.index()]);
        }
        self.convert(base, body.repr, args.len());
        self.names.resize(base + body.repr.len(), Val::NONE);
        let results = self.copy(body, base, None);
        self.names.truncate(base);
        self.names.extend_from_slice(self.ssa.args(results));
        self.convert(base, &f.repr[v.index()..], more + 1);
        for i in 0..=more {
            self.names[v.index() + i] = self.names[base + i];
        }
        self.names.truncate(base);
    }

    /// Give the names from `base` the types in `to`. A value that can't have its
    /// new type as it is becomes the parameter of another block.
    fn convert(&mut self, base: usize, to: &[Repr], n: usize) {
        let repr = &self.ssa.repr;
        let names = &self.names[base..base + n];
        let other: Vec<_> = (0..n)
            .filter(|&i| !replaces(repr[names[i].index()], to[i]))
            .collect();
        if other.is_empty() {
            return;
        }
        let args = self.ssa.arguments(other.iter().map(|&i| names[i]));
        let next = BlockId::new(self.ssa.blocks.len());
        self.end(End::Jump(next, args), true);
        let first = self.start(other.iter().map(|&i| to[i]));
        for (k, &i) in other.iter().enumerate() {
            self.names[base + i] = first + k;
        }
    }

    #[expect(
        clippy::inline_always,
        reason = "it runs for every instruction, in two places"
    )]
    #[inline(always)]
    fn instruction(&mut self, f: Body<'_>, base: usize, literals: u32, (v, inst): (Val, Inst)) {
        let mut inst = inst;
        match &mut inst {
            Inst::Literal(start, end) | Inst::Numeral(start, end) => {
                *start += literals;
                *end += literals;
            }
            inst => {
                if let Some(args) = inst.args() {
                    *args = self.renamed(f, base, *args);
                } else {
                    inst.rename(|x| self.names[base + x.index()]);
                }
            }
        }
        let repr = f.repr[v.index()];
        let known = self.known(inst, repr);
        let value = known.unwrap_or_else(|| self.push(inst, repr));
        if let Inst::Record(args) = inst {
            self.records.push((value, args));
        }
        self.names[base + v.index()] = value;
    }

    /// A value that already has what an instruction computes.
    fn known(&self, inst: Inst, repr: Repr) -> Option<Val> {
        let Inst::Field(base, i) = inst else {
            return None;
        };
        let record = self.records.binary_search_by_key(&base, |r| r.0).ok()?;
        let &x = self.ssa.args(self.records[record].1).get(wide(i))?;
        replaces(self.ssa.repr[x.index()], repr).then_some(x)
    }
}

/// The functions that the one being written can call.
struct Calls<'a> {
    /// The calls of the function being written, in order.
    sites: &'a [Site],
    copied: &'a Bodies,
    functions: &'a [Function],
    shapes: &'a Shapes,
}

impl<'a> Calls<'a> {
    /// The body to copy in place of a call.
    fn body(&self, state: State, looping: bool) -> Option<Body<'a>> {
        match state {
            State::Small(i) => Some(self.copied.get(wide(i))),
            State::Large(i) if looping => Some(self.copied.get(wide(i))),
            _ => None,
        }
    }
}
