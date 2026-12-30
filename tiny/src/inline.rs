//! Keep the checked functions until all of them are known. Then copy each small
//! one to where it's called and pass the rest on, callees first.

use crate::{
    Emitter,
    check::{END_RECORD, RECORD},
    loops::Loops,
    share::Program,
    ssa::{Args, Block, BlockId, End, FunId, Inst, Repr, Ssa, Val, narrow, wide},
};

mod unpack;
use unpack::{Shapes, Source};

/// The most instructions in a small function, except numbers.
const SMALL: usize = 14;

/// Functions in shared arrays, so that keeping one allocates nothing.
#[derive(Default)]
struct Bodies {
    all: Ssa,
    /// Where each function ends in every array.
    ends: Vec<[usize; 5]>,
}

/// Leave room for this many values, and for fewer of what a function has less of.
fn reserve(f: &mut Ssa, values: usize) {
    f.repr.reserve(values);
    f.blocks.reserve(values / 4);
    f.code.reserve(values);
    f.operands.reserve(values / 2);
    f.literals.reserve(values / 8);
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
        reserve(&mut self.all, 2048);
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
    /// Its place in `Functions::small`.
    Small(u32),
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
    /// Whether some call remains.
    called: bool,
    /// Whether a function in the same cycle calls it and came first.
    fixed: bool,
    /// Where `Functions::shapes` has its signature, if it takes or returns the
    /// fields of a record instead.
    signature: Args,
    constant: bool,
    framed: bool,
    /// The functions that it calls.
    calls: Args,
}

#[derive(Default)]
pub(crate) struct Functions {
    /// Whether to optimize the whole program first.
    pub(crate) release: bool,
    /// The program, if so.
    whole: Vec<(usize, Ssa)>,
    all: Bodies,
    small: Bodies,
    /// Every function by its number.
    table: Vec<Function>,
    calls: Vec<usize>,
    constants: Vec<usize>,
    out: Writer,
    next: Writer,
    shapes: Shapes,
    loops: Loops,
    share: Program,
}

impl Functions {
    pub(crate) fn add(&mut self, id: usize, f: &Ssa) {
        if self.release {
            self.whole.push((id, f.clone()));
            return;
        }
        if self.table.is_empty() {
            self.all.reserve();
            reserve(&mut self.out.ssa, 256);
            reserve(&mut self.next.ssa, 256);
            self.shapes.reserve();
            self.small.reserve();
        }
        let first = self.calls.len();
        for &(_, inst) in &f.code {
            if let Inst::Call(to, _) = inst {
                self.calls.push(to.index());
            }
        }
        if self.table.len() <= id {
            self.table.resize(id + 1, Function::default());
        }
        self.table[id] = Function {
            body: narrow(self.all.push(f)),
            constant: f.constant,
            framed: f.framed,
            calls: Args::new(first..self.calls.len()),
            ..Function::default()
        };
        if f.constant {
            self.constants.push(id);
        }
    }

    /// Pass on every function that a constant or `main!` still calls.
    pub(crate) fn finish(&mut self, emitter: &mut dyn Emitter) {
        if std::mem::take(&mut self.release) {
            let mut whole = std::mem::take(&mut self.whole);
            crate::release::optimize(&mut whole);
            for (id, f) in &whole {
                self.add(*id, f);
            }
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
                let to = self.calls[i];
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
        for &to in &self.calls[f.calls.range()] {
            let to = &mut self.table[to];
            let small = matches!(to.state, State::Small(_));
            to.called |= !small;
            to.fixed |= to.state == State::Open;
            inlines |= small || !to.signature.is_empty();
        }
        let out = &mut self.out;
        if inlines {
            let calls = Calls {
                small: &self.small,
                functions: &self.table,
                shapes: &self.shapes,
            };
            out.function(body, &calls);
        } else {
            out.whole(body);
        }
        out.ssa.constant = f.constant;
        out.ssa.framed = f.framed;
        // A function that called this one first still needs it.
        let small = small(&out.ssa);
        if small {
            self.table[id].state = State::Small(narrow(self.small.push(&out.ssa)));
        }
        if !small {
            self.unpack(id);
        }
        if !small || self.table[id].called {
            self.loops.run(&mut self.out.ssa);
            self.share.add(id, &mut self.out.ssa, emitter);
        }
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

/// Whether to copy a function to where it's called.
fn small(f: &Ssa) -> bool {
    let counted = |c: &&(Val, Inst)| !matches!(c.1, Inst::Num(_));
    let back = |(i, b): (usize, &Block)| matches!(b.end, End::Jump(to, _) if to.index() <= i);
    !f.constant
        && !f.framed
        && f.code.len() <= 2 * SMALL
        && f.code.iter().filter(counted).count() + f.blocks.len() <= SMALL
        && !f.blocks.iter().enumerate().any(back)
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
            let signature = calls.functions[to.index()].signature;
            if let Some(body) = calls.body(to) {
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
    small: &'a Bodies,
    functions: &'a [Function],
    shapes: &'a Shapes,
}

impl<'a> Calls<'a> {
    /// The body to copy in place of a call, if it's small.
    fn body(&self, to: FunId) -> Option<Body<'a>> {
        match self.functions[to.index()].state {
            State::Small(i) => Some(self.small.get(wide(i))),
            _ => None,
        }
    }
}
