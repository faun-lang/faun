//! Keep the checked functions until all of them are known. Then copy some of them
//! to where they're called and pass the rest on, callees first.

use crate::{
    Emitter,
    check::{BYTES, END_RECORD, FAILED, RECORD, TEXT, payload},
    loops::Loops,
    share::Program,
    ssa::{Args, Bin, Block, BlockId, End, Expressions, Host, Inst, Repr, Ssa, Val, narrow, wide},
};

mod columns;
mod flat;
mod guards;
mod holes;
mod joined;
mod literals;
mod project;
mod recurrence;
mod series;
mod sizes;
mod slices;
mod streams;
mod tags;
mod trees;
mod unpack;
mod unroll;
mod windows;
use unpack::{Shape, Shapes, Source};

/// The most work to copy to any number of callers.
const SMALL: usize = 14;
/// The most work to copy to a single caller that runs it once.
const LARGE: usize = 100;
/// The same when the call repeats, and the body makes calls of its own or several
/// edits. Each run would save registers for those calls.
const SINGLE: usize = 220;
/// The most work in all the copies of a body whose calls repeat.
const COPY_LIMIT: usize = 2 * LARGE;

/// Visit blocks backwards so a back edge marks the loop before its first call.
fn blocks(blocks: &[Block]) -> impl Iterator<Item = (&Block, bool)> {
    let mut outer = usize::MAX;
    blocks.iter().enumerate().rev().map(move |(i, block)| {
        if let End::Jump(to, _) = block.end
            && to.index() <= i
        {
            outer = outer.min(to.index());
        }
        (block, outer <= i)
    })
}

/// Functions in shared arrays, so that keeping one allocates nothing.
#[derive(Default)]
struct Bodies {
    all: Ssa,
    /// Where each function ends in every array.
    ends: Vec<[usize; 6]>,
}

#[derive(Clone, Copy)]
struct Body<'a> {
    repr: &'a [Repr],
    blocks: &'a [Block],
    code: &'a [(Val, Inst)],
    operands: &'a [Val],
    literals: &'a [i64],
    absent: &'a [(Val, Val)],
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
        Body::of(f).append_to(all);
        self.ends.push([
            all.repr.len(),
            all.blocks.len(),
            all.code.len(),
            all.operands.len(),
            all.literals.len(),
            all.absent.len(),
        ]);
        self.ends.len() - 1
    }

    fn start(&self, n: usize) -> [usize; 6] {
        n.checked_sub(1).map_or([0; 6], |n| self.ends[n])
    }

    /// Where a function's values start, and what it returns. Each result names an
    /// existing value.
    fn results(&self, n: usize) -> (usize, &[Val]) {
        let all = &self.all;
        let from = self.start(n);
        let End::Return(args) = all.blocks[self.ends[n][1] - 1].end else {
            unreachable!("a function returns from its last block")
        };
        (from[0], &all.operands[from[3]..][args.range()])
    }

    fn get(&self, n: usize) -> Body<'_> {
        let all = &self.all;
        let from = self.start(n);
        let to = self.ends[n];
        Body {
            repr: &all.repr[from[0]..to[0]],
            blocks: &all.blocks[from[1]..to[1]],
            code: &all.code[from[2]..to[2]],
            operands: &all.operands[from[3]..to[3]],
            literals: &all.literals[from[4]..to[4]],
            absent: &all.absent[from[5]..to[5]],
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
            absent: &f.absent,
        }
    }

    fn append_to(self, ssa: &mut Ssa) {
        ssa.repr.extend_from_slice(self.repr);
        ssa.blocks.extend_from_slice(self.blocks);
        ssa.code.extend_from_slice(self.code);
        ssa.operands.extend_from_slice(self.operands);
        ssa.literals.extend_from_slice(self.literals);
        ssa.absent.extend_from_slice(self.absent);
    }

    /// The number that this returns, if it only combines literals.
    fn number(self) -> Option<i64> {
        let [block] = self.blocks else { return None };
        let End::Return(args) = block.end else {
            return None;
        };
        let &[result] = self.args(args) else {
            return None;
        };
        let mut values: Vec<(Val, i64)> = vec![];
        for &(v, inst) in self.code {
            let value = |v: Val| values.iter().find(|x| x.0 == v).map(|x| x.1);
            let ty = self.repr[v.index()];
            let n = match inst {
                Inst::Num(n) => n,
                Inst::Binary(op, a, b) if ty == Repr::WORD => {
                    Writer::wrap(op, value(a)?, value(b)?)?
                }
                Inst::Binary(op, a, b) if ty.exact() || ty == Repr::NUMERAL => {
                    op.fold(value(a)?, value(b)?).filter(|&n| n >= 0)?
                }
                _ => return None,
            };
            values.push((v, n));
        }
        values.iter().find(|x| x.0 == result).map(|x| x.1)
    }

    fn linear(&self) -> bool {
        self.blocks.iter().enumerate().all(|(i, b)| match b.end {
            End::Jump(to, _) => to.index() == i + 1,
            End::Return(_) => true,
            End::Branch(..) => false,
        })
    }

    /// A straight-line call costs no extra branches when repeated.
    /// Copying a list update into a chain of them lets
    /// all the updates after the first use the same private list.
    fn straight_line(&self, repeated: u32) -> bool {
        self.linear()
            && (repeated > 0
                || self
                    .code
                    .iter()
                    .any(|c| matches!(c.1, Inst::Host(Host::Private, _))))
    }

    /// A caller can test a result or read a fresh record's fields directly.
    /// In that case the empty jumps passing them on can disappear too.
    fn passes_fields(self, excess: usize) -> bool {
        let Some(result) = self.result().filter(|r| r.is_record()) else {
            return false;
        };
        let fresh = matches!(self.code.last(), Some((v, Inst::Record(_))) if Some(*v) == self.final_value());
        (result.can_fail() || fresh)
            && excess <= self.blocks.len()
            && self
                .blocks
                .iter()
                .filter(|b| b.code.is_empty() && matches!(b.end, End::Jump(..)))
                .count()
                >= excess
    }

    fn arity(&self) -> usize {
        self.blocks[0].params.len()
    }

    fn args(&self, args: Args) -> &[Val] {
        &self.operands[args.range()]
    }

    /// The instructions of its blocks. Other code can be left from an earlier version.
    fn run(&self) -> impl DoubleEndedIterator<Item = &(Val, Inst)> {
        self.blocks.iter().flat_map(|b| &self.code[b.range()])
    }

    /// Visit each value that the function reads.
    fn each_read(self, mut read: impl FnMut(Val)) {
        for &(_, inst) in self.code {
            inst.inputs(self.operands, &mut read);
        }
        for block in self.blocks {
            match block.end {
                End::Jump(_, args) | End::Return(args) => {
                    self.args(args).iter().copied().for_each(&mut read);
                }
                End::Branch(v, ..) => read(v),
            }
        }
    }

    /// How often the function reads each value.
    fn read_counts(self) -> Vec<u32> {
        let mut counts = vec![0; self.repr.len()];
        self.each_read(|x| counts[x.index()] += 1);
        counts
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum State {
    #[default]
    Unseen,
    /// Its callees come first. One of them can call it again.
    Open,
    /// A root or a function whose signature a caller in this cycle already used.
    Fixed,
    Done,
    /// A search changes one index on each trip around the loop.
    Inline(Option<(Val, Repr)>),
}

#[derive(Clone, Copy, Default)]
struct Function {
    /// Its place in `Functions::all`.
    body: u32,
    state: State,
    /// Calls made once and calls inside loops or before a recursive step.
    sites: [u32; 2],
    /// How many of the former are in functions that only loops call.
    spread: u32,
    /// How many of the latter are only repeated because their caller is recursive.
    steps: u32,
    /// How many calls pass a constant text.
    literals: u32,
    recursive: bool,
    /// Where `Functions::shapes` has its signature, if it takes or returns the
    /// fields of a record instead.
    signature: Args,
    /// The fields of its result, if a function in the same cycle relies on them.
    result: Option<Args>,
    constant: bool,
    framed: bool,
}

#[derive(Default)]
pub(crate) struct Functions {
    all: Bodies,
    /// Every function by its number.
    table: Vec<Function>,
    constants: Vec<usize>,
    /// The caller and the function of each call outside a loop.
    edges: Vec<(usize, usize)>,
    /// The number that each of them gives, if it's computed while compiling.
    numbers: Vec<Option<i64>>,
    /// Caller and instruction of each possible tree or list fold.
    folds: Vec<(usize, usize)>,
    arrays: bool,
    projects: bool,
    /// Whether any function has an instruction that `Ssa::cuts` accepts.
    cuts: bool,
    out: Writer,
    spare: Ssa,
    shapes: Shapes,
    loops: Loops,
    share: Program,
}

impl Ssa {
    /// Whether one of these arguments is a constant text.
    fn passes_text(&self, args: Args) -> bool {
        self.args(args).iter().any(|&x| {
            self.repr[x.index()].stride() == 1 && matches!(self.earlier(x), Some(Inst::Literal(..)))
        })
    }

    /// A tree fold can follow other work. A list fold must follow its builder.
    fn may_fold(&self, block: &Block, i: usize, result: Val, args: Args) -> bool {
        let &[x, ..] = self.args(args) else {
            return false;
        };
        let ty = self.repr[x.index()];
        if result == Val::NONE {
            return false;
        }
        if ty.is_record() {
            return args.len() == 1 && self.repr[result.index()].exact();
        }
        let code = &self.code[block.range().start..i];
        ty.streamable() && streams::builder(code, x).is_some()
    }

    /// Whether this splits a text or makes a part of a list that can start after it does.
    fn cuts(&self, inst: Inst) -> bool {
        match inst {
            Inst::Host(Host::Sublist, args) => {
                !matches!(self.earlier(self.args(args)[1]), Some(Inst::Num(0)))
            }
            Inst::Host(Host::Suffix | Host::SplitText, _) => true,
            _ => false,
        }
    }
}

impl Functions {
    pub(crate) fn add(&mut self, id: usize, f: &Ssa) {
        if self.table.is_empty() {
            self.all.reserve();
            self.out.ssa.reserve(256);
            self.shapes.reserve();
        }
        self.known(id);
        for (block, looping) in blocks(&f.blocks) {
            for i in block.range().rev() {
                let (v, inst) = f.code[i];
                self.arrays |= inst.makes_array();
                self.projects |= f.projects(v, inst);
                self.cuts |= f.cuts(inst);
                self.prepend(f, inst);
                if let Inst::Call(to, args) = inst {
                    self.known(to.index());
                    // Earlier calls can run again on the next recursive step.
                    if to.index() == id {
                        self.table[id].recursive = true;
                        continue;
                    }
                    self.call(id, to.index(), looping);
                    self.table[to.index()].literals += u32::from(f.passes_text(args));
                    if f.may_fold(block, i, v, args) {
                        self.folds.push((id, i));
                    }
                }
            }
        }
        let body = self.all.push(f);
        self.fill_numbers(body);
        self.table[id].body = narrow(body);
        self.table[id].constant = f.constant;
        self.table[id].framed = f.framed;
        if f.constant {
            self.constants.push(id);
            self.numbers.push(self.all.get(body).number());
        }
    }

    /// Note the function whose result gets an item in front.
    fn prepend(&mut self, f: &Ssa, inst: Inst) {
        if let Inst::Host(Host::Cons, args) = inst
            && let Some(Inst::Call(to, _)) = f.earlier(f.args(args)[0])
        {
            self.share.prepended.push(to);
        }
    }

    /// Replace each read of a constant with its number if that's known.
    fn fill_numbers(&mut self, body: usize) {
        if self.numbers.iter().all(Option::is_none) {
            return;
        }
        let start = self.all.start(body);
        let Ssa { code, repr, .. } = &mut self.all.all;
        for (v, inst) in &mut code[start[2]..] {
            if let Inst::Global(slot @ 1..) = *inst
                && let Some(&Some(n)) = self.numbers.get(usize::from(slot) - 1)
            {
                *inst = Inst::Num(n);
                let repr = &mut repr[start[0] + v.index()];
                if repr.exact() {
                    *repr = Repr::NUMERAL;
                }
            }
        }
    }

    /// Count a call from one function to another.
    fn call(&mut self, from: usize, to: usize, looping: bool) {
        let repeated = looping || self.table[from].recursive;
        let callee = &mut self.table[to];
        callee.sites[usize::from(repeated)] += 1;
        callee.steps += u32::from(repeated && !looping);
        if !repeated {
            self.edges.push((from, to));
        }
    }

    fn known(&mut self, id: usize) {
        if self.table.len() <= id {
            self.table.resize(id + 1, Function::default());
        }
    }

    /// Fill in the argument of a recursive read once all dependencies have slots. Until
    /// then it's the number of the demand, below zero.
    pub(crate) fn set_slot(&mut self, reader: usize, demand: usize, slot: u16) -> Option<()> {
        let body = wide(self.table.get(reader)?.body);
        let f = self.all.get(body);
        let number = -1 - i64::from(narrow(demand));
        let at = f.code.iter().find_map(|c| {
            let Inst::Host(Host::Demand, args) = c.1 else {
                return None;
            };
            let slot = f.args(args)[0];
            let found = |c: &(Val, Inst)| c.0 == slot && matches!(c.1, Inst::Num(n) if n == number);
            f.code.iter().position(found)
        })?;
        let first = self.all.start(body)[2];
        self.all.all.code[first + at].1 = Inst::Num(i64::from(slot.checked_sub(1)?));
        Some(())
    }

    /// Pass on every function that a constant or `main!` still calls.
    pub(crate) fn finish(
        &mut self,
        emitter: &mut dyn Emitter,
        types: &crate::check::Types,
        tagged: &crate::ssa::Tagged,
    ) {
        self.out.tagged = *tagged;
        self.shapes.tagged = *tagged;
        emitter.tagged(tagged);
        let first_worker = self.table.len();
        self.fuse();
        if self.cuts {
            self.slices(types);
        }
        if self.arrays {
            self.series();
        }
        self.project();
        if self.arrays || self.table.len() > 1 {
            self.sizes(types);
        }
        self.spread();
        self.finish_each(first_worker, emitter);
    }

    /// Finish each function after those that it calls. The functions from
    /// `first_worker` on return what several others did.
    fn finish_each(&mut self, first_worker: usize, emitter: &mut dyn Emitter) {
        let mut open = vec![];
        for i in 0..=self.constants.len() {
            let root = self.constants.get(i).copied().unwrap_or_default();
            open.push((root, 0, false));
            self.table[root].state = State::Fixed;
            'next: while let Some((id, start, mut inlines)) = open.pop() {
                let body = self.all.get(wide(self.table[id].body));
                for (i, &(_, inst)) in body.code.iter().enumerate().skip(start) {
                    let Inst::Call(to, _) = inst else { continue };
                    let f = &mut self.table[to.index()];
                    match f.state {
                        State::Unseen => {
                            f.state = State::Open;
                            open.push((id, i, inlines));
                            open.push((to.index(), 0, false));
                            continue 'next;
                        }
                        State::Open if to.index() != id => {
                            open.push((id, i, inlines));
                            self.fix(to.index());
                            continue 'next;
                        }
                        State::Open => {}
                        State::Fixed => inlines |= !f.signature.is_empty(),
                        State::Inline(_) => inlines = true,
                        // Fusion moves the result to the earlier call.
                        // Copy the caller to renumber its values in order.
                        State::Done => {
                            inlines |= to.index() >= first_worker || !f.signature.is_empty();
                        }
                    }
                }
                self.function(id, inlines, emitter);
            }
        }
    }

    /// Find the calls that are outside a loop but in a function that only loops call.
    fn spread(&mut self) {
        let Self { edges, table, .. } = self;
        let mut again = true;
        while std::mem::take(&mut again) {
            edges.retain(|&(from, to)| {
                let often = table[from].looped() && !table[from].recursive;
                table[to].spread += u32::from(often);
                again |= often;
                !often
            });
        }
    }

    /// A caller needs the signature of a function that isn't done yet. It takes
    /// its parameters whole, but can return a result in parts.
    fn fix(&mut self, id: usize) {
        self.table[id].state = State::Fixed;
        if self.table[id].result.is_none() {
            self.agree(id);
        }
        let f = self.table[id];
        if let Some(result) = f.result {
            let arity = self.all.get(wide(f.body)).arity();
            self.table[id].signature = self.shapes.fixed(arity, result);
        }
    }

    /// Find a layout for the result of a function that suits every function whose
    /// result it can pass on. None of them needs to know how the others end.
    fn agree(&mut self, id: usize) {
        let repr = self.all.get(wide(self.table[id].body)).result();
        let Some(repr) = repr.filter(|r| r.is_record()) else {
            return;
        };
        let mut known = vec![(id, Shape::Open)];
        let mut layout = Shape::Open;
        for sure in [false, true] {
            let mut i = 0;
            while let Some(&(id, shape)) = known.get(i) {
                i += 1;
                if shape != Shape::Open {
                    continue;
                }
                let f = self.table[id];
                if f.constant || f.framed {
                    return;
                }
                let body = self.all.get(wide(f.body));
                let new = self
                    .shapes
                    .agree(body, id, layout, repr, &self.table, &mut known);
                if sure && new != layout {
                    return;
                }
                if new != Shape::Whole {
                    layout = new;
                }
            }
        }
        // A call that returns just one of them would look like one that isn't split.
        if let Shape::Fields(fields) = layout
            && fields.len() > 1
        {
            for (id, _) in known.iter().filter(|k| k.1 == Shape::Open) {
                self.table[*id].result = Some(fields);
            }
        }
    }

    fn function(&mut self, id: usize, inlines: bool, emitter: &mut dyn Emitter) {
        let f = self.table[id];
        self.table[id].state = State::Done;
        let body = self.all.get(wide(f.body));
        let out = &mut self.out;
        let base = self.all.start(wide(f.body))[0];
        let calls = Calls {
            id,
            all: &self.all,
            constants: &self.constants,
            functions: &self.table,
            shapes: &self.shapes,
            often: f.often(),
        };
        let inlines = inlines || body.unrolls(&calls);
        let body = if inlines {
            out.function(body, &calls, base);
            Body::of(&out.ssa)
        } else {
            body
        };
        let entry = &mut self.table[id];
        let sizes = out.bounds.get(base..).unwrap_or_default();
        let keep = entry.keep(body, id, f.state == State::Fixed, sizes);
        let unpack = !f.constant && !f.framed && id != 0 && f.state != State::Fixed;
        let signature = keep.then(|| self.shapes.find(body, id, unpack, f.result));
        let signature = signature.flatten();
        if inlines && entry.state != State::Done {
            entry.body = narrow(self.all.push(&out.ssa));
        }
        if !keep {
            return;
        }
        if let Some(signature) = signature {
            self.unpack(id, signature, inlines);
        } else if !inlines {
            out.clear();
            self.all.get(wide(f.body)).append_to(&mut out.ssa);
            out.prune();
        }
        self.emit(id, f.body, f.state != State::Fixed, emitter);
    }

    /// Form counted loops and drop the fallback arms of redundant checks.
    fn emit(&mut self, id: usize, body: u32, open: bool, emitter: &mut dyn Emitter) {
        self.out.whole_results(&mut self.spare);
        flat::flatten(&mut self.out.ssa);
        let f = self.table[id];
        let mut windows = false;
        if f.recursive && !f.framed {
            if self.out.recurrence(id, &mut self.spare) {
                self.table[id].state = State::Done;
                self.pass_on(id, body, false, emitter);
                return;
            }
            // Keep the original as the fallback. Only the guard and counted
            // loop go into the caller, with the same unpacked arguments.
            let inline = open && f.sites == [0, 1] && self.shapes.whole_result(f.signature);
            windows = self.out.windows(id, &mut self.spare, inline);
            if windows && inline {
                self.table[id].state = State::Inline(None);
                self.table[id].body = narrow(self.all.push(&self.out.ssa));
                std::mem::swap(&mut self.out.ssa, &mut self.spare);
            }
        }
        self.loops.often = f.often();
        if self.loops.run(&mut self.out.ssa, emitter.vectors()) {
            self.out.prune();
        }
        if !windows {
            self.fill_holes(id, body, emitter);
        }
        self.pass_on(id, body, open && !f.recursive && !f.framed, emitter);
    }

    /// Finish a function whose parameters start with those of another body.
    fn pass_on(&mut self, id: usize, body: u32, storage: bool, emitter: &mut dyn Emitter) {
        let f = self.table[id];
        self.parameter_ranges(wide(body), f.signature);
        let ssa = &mut self.out.ssa;
        (ssa.constant, ssa.framed) = (f.constant, f.framed);
        self.share.add(id, ssa, storage, emitter);
    }

    /// Unpack from the original body, or from the one just written.
    fn unpack(&mut self, id: usize, signature: Args, inlines: bool) {
        let out = &mut self.out;
        let entry = &mut self.table[id];
        // Some caller may already use the first signature.
        if entry.signature.is_empty() {
            entry.signature = signature;
        }
        let signature = entry.signature;
        // A copy would still call itself with the old arguments and results.
        if !signature.is_empty() && entry.recursive {
            entry.state = State::Done;
        }
        let f = if inlines {
            std::mem::swap(&mut out.ssa, &mut self.spare);
            Body::of(&self.spare)
        } else {
            self.all.get(wide(entry.body))
        };
        let nested = out.unpack(Source {
            f,
            id,
            signature,
            shapes: &self.shapes,
        });
        // A field passed to a join may itself be a fresh record.
        // Only split block parameters now. The calling convention is fixed.
        if nested && let Some(signature) = self.shapes.find(Body::of(&out.ssa), id, false, None) {
            std::mem::swap(&mut out.ssa, &mut self.spare);
            out.unpack(Source {
                f: Body::of(&self.spare),
                id,
                signature,
                shapes: &self.shapes,
            });
        }
    }
}

/// How many of the instructions after a call read its other results.
fn results_after(code: &[(Val, Inst)]) -> usize {
    code.iter()
        .take_while(|c| matches!(c.1, Inst::Result(_)))
        .count()
}

impl Function {
    /// Whether every call is in a loop or in a function that only loops call.
    const fn looped(&self) -> bool {
        let [once, repeated] = self.sites;
        once == self.spread && once + repeated != 0 && self.steps == 0
    }

    /// Whether the function calls itself, or a loop can call it many times.
    const fn often(&self) -> bool {
        self.recursive || self.sites[1] + self.spread != 0
    }

    /// The work in a body, calls to other functions and edits of packed lists.
    fn cost(&mut self, f: Body<'_>, id: usize) -> (usize, usize, usize) {
        // After substitution the arm that made a recursive call can be gone.
        self.recursive = false;
        // A call can spill registers, and a write can need a private copy.
        // Charge each as much as a branch with two arms and a join.
        let (mut edits, mut calls) = (0, 0);
        let size = f
            .code
            .iter()
            .map(|&(v, inst)| match inst {
                Inst::Num(_)
                | Inst::Field(..)
                | Inst::Record(..)
                | Inst::Result(..)
                | Inst::Read(_, _, 1..)
                | Inst::Store(_, _, _, 1..)
                | Inst::Replace(_, _, _, 1..) => 0,
                // Consecutive edits can share the first check for a private list.
                Inst::Host(Host::Private, _) if f.repr[v.index()].packed() => {
                    edits += 1;
                    if edits == 1 { 4 } else { 1 }
                }
                Inst::Call(to, _) if to.index() == id => {
                    self.recursive = true;
                    1
                }
                Inst::Call(..) => {
                    calls += 1;
                    4
                }
                Inst::Host(..) | Inst::Store(..) | Inst::StoreBytes(..) | Inst::Replace(..) => 4,
                _ => 1,
            })
            .sum::<usize>()
            + f.blocks.len();
        (size, calls, edits)
    }

    /// The most work to copy to every caller. A copy removes a call, so it can
    /// be larger where calls repeat or where the function has no other caller.
    fn most(&self, f: Body<'_>, calls: usize, edits: usize) -> usize {
        let [once, repeated] = self.sites;
        match once + repeated {
            // A chain of edits can share the caller's check for a private list.
            1 if (repeated == 1 && calls > 1) || edits > 1 => SINGLE,
            // The body only moves, and loses the call.
            1 if repeated == 1 => usize::MAX,
            1 => LARGE,
            0 => SMALL,
            _ if f.straight_line(repeated) => LARGE,
            // Each copy knows the text, so it compares it without a call.
            n if 2 * self.literals > n => SMALL.max(2 * COPY_LIMIT / wide(n)),
            n if once == 0 || self.looped() => SMALL.max(COPY_LIMIT / wide(n)),
            _ => SMALL,
        }
    }

    /// Choose where to copy this body and whether any call still needs it.
    /// A root or a function already called in a cycle must stay.
    fn keep(&mut self, f: Body<'_>, id: usize, fixed: bool, sizes: &[sizes::Size]) -> bool {
        if self.constant || self.framed || f.counts() {
            return true;
        }
        // Copies can add up to many instructions even if they cost nothing.
        if self.sites != [0, 1] && f.code.len() > 2 * SINGLE {
            return true;
        }
        let single = self.sites[0] + self.sites[1] == 1;
        let (size, calls, edits) = self.cost(f, id);
        let called = fixed || self.recursive;
        if self.recursive
            && !fixed
            && size <= LARGE
            && single
            && let Some(index) = f.search(id)
        {
            let known = sizes.get(index.index()).is_some_and(|s| s.small());
            let ty = if known { Repr::NUMERAL } else { Repr::WORD };
            self.state = State::Inline(Some((index, ty)));
            return false;
        }
        let limit = if called {
            SMALL
        } else {
            self.most(f, calls, edits)
        };
        if size <= limit || !called && f.passes_fields(size - limit) {
            self.state = State::Inline(None);
            return called;
        }
        true
    }
}

/// Whether a value can take the place of one with another type, without a
/// change to any instruction that reads it.
fn replaces(value: Repr, other: Repr) -> bool {
    let record = |r: Repr| matches!(r.ty(), RECORD..=END_RECORD);
    let text = |r: Repr| matches!(r.ty(), TEXT | BYTES);
    value.ty() == other.ty()
        || record(value) && record(other)
        || text(value) && text(other)
        || matches!(value, Repr::NUMERAL | Repr::MISSING) && (other.exact() || other.wraps())
        || value.wraps() && other == Repr::NAT
        || value.owned().optional() == other.owned()
        // What a result holds, after a test ruled out an error.
        || payload(value.ty()) == Some(other.ty())
        // After the same test, a Nat also fits an Int without changing bits.
        || value.number() && other == Repr::INT
}

/// Writes one function, with others copied into it.
#[derive(Default)]
struct Writer {
    tagged: crate::ssa::Tagged,
    ssa: Ssa,
    /// Every record that this makes, in order, with its fields.
    records: Vec<(Val, Args)>,
    /// The status of each result in parts, whose fields are in `records`.
    statuses: Vec<(Val, Val)>,
    /// Whether to put those results together.
    whole: bool,
    /// Whether this is a step of an unrolled loop, which compares numbers from before it.
    unrolling: bool,
    /// What the values of the function being copied are called here.
    names: Vec<Val>,
    /// The position of the current search if all its values fit in a small natural.
    position: Option<Val>,
    /// Where the blocks of the function being copied start.
    starts: Vec<BlockId>,
    /// The values that something reads.
    read: Vec<bool>,
    /// What a jump or a call passes.
    passed: Vec<Val>,
    seen: Expressions,
    /// Field numbers and values in the constructors tracked by `bounds`.
    fields: Vec<(u32, Val)>,
    bounds: Vec<sizes::Size>,
    params: std::ops::Range<usize>,
}

impl Writer {
    fn clear(&mut self) {
        self.ssa.clear();
        self.records.clear();
        self.statuses.clear();
        self.params = 0..0;
    }

    fn function(&mut self, f: Body<'_>, calls: &Calls<'_>, base: usize) {
        self.clear();
        if !self.bounds.is_empty() {
            self.params = base..base + f.arity();
        }
        self.names.clear();
        self.names.resize(f.repr.len(), Val::NONE);
        let entry = &f.blocks[0];
        self.start(entry.params().map(|p| f.repr[p.index()]));
        for p in entry.params() {
            self.names[p.index()] = p;
        }
        let results = self.copy(f, 0, Some(calls), None);
        self.absent(f, 0);
        self.finish(results);
    }

    /// Return from the last block.
    fn finish(&mut self, results: Args) {
        self.ssa.blocks.last_mut().unwrap().end = End::Return(results);
        self.close();
        self.prune();
    }

    /// Leave out the records that nothing reads, and the fields that only
    /// those records read. A field can come from either arm of a branch.
    fn prune(&mut self) {
        if !self.guards() && self.records.is_empty() {
            return;
        }
        let ssa = &mut self.ssa;
        self.read.clear();
        self.read.resize(ssa.repr.len(), false);
        let mut trim = false;
        for i in (0..ssa.blocks.len()).rev() {
            trim |= Self::mark_end(ssa, i, &mut self.read);
            let code = ssa.blocks[i].range();
            for (v, inst) in ssa.code[code].iter_mut().rev() {
                if matches!(
                    inst,
                    Inst::Record(_)
                        | Inst::Read(..)
                        | Inst::Field(..)
                        | Inst::Length(_)
                        | Inst::Binary(..)
                ) && !self.read[v.index()]
                {
                    *inst = Inst::Num(0);
                    ssa.repr[v.index()] = Repr::NUMERAL;
                }
                inst.inputs(&ssa.operands, |x| self.read[x.index()] = true);
            }
        }
        if trim {
            for b in &mut ssa.blocks[1..] {
                b.params = Self::kept(&b.params, &self.read);
            }
        }
    }

    /// A forward jump knows which parameters the later code needs.
    /// Return whether it can leave any out.
    fn mark_end(ssa: &mut Ssa, i: usize, read: &mut [bool]) -> bool {
        let mut trim = false;
        let block = &ssa.blocks[i];
        let args = match block.end {
            End::Branch(v, ..) => {
                read[v.index()] = true;
                Args::default()
            }
            End::Return(args) => args,
            End::Jump(to, args) => {
                let params = &ssa.blocks[to.index()].params;
                // A loop can use its parameters before we see their uses.
                if to.index() <= i {
                    read[wide(params.start)..wide(params.end)].fill(true);
                }
                let keep = Self::kept(params, read);
                trim = keep.len() < args.len();
                let from = args.range().start + wide(keep.start - params.start);
                let args = Args::new(from..from + keep.len());
                ssa.blocks[i].end = End::Jump(to, args);
                args
            }
        };
        for v in ssa.args(args) {
            read[v.index()] = true;
        }
        trim
    }

    /// A block takes consecutive values. Keep the part from its first
    /// field that the caller reads through the last.
    fn kept(params: &std::ops::Range<u32>, read: &[bool]) -> std::ops::Range<u32> {
        let mut range = params.clone();
        while !range.is_empty() && !read[wide(range.start)] {
            range.start += 1;
        }
        while !range.is_empty() && !read[wide(range.end - 1)] {
            range.end -= 1;
        }
        range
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
    fn copy(
        &mut self,
        f: Body<'_>,
        base: usize,
        calls: Option<&Calls<'_>>,
        search: Option<(Val, Repr)>,
    ) -> Args {
        let first = self.starts.len();
        let literals = narrow(self.ssa.literals.len());
        self.ssa.literals.extend_from_slice(f.literals);
        if calls.is_none() && f.linear() {
            return self.chain(f, base, literals);
        }
        let mut results = Args::default();
        let mut blocks = f.blocks.iter().enumerate();
        while let Some((i, block)) = blocks.next() {
            self.enter(f, base, i, search);
            if let Some((p, _)) = search
                && i + 2 == f.blocks.len()
            {
                self.retry(f, base, literals, block, p);
                continue;
            }
            if let Some(calls) = calls
                && let Some(last) = self.unroll(f, i, calls)
            {
                if last > i {
                    blocks.nth(last - i - 1);
                }
                continue;
            }
            self.code(f, base, literals, &f.code[block.range()], calls);
            let end = match block.end {
                End::Return(args) => {
                    results = self.renamed(f, base, args);
                    continue;
                }
                end => self.renamed_end(f, base, end),
            };
            self.end(end, !block.code.is_empty());
        }
        self.targets(first);
        results
    }

    fn renamed_end(&mut self, f: Body<'_>, base: usize, end: End) -> End {
        match end {
            End::Return(args) => End::Return(self.renamed(f, base, args)),
            End::Jump(to, args) => End::Jump(to, self.renamed(f, base, args)),
            End::Branch(test, yes, no) => {
                let v = self.names[base + test.index()];
                self.number(v).map_or(End::Branch(v, yes, no), |n| {
                    End::Jump(if n == 0 { no } else { yes }, Args::default())
                })
            }
        }
    }

    /// An inlined body has no back edges. Without a branch each
    /// parameter has just one argument, as at the call itself.
    fn chain(&mut self, f: Body<'_>, base: usize, literals: u32) -> Args {
        for block in f.blocks {
            self.code(f, base, literals, &f.code[block.range()], None);
            match block.end {
                End::Jump(to, args) => {
                    let next = &f.blocks[to.index()];
                    for (p, x) in next.params().zip(f.args(args)) {
                        self.names[base + p.index()] = self.names[base + x.index()];
                    }
                    let first = wide(next.params.start);
                    self.convert(base + first, &f.repr[first..], args.len());
                }
                End::Return(args) => return self.renamed(f, base, args),
                End::Branch(..) => unreachable!(),
            }
        }
        unreachable!()
    }

    /// Correct the jumps of a function whose blocks start at `starts[first..]`.
    /// A block can have become several. The last has its end.
    fn targets(&mut self, first: usize) {
        let starts = &self.starts[first..];
        for pair in starts.windows(2) {
            let [last, next] = pair else { unreachable!() };
            // An unrolled loop maps its own jumps.
            if last == next {
                continue;
            }
            self.ssa.blocks[next.index() - 1]
                .end
                .each_target(|t| *t = starts[t.index()]);
        }
        self.starts.truncate(first);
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
            let callee = calls.functions[to.index()];
            if let State::Inline(search) = callee.state {
                let body = calls.all.get(wide(callee.body));
                let more = results_after(code.as_slice());
                self.inline(
                    f,
                    body,
                    args,
                    (v, more),
                    search,
                    (callee.signature, calls.shapes),
                );
                code = code.as_slice()[more..].iter();
            } else if callee.signature.is_empty() || to.index() == calls.id {
                self.instruction(f, base, literals, (v, inst));
            } else {
                let more = self.call(f, base, (v, to, args), callee.signature, calls.shapes);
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
    fn inline(
        &mut self,
        f: Body<'_>,
        body: Body<'_>,
        args: Args,
        (v, more): (Val, usize),
        search: Option<(Val, Repr)>,
        (signature, shapes): (Args, &Shapes),
    ) {
        let base = self.names.len();
        self.names.reserve(body.repr.len());
        if signature.is_empty() {
            for x in f.args(args) {
                self.names.push(self.names[x.index()]);
            }
        } else {
            self.split_pass(f.args(args), signature, shapes);
        }
        self.convert(base, body.repr, body.arity());
        self.names.resize(base + body.repr.len(), Val::NONE);
        let results = self.copy(body, base, None, search);
        self.absent(body, base);
        self.position = None;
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

    fn rename_inst(&mut self, f: Body<'_>, base: usize, literals: u32, mut inst: Inst) -> Inst {
        if let Inst::Literal(start, end) | Inst::Numeral(start, end) = &mut inst {
            *start += literals;
            *end += literals;
        } else if let Some(args) = inst.args() {
            *args = self.renamed(f, base, *args);
        } else {
            inst.rename(|x| self.names[base + x.index()]);
        }
        inst
    }

    #[expect(
        clippy::inline_always,
        reason = "it runs for every instruction, in two places"
    )]
    #[inline(always)]
    fn instruction(&mut self, f: Body<'_>, base: usize, literals: u32, (v, inst): (Val, Inst)) {
        let mut inst = self.rename_inst(f, base, literals, inst);
        let repr = f.repr[v.index()];
        if (!self.statuses.is_empty() || matches!(inst, Inst::Record(_)))
            && let Some(value) = self.split_result(&mut inst, repr)
        {
            self.names[base + v.index()] = value;
            return;
        }
        let inst = if let Inst::Binary(Bin::Or, a, b) = inst
            && let Some(read) = self.joined(a, b, repr)
        {
            read
        } else {
            self.evaluate(inst, repr)
        };
        // Keep newly known words for callers that read them out of a record.
        // An unrolled loop could give one instruction several different values.
        if let Inst::Num(n) = inst
            && repr == Repr::WORD
            && base == 0
            && !self.params.is_empty()
            && f.blocks.len() == 1
            && let Ok(n) = u32::try_from(n)
        {
            self.bounds[self.params.start + v.index()] = sizes::Size::Known(n);
        }
        let known = match inst {
            Inst::Field(base, i) => self.part(base, i, repr),
            Inst::Store(list, at, x, i) | Inst::Replace(list, at, x, i) => {
                self.keeps((list, at, i), x).then_some(x)
            }
            _ => self.known(inst, repr),
        };
        let value = known.unwrap_or_else(|| self.push(inst, repr));
        if let Inst::Record(args) = inst {
            self.records.push((value, args));
        }
        self.names[base + v.index()] = value;
    }

    fn number(&self, v: Val) -> Option<i64> {
        match self.ssa.definition(v)? {
            Inst::Num(n) if n >= 0 && self.ssa.repr[v.index()] != Repr::DOUBLE => Some(n),
            _ => None,
        }
    }

    /// Two numbers. In an unrolled loop they can come from any block before it.
    fn numbers(&self, a: Val, b: Val) -> Option<(i64, i64)> {
        let number = |v: Val| match self.ssa.earlier(v)? {
            Inst::Num(n) if n >= 0 && self.ssa.repr[v.index()] != Repr::DOUBLE => Some(n),
            _ => None,
        };
        if self.unrolling {
            return Some((number(a)?, number(b)?));
        }
        Some((self.number(a)?, self.number(b)?))
    }

    /// A natural still fits in as many bits after conversion to a word.
    fn bits(&self, mut v: Val) -> u32 {
        if let Some(Inst::Binary(Bin::To, x, _)) = self.ssa.definition(v)
            && self.ssa.repr[x.index()] == Repr::NAT
        {
            v = x;
        }
        if v.index() < self.params.len() && self.ssa.repr[v.index()] != Repr::INT {
            64 - self.bounds[self.params.start + v.index()]
                .most()
                .leading_zeros()
        } else {
            64
        }
    }

    fn below(&self, a: Val, b: Val) -> bool {
        let bound = self.bounds[self.params.start + a.index()];
        if let Some(n) = self.number(b) {
            return bound.below(n);
        }
        // Exact literals outside the immediate range start at 2^61.
        self.ssa.repr[b.index()] == Repr::NAT
            && bound.small()
            && matches!(self.ssa.definition(b), Some(Inst::Numeral(..)))
    }

    /// If every call passes the same constructor, a field may be constant
    /// even when the caller needs the record itself.
    fn constant_field(&self, inst: Inst, ty: Repr) -> Option<i64> {
        let (Inst::Field(x, i), Repr::WORD) = (inst, ty) else {
            return None;
        };
        let sizes::Size::Record(start) = self.bounds[self.params.clone()].get(x.index())? else {
            return None;
        };
        let &(field, v) = self.fields.get(wide(*start) + wide(i))?;
        match self.bounds[v.index()] {
            sizes::Size::Known(n) if i == field => Some(i64::from(n)),
            _ => None,
        }
    }

    fn word(&self, v: Val) -> Option<i64> {
        let ty = self.ssa.repr[v.index()];
        match self.ssa.definition(v) {
            Some(Inst::Num(n)) if matches!(ty, Repr::WORD | Repr::NUMERAL) => Some(n),
            Some(Inst::Numeral(first, _)) if ty == Repr::WORD => {
                Some(self.ssa.literals[wide(first)])
            }
            _ => match *self.bounds[self.params.clone()].get(v.index())? {
                sizes::Size::Known(n) if ty == Repr::WORD => Some(i64::from(n)),
                _ => None,
            },
        }
    }

    /// Separate a constant operand of a commutative operation.
    fn parts(&self, a: Val, b: Val) -> Option<(Val, i64)> {
        self.word(b)
            .map(|n| (a, n))
            .or_else(|| self.word(a).map(|n| (b, n)))
    }

    fn fold_word(&self, op: Bin, a: Val, b: Val) -> Option<i64> {
        if op == Bin::Shr && self.number(b).is_some_and(|n| i64::from(self.bits(a)) <= n) {
            return Some(0);
        }
        if op == Bin::To {
            return self.number(a);
        }
        let x = self.word(a)?;
        if op == Bin::Mul && x == 0 {
            return Some(0);
        }
        let y = if matches!(op, Bin::Shr | Bin::Shl) {
            self.number(b)?
        } else {
            self.word(b)?
        };
        Self::wrap(op, x, y)
    }

    fn wrap(op: Bin, x: i64, y: i64) -> Option<i64> {
        Some(match op {
            Bin::Add => x.wrapping_add(y),
            Bin::Sub => x.wrapping_sub(y),
            Bin::Mul => x.wrapping_mul(y),
            Bin::Shl if (0..64).contains(&y) => x << y,
            Bin::Shr if (0..64).contains(&y) => (x.cast_unsigned() >> y).cast_signed(),
            Bin::Xor => x ^ y,
            Bin::And => x & y,
            Bin::Or => x | y,
            _ if x >= 0 && y >= 0 => op.fold(x, y)?,
            _ => return None,
        })
    }

    /// Combine adjacent constants regardless of which side they occur on.
    fn combine(&mut self, op: Bin, a: Val, b: Val) -> Option<Inst> {
        if !matches!(op, Bin::Add | Bin::Mul | Bin::And | Bin::Or | Bin::Xor) {
            return None;
        }
        let (value, outer) = self.parts(a, b)?;
        let Inst::Binary(inner, x, y) = self.ssa.definition(value)? else {
            return None;
        };
        if inner != op || self.ssa.repr[value.index()] != Repr::WORD {
            return None;
        }
        let (x, constant) = self.parts(x, y)?;
        let combined = self.push(Inst::Num(Self::wrap(op, constant, outer)?), Repr::WORD);
        Some(Inst::Binary(op, x, combined))
    }

    /// One read for a number made of adjacent bytes of a list, lowest first. `b` has
    /// the last of them.
    #[cold]
    fn joined(&self, mut a: Val, mut b: Val, ty: Repr) -> Option<Inst> {
        let size: u8 = match ty {
            Repr::WORD => 8,
            Repr::HALF => 4,
            _ => return None,
        };
        let (end, list, top) = self.shifted_byte(b, size - 1)?;
        let (start, offset) = self.offset(top);
        for i in (1..size - 1).rev() {
            let Inst::Binary(Bin::Or, x, y) = self.ssa.earlier(a)? else {
                return None;
            };
            (a, b) = (x, y);
            let (_, from, at) = self.shifted_byte(b, i)?;
            let place = (start, offset - i64::from(size - 1 - i));
            ((from, self.offset(at)) == (list, place)).then_some(())?;
        }
        let (first, from, at) = self.shifted_byte(a, 0)?;
        let place = (start, offset - i64::from(size - 1));
        ((from, self.offset(at)) == (list, place)).then_some(())?;
        // Nothing between the reads can write to the list.
        let pure =
            |c: &(Val, Inst)| matches!(c.1, Inst::Read(..) | Inst::Binary(..) | Inst::Num(_));
        self.ssa.code[first.min(end)..]
            .iter()
            .all(pure)
            .then_some(Inst::Read(list, at, size))
    }

    /// Where the current block reads a byte that becomes byte `i` of a number, and the
    /// list and index that it comes from.
    fn shifted_byte(&self, mut x: Val, i: u8) -> Option<(usize, Val, Val)> {
        if i > 0 {
            let Inst::Binary(Bin::Shl, byte, by) = self.ssa.earlier(x)? else {
                return None;
            };
            (self.number(by)? == i64::from(i) * 8).then_some(())?;
            x = byte;
        }
        if let Some(Inst::Binary(Bin::To, byte, _)) = self.ssa.earlier(x) {
            x = byte;
        }
        let place = self.ssa.code.binary_search_by_key(&x, |c| c.0).ok()?;
        let Inst::Read(list, at, 0) = self.ssa.code[place].1 else {
            return None;
        };
        let ty = self.ssa.repr[list.index()].ty();
        (place >= self.ssa.blocks.last()?.range().start
            && matches!(payload(ty).unwrap_or(ty), BYTES | TEXT))
        .then_some((place, list, at))
    }

    /// An index as a value and a number to add.
    fn offset(&self, at: Val) -> (Option<Val>, i64) {
        match self.ssa.earlier(at) {
            Some(Inst::Num(n)) => (None, n),
            Some(Inst::Binary(Bin::Add, x, n)) if let Some(Inst::Num(n)) = self.ssa.earlier(n) => {
                (Some(x), n)
            }
            _ => (Some(at), 0),
        }
    }

    /// An operation other than a binary one that can give the same for less.
    fn simpler(&mut self, inst: Inst, ty: Repr) -> Option<Inst> {
        match inst {
            Inst::Host(Host::Concat | Host::ConcatPart, args) => self.ssa.rejoin(args),
            Inst::Host(Host::EqualWords | Host::EqualPart, args) => self.equals_literal(args),
            _ => self.constant_field(inst, ty).map(Inst::Num),
        }
    }

    /// An inequality of bits is their xor. Negating an equality needs
    /// just the opposite comparison.
    fn inequality(&self, op: Bin, a: Val, b: Val) -> Option<Inst> {
        if op == Bin::Ne
            && self.ssa.repr[a.index()] == Repr::BOOL
            && self.ssa.repr[b.index()] == Repr::BOOL
        {
            return Some(Inst::Binary(Bin::Xor, a, b));
        }
        if op == Bin::Eq
            && self.number(b) == Some(0)
            && let Some(Inst::Binary(Bin::Eq, left, right)) = self.ssa.definition(a)
        {
            return Some(Inst::Binary(Bin::Ne, left, right));
        }
        None
    }

    /// Words wrap. For the other types fold only when signed and unsigned
    /// arithmetic agree and neither operand nor the result needs truncation.
    fn evaluate(&mut self, inst: Inst, ty: Repr) -> Inst {
        let Inst::Binary(op, a, b) = inst else {
            return self.simpler(inst, ty).unwrap_or(inst);
        };
        if matches!(op, Bin::Ge | Bin::Lt)
            && a.index() < self.params.len()
            && matches!(self.ssa.repr[a.index()], Repr::NAT | Repr::INT | Repr::WORD)
            && self.below(a, b)
        {
            return Inst::Num(i64::from(op == Bin::Lt));
        }
        if ty == Repr::WORD {
            return self
                .fold_word(op, a, b)
                .map_or_else(|| self.combine(op, a, b).unwrap_or(inst), Inst::Num);
        }
        if ty == Repr::DOUBLE {
            return self.double(op, a, b).unwrap_or(inst);
        }
        let Some((a, b)) = self.numbers(a, b) else {
            return self.inequality(op, a, b).unwrap_or(inst);
        };
        let exact = ty.exact() || ty == Repr::NUMERAL;
        let test = match op {
            Bin::Order => return Inst::Num(i64::from(a >= b) + i64::from(a > b)),
            Bin::Eq => a == b,
            Bin::Ne => a != b,
            Bin::Lt => a < b,
            Bin::Ge => a >= b,
            Bin::Gt => a > b,
            Bin::Le => a <= b,
            Bin::To if ty.wraps() => return Inst::Num(a & crate::range::Range::of(ty).max),
            _ if exact || ty.wraps() && matches!(op, Bin::And | Bin::Shr) => {
                return op.fold(a, b).filter(|&n| n >= 0).map_or(inst, Inst::Num);
            }
            _ => return inst,
        };
        Inst::Num(i64::from(test))
    }

    /// Convert a constant to a double, or divide by a power of two by multiplying.
    fn double(&mut self, op: Bin, a: Val, b: Val) -> Option<Inst> {
        const FRACTION: u64 = (1 << 52) - 1;
        match op {
            Bin::To => {
                let n = u32::try_from(self.number(a)?).ok()?;
                Some(Inst::Num(f64::from(n).to_bits().cast_signed()))
            }
            Bin::Div => {
                let Inst::Num(by) = self.ssa.definition(b)? else {
                    return None;
                };
                let inverse = f64::from_bits(by.cast_unsigned()).recip();
                let exact = by.cast_unsigned() & FRACTION == 0 && inverse.is_normal();
                let bits = Inst::Num(exact.then(|| inverse.to_bits().cast_signed())?);
                let inverse = self.push(bits, Repr::DOUBLE);
                Some(Inst::Binary(Bin::Mul, a, inverse))
            }
            _ => None,
        }
    }

    /// The fields of a record made here or received in parts.
    fn made(&self, v: Val) -> Option<Args> {
        let record = self.records.binary_search_by_key(&v, |r| r.0).ok()?;
        Some(self.records[record].1)
    }

    /// A value that already has what an instruction computes.
    fn known(&self, inst: Inst, repr: Repr) -> Option<Val> {
        if repr == Repr::NAT
            && let Inst::Binary(Bin::To, x, _) = inst
            && Some(x) == self.position
        {
            return Some(x);
        }
        if repr == Repr::WORD
            && let Inst::Binary(op, a, b) = inst
            && self.ssa.repr[a.index()] == Repr::WORD
        {
            match (op, self.number(b)) {
                (Bin::And, Some(mask)) if mask.trailing_ones() >= self.bits(a) => return Some(a),
                (Bin::Add | Bin::Sub | Bin::Shl | Bin::Shr | Bin::Or | Bin::Xor, Some(0)) => {
                    return Some(a);
                }
                (Bin::Mul, _)
                    if self.number(a) == Some(1) && self.ssa.repr[b.index()] == Repr::WORD =>
                {
                    return Some(b);
                }
                _ => {}
            }
        }
        if let Inst::Length(v) = inst
            && let Some(Inst::Host(Host::Prefix, args)) = self.ssa.definition(v)
        {
            return Some(self.ssa.args(args)[1]);
        }
        None
    }

    /// The field of a known record.
    fn part(&mut self, base: Val, i: u32, repr: Repr) -> Option<Val> {
        let &x = self.ssa.args(self.made(base)?).get(wide(i))?;
        let value = self.ssa.repr[x.index()];
        // Other constructors have a wider number there.
        if value.exact() && repr.wraps() {
            return Some(self.push(Inst::Binary(Bin::To, x, x), repr));
        }
        let error = value.ty() == FAILED && repr.can_fail() && !repr.number();
        (error || replaces(value, repr)).then_some(x)
    }

    /// Whether the current block read `x` from this word of an item, which still has it.
    fn keeps(&self, (list, index, i): (Val, Val, u8), x: Val) -> bool {
        if !self.ssa.repr[list.index()].packed() {
            return false;
        }
        let first = self.ssa.blocks.last().unwrap().range().start;
        let code = &self.ssa.code[first..];
        let Ok(at) = code.binary_search_by_key(&x, |c| c.0) else {
            return false;
        };
        let writes = |c: &(Val, Inst)| matches!(c.1, Inst::Store(to, _, _, j) | Inst::Replace(to, _, _, j) if (to, j) == (list, i));
        matches!(code[at].1, Inst::Read(from, first, j) if (from, first, j) == (list, index, i))
            && !code[at..].iter().any(writes)
    }

    /// A pure expression already evaluated in the current block.
    fn previous(&self, inst: Inst, ty: Repr) -> Option<Val> {
        let first = self.ssa.blocks.last().unwrap().range().start;
        for &(v, other) in self.ssa.code[first..].iter().rev() {
            let same = match (inst, other) {
                (Inst::Num(a), Inst::Num(b)) => a == b,
                (Inst::Binary(op, a, b), Inst::Binary(other, x, y)) => (op, a, b) == (other, x, y),
                (Inst::Call(i, a), Inst::Call(j, b)) => {
                    i == j && self.ssa.args(a) == self.ssa.args(b)
                }
                _ => false,
            };
            if same && ty == self.ssa.repr[v.index()] {
                return Some(v);
            }
        }
        None
    }
}

/// The functions that the one being written can call.
struct Calls<'a> {
    /// The function being written. `Writer::unpack` changes its own calls.
    id: usize,
    constants: &'a [usize],
    all: &'a Bodies,
    functions: &'a [Function],
    shapes: &'a Shapes,
    /// Whether the function being written can run many times.
    often: bool,
}

impl Body<'_> {
    /// Whether a loop here counts. Keep such loops in their own functions.
    fn counts(self) -> bool {
        self.blocks.iter().enumerate().any(|(i, b)| {
            matches!(b.end, End::Jump(to, _) if to.index() <= i
                && matches!(self.blocks[to.index()].end, End::Branch(..)))
        })
    }

    /// All paths reach a test of a joined value. Copying the arguments
    /// cannot fold away this exit, even if other branches disappear.
    fn lookup(self) -> bool {
        let mut farthest = 0;
        for (i, block) in self.blocks.iter().enumerate() {
            if i != 0
                && i == farthest
                && let Some((Bin::Eq | Bin::Ne, x, _, yes, no)) = block.test(self.code)
                && block.params().any(|p| p == x)
            {
                return [yes, no].into_iter().any(|arm| {
                    arm.index() + 2 < self.blocks.len() &&
                    matches!(self.blocks[arm.index()].end, End::Jump(to, _) if to.index() + 1 == self.blocks.len())
                });
            }
            let mut end = block.end;
            end.each_target(|to| farthest = farthest.max(to.index()));
        }
        false
    }

    /// The tail call repeats a lookup with one changed word.
    fn search(self, id: usize) -> Option<Val> {
        let [_, .., step, exit] = self.blocks else {
            return None;
        };
        let End::Jump(to, out) = step.end else {
            return None;
        };
        let End::Return(ret) = exit.end else {
            return None;
        };
        let &(v, Inst::Call(target, args)) = self.code[step.range()].last()? else {
            return None;
        };
        if !self.lookup()
            || to.index() + 1 != self.blocks.len()
            || !exit.code.is_empty()
            || blocks(self.blocks).any(|(_, looping)| looping)
            || self.args(out) != [v]
            || self.args(ret) != [exit.params().next()?]
            || target.index() != id
            || self.code[..self.code.len() - 1]
                .iter()
                .any(|x| matches!(x.1, Inst::Call(..) | Inst::Host(..)))
        {
            return None;
        }
        let mut varying = self.blocks[0]
            .params()
            .filter(|i| self.args(args)[i.index()] != *i);
        let index = varying.next()?;
        let ty = self.repr[index.index()];
        (varying.next().is_none()
            && ty == Repr::WORD
            && ty == self.repr[self.args(args)[index.index()].index()])
        .then_some(index)
    }
}

impl Writer {
    fn enter(&mut self, f: Body<'_>, base: usize, i: usize, search: Option<(Val, Repr)>) {
        if i != 0 {
            let block = &f.blocks[i];
            let new = self.start(block.params().map(|p| f.repr[p.index()]));
            for (i, p) in block.params().enumerate() {
                self.names[base + p.index()] = new + i;
            }
        } else if let Some((p, ty)) = search {
            return self.search(base + p.index(), ty);
        }
        self.starts.push(self.block());
    }

    /// The header is the entry of the inlined function. Only the
    /// position changes. The other arguments are loop captures.
    fn search(&mut self, slot: usize, ty: Repr) {
        let header = BlockId::new(self.ssa.blocks.len());
        let initial = self.ssa.arguments([self.names[slot]]);
        self.end(End::Jump(header, initial), true);
        self.names[slot] = self.start(std::iter::once(ty));
        if ty == Repr::NUMERAL {
            self.position = Some(self.names[slot]);
        }
        self.starts.push(header);
        self.search_body(header);
    }

    // Only a counted loop can put its test in the header.
    fn search_body(&mut self, header: BlockId) {
        self.end(
            End::Jump(BlockId::new(header.index() + 1), Args::default()),
            false,
        );
        self.start(std::iter::empty());
    }

    /// Copy everything up to the tail call. Jump to the entry with the
    /// next position, leaving the original joins for the other results.
    fn retry(&mut self, f: Body<'_>, base: usize, literals: u32, step: &Block, index: Val) {
        let [code @ .., (_, Inst::Call(_, args))] = &f.code[step.range()] else {
            unreachable!()
        };
        self.code(f, base, literals, code, None);
        let next = f.args(*args)[index.index()];
        let back = self.ssa.arguments([self.names[base + next.index()]]);
        self.end(End::Jump(BlockId::new(0), back), !code.is_empty());
    }
}
