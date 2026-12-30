//! Takes apart records that a function always makes itself. A block or a caller
//! gets their fields in place of a pointer.
//!
//! This makes the record again from its fields wherever it was passed. Mostly
//! nothing reads that one, and then `prune` leaves it out.
use super::{Body, Writer, replaces, results_after};
use crate::check::{BOOL, END_RECORD, INT, RECORD, Ty};
use crate::ssa::{Args, Block, BlockId, End, FunId, Inst, Repr, Val, narrow, wide};

/// The most results a function can have.
const RESULTS: usize = 4;
/// The usual number of parameters in registers.
const PARAMS: usize = 6;

fn record(f: Body<'_>, v: Val) -> bool {
    matches!(f.repr[v.index()].ty(), RECORD..=END_RECORD)
}

/// What to pass for a value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Shape {
    /// No record reaches it yet.
    #[default]
    Open,
    /// The value itself.
    Whole,
    /// Fields of these types, in `Shapes::types`.
    Fields(Args),
}

#[derive(Default)]
pub(super) struct Shapes {
    /// The values of one function, then its results.
    values: Vec<Shape>,
    types: Vec<Repr>,
    /// What passes one value on as another, and where to.
    moves: Vec<(Val, Val)>,
    /// Whether some shape changed since the last look at `moves`.
    changed: bool,
    /// The first block of every loop.
    loops: Vec<usize>,
    /// Whether each value is a parameter of a block, which needs its shape only
    /// if nothing reads the whole value.
    params: Vec<bool>,
    /// The parameters of a function that arrive as `Fields`, and the numbers and
    /// types of the fields that it reads.
    reads: Vec<(Val, u32, Repr)>,
    /// The parameters and results of every function that takes or returns
    /// fields, as `Function` says. Those of a parameter are in `fields`.
    signatures: Vec<Shape>,
    fields: Vec<(u32, Repr)>,
}

impl Shapes {
    /// Leave room for most functions, so that the arrays seldom move.
    pub(super) fn reserve(&mut self) {
        self.values.reserve(256);
        self.params.reserve(256);
        self.types.reserve(256);
        self.moves.reserve(64);
        self.reads.reserve(32);
        self.fields.reserve(64);
        self.signatures.reserve(64);
    }

    /// Find the records to take apart in a function. Return its new signature, which
    /// is empty if it keeps the old one, or nothing if it has no such record.
    /// `open` says whether it can have a new one.
    pub(super) fn find(&mut self, f: Body<'_>, id: usize, open: bool) -> Option<Args> {
        let End::Return(results) = f.blocks.last()?.end else {
            unreachable!("a function returns from its last block")
        };
        let results = f.args(results);
        self.moves(f);
        let returns = open && results.iter().any(|&v| record(f, v));
        let takes = open && f.blocks[0].params().any(|p| record(f, p));
        if self.moves.is_empty() && !returns && !takes {
            return None;
        }
        self.reset(f, results.len());
        let first = Val::new(f.repr.len());
        if returns {
            for (i, &v) in results.iter().enumerate().filter(|r| record(f, *r.1)) {
                self.values[first.index() + i] = Shape::Open;
                self.moves.push((first + i, v));
            }
        }
        if takes {
            self.take(f);
        }
        let types = self.types.len();
        let (made, rebuilt) = self.code(f, id, returns.then_some(first));
        let changed = takes && self.arguments(f, rebuilt);
        if made {
            while self.pass(first, f.arity()) {}
        }
        for shape in self.values.iter_mut().filter(|s| **s == Shape::Open) {
            *shape = Shape::Whole;
        }
        let apart = |v: Val| self.values[v.index()] != Shape::Whole;
        if !changed && !self.moves.iter().any(|m| apart(m.0)) {
            self.types.truncate(types);
            return None;
        }
        if !changed && !(0..results.len()).any(|i| apart(first + i)) {
            return Some(Args::default());
        }
        Some(self.signature(f.arity(), first))
    }

    /// Keep the shapes of the parameters and results.
    fn signature(&mut self, arity: usize, first: Val) -> Args {
        let from = self.signatures.len();
        self.signatures.extend_from_slice(&self.values[..arity]);
        self.signatures
            .extend_from_slice(&self.values[first.index()..]);
        Args::new(from..self.signatures.len())
    }

    /// Find where records become parameters of a block, and the loops.
    fn moves(&mut self, f: Body<'_>) {
        self.moves.clear();
        self.loops.clear();
        for (i, block) in f.blocks.iter().enumerate() {
            if let End::Jump(to, args) = block.end {
                if to.index() <= i {
                    self.loops.push(to.index());
                }
                let params = f.blocks[to.index()].params();
                let passed = params.zip(f.args(args).iter().copied());
                self.moves.extend(passed.filter(|m| record(f, m.0)));
            }
        }
    }

    /// Expect to take apart the parameters in `moves`, and no other value.
    fn reset(&mut self, f: Body<'_>, results: usize) {
        let count = f.repr.len() + results;
        self.values.clear();
        self.values.resize(count, Shape::Whole);
        self.params.clear();
        self.params.resize(count, false);
        for (p, _) in &self.moves {
            self.values[p.index()] = Shape::Open;
            self.params[p.index()] = true;
        }
    }

    /// Expect the same of the function's own parameters.
    fn take(&mut self, f: Body<'_>) {
        self.reads.clear();
        for p in f.blocks[0].params().filter(|&p| record(f, p)) {
            self.values[p.index()] = Shape::Open;
            self.params[p.index()] = true;
        }
    }

    /// Find the records that the instructions make, and the parameters that they
    /// need whole. Return whether they make any and whether a recursive call
    /// passes one of them. `first` is the first result of a function returning records.
    fn code(&mut self, f: Body<'_>, id: usize, first: Option<Val>) -> (bool, bool) {
        let repr = |v: Val| f.repr[v.index()].owned();
        let mut made = false;
        let mut rebuilt = false;
        for (at, &(v, inst)) in f.code.iter().enumerate() {
            match inst {
                Inst::Num(_) => {}
                Inst::Field(p, i) => {
                    if p.index() < f.arity() && self.values[p.index()] != Shape::Whole {
                        self.read(p, i, repr(v), repr(p).ty());
                    }
                }
                Inst::Call(to, args) if to.index() == id => {
                    rebuilt |= self.recursive(f, f.args(args));
                    if let Some(first) = first {
                        let more = results_after(&f.code[at + 1..]);
                        for i in (0..=more).filter(|&i| record(f, v + i)) {
                            self.values[(v + i).index()] = Shape::Open;
                            self.moves.push((v + i, first + i));
                        }
                    }
                }
                _ => {
                    inst.inputs(f.operands, |x| self.need(x));
                    let from = self.types.len();
                    match inst {
                        // Another node usually takes the node of a tree.
                        Inst::Record(args) if f.args(args).iter().all(|&x| repr(x) != repr(v)) => {
                            let types = f.args(args).iter().map(|&x| repr(x));
                            self.types.extend(types);
                        }
                        // A constructor without fields.
                        Inst::Literal(..) if record(f, v) => self.types.push(Repr::NUMERAL),
                        _ => continue,
                    }
                    self.values[v.index()] = Shape::Fields(Args::new(from..self.types.len()));
                    made = true;
                }
            }
        }
        (made, rebuilt)
    }

    /// A recursive step can pass a parameter on unchanged in its own place.
    /// Does it build a new record for any other parameter we could split?
    fn recursive(&mut self, f: Body<'_>, args: &[Val]) -> bool {
        let mut rebuilt = false;
        for (i, &x) in args.iter().enumerate().filter(|(i, x)| x.index() != *i) {
            if self.values[i] == Shape::Open
                && x.index() >= args.len()
                && f.repr[i] == f.repr[x.index()]
                && matches!(self.values[x.index()], Shape::Fields(_))
            {
                self.values[i] = self.values[x.index()];
                rebuilt = true;
            }
            self.need(x);
        }
        rebuilt
    }

    /// Something reads all of `v`.
    fn need(&mut self, v: Val) {
        if self.params[v.index()] {
            self.values[v.index()] = Shape::Whole;
        }
    }

    /// Field `i` of parameter `p` is read.
    fn read(&mut self, p: Val, i: u32, repr: Repr, record: Ty) {
        let known = self.reads.iter().find(|r| (r.0, r.1) == (p, i));
        // Another variant may not have the fields that this reads.
        let tag = i == 0 && repr == Repr::HALF;
        if tag || repr.ty() == record || known.is_some_and(|r| r.2 != repr) {
            self.values[p.index()] = Shape::Whole;
        } else if known.is_none() {
            self.reads.push((p, i, repr));
        }
    }

    /// A branch that returns a parameter needs the whole record there.
    /// A recursive step that builds one gives its width. Require all fields
    /// since we may have read only some of them.
    fn complete(&self, x: Val) -> bool {
        let Shape::Fields(layout) = self.values[x.index()] else {
            return false;
        };
        let mut reads = self.reads.iter().filter(|r| r.0 == x);
        let fields = &self.types[layout.range()];
        reads.clone().count() == fields.len()
            && reads.all(|r| fields.get(wide(r.1)).is_some_and(|&t| replaces(t, r.2)))
    }

    /// Decide which of the parameters to take apart.
    fn arguments(&mut self, f: Body<'_>, rebuilt: bool) -> bool {
        let arity = f.arity();
        for block in f.blocks {
            if let End::Jump(_, args) | End::Return(args) = block.end {
                for &x in f.args(args) {
                    if x.index() < arity && !self.complete(x) {
                        self.values[x.index()] = Shape::Whole;
                    }
                }
            }
        }
        let mut count = arity;
        for (p, shape) in self.values[..arity].iter_mut().enumerate() {
            if *shape != Shape::Whole {
                let from = self.fields.len();
                let reads = self.reads.iter().filter(|r| r.0.index() == p);
                self.fields.extend(reads.map(|r| (r.1, r.2)));
                let fields = Args::new(from..self.fields.len());
                *shape = Shape::Fields(fields);
                count = count + fields.len() - 1;
            }
        }
        let values = &mut self.values[..arity];
        // A recursive step can reuse its caller's argument slots. Passing
        // rebuilt fields there avoids allocating their record on each step.
        if count > PARAMS && !rebuilt {
            values.fill(Shape::Whole);
        }
        values.iter().any(|&shape| shape != Shape::Whole)
    }

    /// Give every value the shape of those passed to it. Return whether some
    /// shape changed.
    fn pass(&mut self, first: Val, arity: usize) -> bool {
        self.changed = false;
        for i in 0..self.moves.len() {
            let (to, from) = self.moves[i];
            let (old, new) = (self.values[to.index()], self.values[from.index()]);
            if from.index() < arity {
                // A jump or return passes a function parameter whole.
                self.changed |= old != Shape::Whole;
                self.values[to.index()] = Shape::Whole;
            } else if old == Shape::Whole {
                self.need(from);
                self.changed |= self.values[from.index()] != new;
            } else {
                let joined = self.join(old, new);
                self.changed |= joined != old;
                self.values[to.index()] = joined;
            }
        }
        let count = |s: &Shape| match s {
            Shape::Fields(args) => args.len(),
            _ => 1,
        };
        let results = &mut self.values[first.index()..];
        if results.iter().map(count).sum::<usize>() > RESULTS {
            self.changed |= results.iter().any(|s| *s != Shape::Whole);
            results.fill(Shape::Whole);
        }
        self.changed
    }

    /// The shape of a value that is either of two others. The result has a run of
    /// types of its own.
    fn join(&mut self, old: Shape, new: Shape) -> Shape {
        let (mut a, b) = match (old, new) {
            (_, Shape::Open) => return old,
            (_, Shape::Whole) | (Shape::Whole, _) => return Shape::Whole,
            (Shape::Open, Shape::Fields(b)) => (Args::default(), b),
            (Shape::Fields(a), Shape::Fields(b)) => (a, b),
        };
        if a.len() < b.len() {
            let start = self.types.len();
            self.types.extend_from_within(a.range());
            self.types
                .extend_from_within(b.range().start + a.len()..b.range().end);
            a = Args::new(start..self.types.len());
        }
        for (a, b) in a.range().zip(b.range()) {
            let (x, y) = (self.types[a], self.types[b]);
            if !replaces(y, x) {
                if !replaces(x, y) {
                    return Shape::Whole;
                }
                self.types[a] = y;
                self.changed = true;
            }
        }
        Shape::Fields(a)
    }
}

/// A function to write again, with records taken apart as `find` said.
#[derive(Clone, Copy)]
pub(super) struct Source<'a> {
    pub f: Body<'a>,
    pub id: usize,
    pub signature: Args,
    pub shapes: &'a Shapes,
}

impl<'a> Source<'a> {
    /// The types of what arrives for a parameter of a block, and whether these are
    /// the fields of a record.
    fn param(self, p: Val) -> (&'a [Repr], bool) {
        match self.shapes.values[p.index()] {
            Shape::Fields(args) => (&self.shapes.types[args.range()], true),
            _ => (std::slice::from_ref(&self.f.repr[p.index()]), false),
        }
    }

    /// The fields that the function reads of a parameter that is taken apart.
    fn fields(self, p: Val) -> Option<&'a [(u32, Repr)]> {
        match self.shapes.values[p.index()] {
            Shape::Fields(args) => Some(&self.shapes.fields[args.range()]),
            _ => None,
        }
    }
}

impl Writer {
    pub(super) fn unpack(&mut self, from: Source<'_>) {
        let (f, shapes) = (from.f, from.shapes);
        self.clear();
        self.names.clear();
        self.names.resize(f.repr.len(), Val::NONE);
        self.ssa.literals.extend_from_slice(f.literals);
        self.take(from);
        // Each loop's parameters, and the two blocks that can follow its test.
        let mut loops: Vec<(Val, usize, [BlockId; 2])> = vec![];
        for (i, block) in f.blocks.iter().enumerate() {
            if i != 0 {
                let types = block.params().flat_map(|p| from.param(p).0);
                let new = self.start(types.copied());
                // The first block of a loop has no room for a record. It only
                // tests a number.
                match block.end {
                    End::Branch(_, yes, no) if shapes.loops.contains(&i) => {
                        self.enter(from, i, new, false);
                        loops.push((new, i, [yes, no]));
                    }
                    _ => self.enter(from, i, new, true),
                }
                for &(new, header, next) in &loops {
                    if next.iter().any(|to| to.index() == i) {
                        self.enter(from, header, new, true);
                    }
                }
            }
            self.rewrite(from, &f.code[block.range()]);
            self.leave(from, block);
        }
    }

    /// End a block as it did before.
    fn leave(&mut self, from: Source<'_>, block: &Block) {
        let (f, shapes) = (from.f, from.shapes);
        let end = match block.end {
            End::Return(args) => {
                let results = &shapes.values[f.repr.len()..];
                let args = self.apart(from, args, results.iter().copied());
                return self.finish(args);
            }
            End::Jump(to, args) => {
                let params = f.blocks[to.index()].params();
                let params = params.map(|p| shapes.values[p.index()]);
                End::Jump(to, self.apart(from, args, params))
            }
            End::Branch(test, yes, no) => End::Branch(self.names[test.index()], yes, no),
        };
        self.end(end, !block.code.is_empty());
    }

    /// Name the parameters of a block, which are called `new` and what follows it.
    /// If `make` is set, make records of the fields.
    fn enter(&mut self, from: Source<'_>, block: usize, mut new: Val, make: bool) {
        for p in from.f.blocks[block].params() {
            let (types, apart) = from.param(p);
            self.names[p.index()] = if apart && make {
                self.record(new, types.len(), from.f.repr[p.index()])
            } else {
                new
            };
            new = new + types.len();
        }
    }

    /// Copy the instructions of a block.
    fn rewrite(&mut self, from: Source<'_>, code: &[(Val, Inst)]) {
        let body = from.f;
        let mut code = code.iter();
        while let Some(&(v, inst)) = code.next() {
            match inst {
                Inst::Call(to, args) if !from.signature.is_empty() && to.index() == from.id => {
                    let more = self.call(body, 0, (v, to, args), from.signature, from.shapes);
                    code = code.as_slice()[more..].iter();
                }
                Inst::Literal(tag, _) if from.param(v).1 => {
                    self.instruction(body, 0, 0, (v, inst));
                    let tag = self.push(Inst::Num(from.f.literals[wide(tag)]), Repr::NUMERAL);
                    let args = self.ssa.arguments([tag]);
                    self.records.push((self.names[v.index()], args));
                }
                _ => self.instruction(body, 0, 0, (v, inst)),
            }
        }
    }

    /// The values to pass for others. A variant with fewer fields than another has
    /// something harmless in place of the rest.
    fn apart(&mut self, from: Source<'_>, args: Args, to: impl Iterator<Item = Shape>) -> Args {
        self.passed.clear();
        for (&x, shape) in from.f.args(args).iter().zip(to) {
            let v = self.names[x.index()];
            if shape == Shape::Whole && (x.index() >= from.f.arity() || from.fields(x).is_none()) {
                self.passed.push(v);
                continue;
            }
            let at = self.records.binary_search_by_key(&v, |r| r.0).unwrap();
            let made = self.records[at].1;
            let Shape::Fields(fields) = shape else {
                let record = self.push(Inst::Record(made), from.f.repr[x.index()]);
                self.passed.push(record);
                continue;
            };
            self.passed.extend_from_slice(self.ssa.args(made));
            for &repr in &from.shapes.types[fields.range()][made.len()..] {
                let v = self.harmless(repr);
                self.passed.push(v);
            }
        }
        self.ssa.arguments(self.passed.iter().copied())
    }

    /// A value of any type that needs no release.
    fn harmless(&mut self, repr: Repr) -> Val {
        let word = narrow(self.ssa.literals.len());
        let inst = match repr.ty() {
            RECORD..=END_RECORD => {
                self.ssa.literals.push(0);
                Inst::Literal(word, word + 1)
            }
            INT..=BOOL => Inst::Num(0),
            _ => Inst::Literal(word, word),
        };
        self.push(inst, repr)
    }

    /// Make a record of the `n` values from `first`.
    fn record(&mut self, first: Val, n: usize, repr: Repr) -> Val {
        let args = self.ssa.arguments((0..n).map(|i| first + i));
        let record = self.push(Inst::Record(args), repr);
        self.records.push((record, args));
        record
    }

    /// Start with the function's parameters. A record that is taken apart only has
    /// the fields that the function reads.
    fn take(&mut self, from: Source<'_>) {
        let entry = &from.f.blocks[0];
        let mut new = self.start(entry.params().flat_map(|p| {
            let fields = from.fields(p);
            let whole = fields.is_none().then(|| from.f.repr[p.index()]);
            let fields = fields.unwrap_or_default().iter().map(|r| r.1);
            whole.into_iter().chain(fields)
        }));
        for p in entry.params() {
            let Some(fields) = from.fields(p) else {
                self.names[p.index()] = new;
                new = new + 1;
                continue;
            };
            let count = fields.iter().map(|r| r.0 + 1).max().unwrap_or(0);
            let place = |i| fields.iter().position(|r| r.0 == i);
            let args = (0..count).map(|i| place(i).map_or(Val::NONE, |k| new + k));
            let args = self.ssa.arguments(args);
            let record = self.push(Inst::Num(0), Repr::NUMERAL);
            self.records.push((record, args));
            self.names[p.index()] = record;
            new = new + fields.len();
        }
    }

    /// Pass a function what it reads of these arguments.
    fn pass(&mut self, args: &[Val], base: usize, params: &[Shape], shapes: &Shapes) {
        self.passed.clear();
        for (x, &shape) in args.iter().zip(params) {
            let x = self.names[base + x.index()];
            let Shape::Fields(fields) = shape else {
                self.passed.push(x);
                continue;
            };
            for &(i, repr) in &shapes.fields[fields.range()] {
                let inst = Inst::Field(x, i);
                let known = self.known(inst, repr);
                let value = known.unwrap_or_else(|| self.push(inst, repr));
                self.passed.push(value);
            }
        }
    }

    /// Call a function with a new signature. Return how many other results it had.
    pub(super) fn call(
        &mut self,
        f: Body<'_>,
        base: usize,
        (v, to, args): (Val, FunId, Args),
        signature: Args,
        shapes: &Shapes,
    ) -> usize {
        let (params, results) = shapes.signatures[signature.range()].split_at(args.len());
        self.pass(f.args(args), base, params, shapes);
        let args = self.ssa.arguments(self.passed.iter().copied());
        let mut new = Val::new(self.ssa.repr.len());
        let mut next = Some(Inst::Call(to, args));
        for (i, &shape) in results.iter().enumerate() {
            let whole = [f.repr[(v + i).index()]];
            let types = match shape {
                Shape::Fields(args) => &shapes.types[args.range()],
                _ => &whole,
            };
            for &repr in types {
                let k = self.ssa.repr.len() - new.index();
                let inst = next.take().unwrap_or_else(|| Inst::Result(narrow(k)));
                self.push(inst, repr);
            }
        }
        for (i, &shape) in results.iter().enumerate() {
            let v = v + i;
            let mut n = 1;
            self.names[base + v.index()] = new;
            if let Shape::Fields(args) = shape {
                n = args.len();
                self.names[base + v.index()] = self.record(new, n, f.repr[v.index()]);
            }
            new = new + n;
        }
        results.len() - 1
    }
}
