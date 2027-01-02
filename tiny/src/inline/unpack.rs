//! Takes apart records that a function makes itself, on every path or on some. A
//! block or a caller gets their fields in place of a pointer.
//!
//! A parameter stays in parts until a use needs the whole record. A caller
//! gets a record after the call, which `prune` leaves out if nothing reads it.
//!
//! A result that holds a record comes apart the same way. The status in front of
//! the fields is the error, or zero.
use super::{Body, Writer, replaces, results_after};
use crate::check::{BOOL, END_RECORD, FAILED, INT, NOTHING, PAIR, RECORD, TUPLES, Ty, payload};
use crate::range::Range;
use crate::ssa::{
    Args, Bin, Block, BlockId, End, FunId, Inst, REGISTER_ARGUMENTS, REGISTER_RESULTS, RESULTS,
    Repr, Ssa, Val, narrow, wide,
};

/// The number of the status among the fields of a result.
const STATUS: u32 = u32::MAX;
const ERROR: Repr = Repr::of(FAILED);
/// What `Shapes::uses` can say besides the numbers of fields: something needs the
/// whole record, the function returns it, or a jump reads its fields.
const ALL: u64 = 1 << 63;
const RETURNED: u64 = 1 << 62;
const SELECTED: u64 = 1 << 61;

fn record(repr: Repr) -> bool {
    matches!(repr.ty(), RECORD..=END_RECORD)
}

/// Whether a value is a record, or a result that holds one.
fn parts(f: Body<'_>, v: Val) -> bool {
    f.repr[v.index()].is_record()
}

/// A function can reuse a whole argument for a result of the same type.
/// If it takes the fields separately there is no such storage to reuse.
fn limit(f: Body<'_>, results: &[Val], params: &[Shape]) -> usize {
    let ty = |v: Val| payload(f.repr[v.index()].ty()).unwrap_or_else(|| f.repr[v.index()].ty());
    let takes = |v: Val| {
        parts(f, v)
            && f.blocks[0]
                .params()
                .any(|p| params[p.index()] == Shape::Whole && ty(p) == ty(v))
    };
    if results.iter().any(|&v| takes(v)) {
        REGISTER_RESULTS
    } else {
        RESULTS
    }
}

/// How a value becomes another one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Pass {
    Same,
    /// A record becomes a result.
    Ok,
    Error,
    /// Only the whole value will do.
    Whole,
}

impl Pass {
    fn of(from: Repr, to: Repr) -> Self {
        match (record(from), record(to)) {
            (true, false) => Self::Ok,
            (a, b) if a == b && from.is_record() => Self::Same,
            (false, false) if from == ERROR => Self::Error,
            _ => Self::Whole,
        }
    }
}

/// What to pass for a value.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) enum Shape {
    /// No record reaches it yet.
    #[default]
    Open,
    /// The value itself.
    Whole,
    /// Field numbers and types in passing order, in `Shapes::fields`.
    Fields(Args),
}

#[derive(Clone, Copy)]
struct Edge {
    last: usize,
    previous: usize,
    /// First move on this jump.
    start: usize,
    /// Earlier field reads to pass on this jump if its target splits.
    reads: Args,
}

#[derive(Default)]
pub(super) struct Shapes {
    /// The values of one function, then its results.
    values: Vec<Shape>,
    /// A function parameter can skip fields or take them out of order.
    /// All other records pass every field in order. The status of a result
    /// comes first, and an entry for it precedes the fields of any record.
    fields: Vec<(u32, Repr)>,
    /// What passes one value on as another, and where to.
    moves: Vec<(Val, Val, Pass)>,
    /// For each block, its last predecessor and the one before it at its target.
    incoming: Vec<Edge>,
    /// A fresh record passed to a recursive call, and the parameter taking it.
    rebuilt: Vec<(Val, usize)>,
    looping: bool,
    /// How many values the function can return.
    limit: usize,
    /// Whether some shape changed since the last look at `moves`.
    changed: bool,
    /// Whether each value is a parameter of a block, which needs its shape only
    /// if nothing reads the whole value.
    params: Vec<bool>,
    /// The fields that later code reads of each parameter of a block.
    uses: Vec<u64>,
    /// The types of the fields that the function reads of each type of record.
    types: Vec<(Ty, u32, Repr)>,
    /// The parameters of blocks that a recursive call takes, and which parameters
    /// of the function they become.
    passed: Vec<(Val, usize)>,
    /// The parameters of a function that arrive as `Fields`, and the numbers and
    /// types of the fields that it reads.
    reads: Vec<(Val, u32, Repr)>,
    /// The parameters and results of every function that takes or returns
    /// fields, as `Function` says.
    signatures: Vec<Shape>,
    pub(super) tagged: crate::ssa::Tagged,
}

impl Shapes {
    pub(super) fn whole_result(&self, signature: Args) -> bool {
        !matches!(
            self.signatures[signature.range()].last(),
            Some(Shape::Fields(_))
        )
    }

    /// Split parameters arrive without a record.
    fn split(&self, v: Val) -> bool {
        self.params[v.index()] && matches!(self.values[v.index()], Shape::Fields(_))
    }

    /// Leave room for most functions, so that the arrays seldom move.
    pub(super) fn reserve(&mut self) {
        self.values.reserve(256);
        self.params.reserve(256);
        self.fields.reserve(256);
        self.fields.push((STATUS, ERROR));
        self.moves.reserve(64);
        self.reads.reserve(32);
        self.signatures.reserve(64);
    }

    /// Find the records to take apart in a function. Return its new signature, which
    /// is empty if it keeps the old one, or nothing if it has no such record.
    /// `open` says whether it can have a new one. It has to return the fields in
    /// `fixed`, if any.
    pub(super) fn find(
        &mut self,
        f: Body<'_>,
        id: usize,
        open: bool,
        fixed: Option<Args>,
    ) -> Option<Args> {
        let End::Return(results) = f.blocks.last()?.end else {
            unreachable!("a function returns from its last block")
        };
        let results = f.args(results);
        self.moves(f);
        let returns = fixed.is_some() || open && results.iter().any(|&v| parts(f, v));
        let takes = open && f.blocks[0].params().any(|p| record(f.repr[p.index()]));
        if self.moves.is_empty() && !returns && !takes {
            return None;
        }
        self.reset(f, results.len());
        self.limit = RESULTS;
        let first = Val::new(f.repr.len());
        if returns {
            self.give(f, results, fixed);
        } else {
            for &v in results.iter().filter(|v| !record(f.repr[v.index()])) {
                self.need(v);
            }
        }
        if takes {
            self.take(f);
        }
        let start = self.fields.len();
        let changed = self.solve(f, id, returns.then_some((first, results)), takes, &[]);
        if let Some(fields) = fixed {
            let found = std::mem::replace(&mut self.values[first.index()], Shape::Fields(fields));
            assert!(matches!(found, Shape::Fields(a) if a.len() == fields.len()));
        }
        let apart = |v: Val| self.values[v.index()] != Shape::Whole;
        if !changed && !self.moves.iter().any(|m| apart(m.0)) {
            self.fields.truncate(start);
            return None;
        }
        if !changed && !(0..results.len()).any(|i| apart(first + i)) {
            return Some(Args::default());
        }
        Some(self.signature(f.arity(), first))
    }

    /// Expect to return the results in parts, or as the fields in `fixed`.
    fn give(&mut self, f: Body<'_>, results: &[Val], fixed: Option<Args>) {
        let first = Val::new(f.repr.len());
        for (i, &v) in results.iter().enumerate().filter(|r| parts(f, *r.1)) {
            self.values[first.index() + i] = Shape::Open;
            self.moves.push((first + i, v, Pass::Same));
        }
        if let Some(fields) = fixed {
            self.values[first.index()] = Shape::Fields(fields);
            self.limit = usize::MAX;
        }
    }

    /// The shape of the only result of a function with this signature.
    pub(super) fn result(&self, signature: Args) -> Shape {
        let shape = self.signatures[signature.range()].last();
        shape.copied().unwrap_or(Shape::Whole)
    }

    /// The signature of a function that only returns fields.
    pub(super) fn fixed(&mut self, arity: usize, result: Args) -> Args {
        let from = self.signatures.len();
        self.signatures.resize(from + arity, Shape::Whole);
        self.signatures.push(Shape::Fields(result));
        Args::new(from..self.signatures.len())
    }

    /// A call in a parser can fail locally. Only a result passed on to
    /// the return needs to agree on the fields that accompany success.
    fn callees(
        &mut self,
        body: Body<'_>,
        result: Val,
        repr: Repr,
        table: &[super::Function],
        known: &mut Vec<(usize, Shape)>,
    ) {
        if repr.can_fail() {
            self.uses.clear();
            self.uses.resize(body.repr.len(), 0);
            self.uses[result.index()] = RETURNED;
            self.passed.clear();
            self.propagate();
        }
        for (v, inst) in body.code {
            if let Inst::Call(to, _) = *inst
                && body.repr[v.index()] == repr
                && (!repr.can_fail() || self.uses[v.index()] != 0)
                && known.iter().all(|k| k.0 != to.index())
            {
                let f = table[to.index()];
                let shape = match f.state {
                    super::State::Done => self.result(f.signature),
                    _ => Shape::Open,
                };
                known.push((to.index(), shape));
            }
        }
    }

    /// Add what one function returns to a layout. `known` has the shapes of what
    /// its callees return, which is `Open` for those that will have this layout.
    pub(super) fn agree(
        &mut self,
        f: Body<'_>,
        id: usize,
        layout: Shape,
        repr: Repr,
        table: &[super::Function],
        known: &mut Vec<(usize, Shape)>,
    ) -> Shape {
        let End::Return(results) = f.blocks[f.blocks.len() - 1].end else {
            unreachable!("a function returns from its last block")
        };
        let results = f.args(results);
        let first = Val::new(f.repr.len());
        self.moves(f);
        self.callees(f, results[0], repr, table, known);
        self.reset(f, results.len());
        self.limit = REGISTER_RESULTS;
        self.values[first.index()] = layout;
        self.moves.push((first, results[0], Pass::Same));
        self.solve(f, id, Some((first, results)), false, known);
        self.values[first.index()]
    }

    /// A conditional update can supply a parameter's shape before we
    /// choose how to pass the arguments.
    fn solve(
        &mut self,
        f: Body<'_>,
        id: usize,
        results: Option<(Val, &[Val])>,
        takes: bool,
        known: &[(usize, Shape)],
    ) -> bool {
        let fixed = results.is_some_and(|r| self.values[r.0.index()] != Shape::Open);
        let made = self.code(f, id, results, known) || fixed;
        let passing = made && !self.moves.is_empty();
        if passing {
            self.forward(f);
        }
        let changed = takes && self.arguments(f);
        if self.limit == RESULTS
            && let Some((_, results)) = results
        {
            self.limit = limit(f, results, &self.values);
        }
        for k in 0..self.passed.len() {
            let (x, i) = self.passed[k];
            if self.values[i] == Shape::Whole {
                self.need(x);
            }
        }
        if passing {
            self.uses(f, results);
            loop {
                while self.pass(Val::new(f.repr.len()), f.arity()) {}
                if !self.select(f) {
                    break;
                }
            }
        }
        for shape in self.values.iter_mut().filter(|s| **s == Shape::Open) {
            *shape = Shape::Whole;
        }
        changed
    }

    /// Keep the shapes of the parameters and results.
    fn signature(&mut self, arity: usize, first: Val) -> Args {
        let from = self.signatures.len();
        self.signatures.extend_from_slice(&self.values[..arity]);
        self.signatures
            .extend_from_slice(&self.values[first.index()..]);
        Args::new(from..self.signatures.len())
    }

    /// Find where records become parameters of a block.
    fn moves(&mut self, f: Body<'_>) {
        self.moves.clear();
        self.incoming.clear();
        self.rebuilt.clear();
        self.looping = false;
        if f.blocks.len() == 1 {
            return;
        }
        self.incoming.resize(
            f.blocks.len(),
            Edge {
                last: usize::MAX,
                previous: usize::MAX,
                start: 0,
                reads: Args::default(),
            },
        );
        for (i, block) in f.blocks.iter().enumerate() {
            if let End::Branch(_, yes, no) = block.end {
                // Each arm has just this predecessor.
                self.incoming[yes.index()].last = i;
                self.incoming[no.index()].last = i;
            }
            if let End::Jump(to, args) = block.end {
                self.looping |= to.index() <= i;
                self.incoming[i].previous =
                    std::mem::replace(&mut self.incoming[to.index()].last, i);
                self.incoming[i].start = self.moves.len();
                let params = f.blocks[to.index()].params();
                let passed = params.zip(f.args(args).iter().copied());
                self.moves
                    .extend(passed.filter(|m| parts(f, m.0)).map(|(to, from)| {
                        let pass = Pass::of(f.repr[from.index()], f.repr[to.index()]);
                        (to, from, pass)
                    }));
            }
        }
    }

    /// Predecessors of a block, from the last one back to the first.
    fn jumps(&self, i: usize) -> impl Iterator<Item = usize> + Clone {
        std::iter::successors(Some(self.incoming[i].last), |&j| {
            let prev = self.incoming[j].previous;
            (prev != usize::MAX).then_some(prev)
        })
    }

    /// Expect to take apart the parameters in `moves`, and no other value.
    fn reset(&mut self, f: Body<'_>, results: usize) {
        let count = f.repr.len() + results;
        self.values.clear();
        self.values.resize(count, Shape::Whole);
        self.params.clear();
        self.params.resize(count, false);
        for (p, ..) in &self.moves {
            self.values[p.index()] = Shape::Open;
            self.params[p.index()] = true;
        }
    }

    /// Expect the same of the function's own parameters.
    fn take(&mut self, f: Body<'_>) {
        self.reads.clear();
        let params = f.blocks[0].params();
        for p in params.filter(|p| record(f.repr[p.index()])) {
            self.values[p.index()] = Shape::Open;
            self.params[p.index()] = true;
        }
    }

    /// Find the records that the instructions make, and the parameters that they
    /// need whole. Return whether they make any. `results` has what a function
    /// that returns records returns, after the shape of the first result.
    fn code(
        &mut self,
        f: Body<'_>,
        id: usize,
        results: Option<(Val, &[Val])>,
        known: &[(usize, Shape)],
    ) -> bool {
        let repr = |v: Val| f.repr[v.index()].owned();
        let mut made = false;
        self.passed.clear();
        for (at, &(v, inst)) in f.code.iter().enumerate() {
            match inst {
                Inst::Num(_) => {}
                Inst::Field(p, i) => {
                    if p.index() < f.arity() && self.values[p.index()] != Shape::Whole {
                        self.read(p, i, repr(v), repr(p).ty());
                    }
                }
                Inst::Call(to, args) if to.index() == id && !f.split(&f.code[at + 1..]) => {
                    self.recursive(f, f.args(args));
                    if let Some(results) = results {
                        self.returned(f, at, results);
                    }
                }
                Inst::Call(to, args)
                    if let Some((_, shape)) = known.iter().find(|k| k.0 == to.index())
                        && !f.split(&f.code[at + 1..]) =>
                {
                    f.args(args).iter().for_each(|&x| self.need(x));
                    self.values[v.index()] = *shape;
                    if *shape == Shape::Open {
                        let first = Val::new(f.repr.len());
                        self.moves.push((v, first, Pass::Same));
                    }
                }
                // The status answers these.
                Inst::Binary(op, x, _)
                    if (op.compares() || op == Bin::To && repr(v) == ERROR) && !record(repr(x)) => {
                }
                _ => {
                    inst.inputs(f.operands, |x| self.need(x));
                    made |= self.record(f, v, inst);
                }
            }
        }
        made
    }

    /// The results of a recursive call are like those of the function.
    fn returned(&mut self, f: Body<'_>, at: usize, (first, results): (Val, &[Val])) {
        let v = f.code[at].0;
        let more = results_after(&f.code[at + 1..]);
        for i in (0..=more).filter(|&i| parts(f, v + i)) {
            self.values[(v + i).index()] = Shape::Open;
            let repr = f.repr[(v + i).index()].owned();
            let pass = Pass::of(f.repr[results[i].index()], repr);
            self.moves.push((v + i, first + i, pass));
        }
    }

    /// Keep the shape of a record that this instruction makes.
    fn record(&mut self, f: Body<'_>, v: Val, inst: Inst) -> bool {
        let repr = |v: Val| f.repr[v.index()].owned();
        let status = usize::from(!record(repr(v)));
        let from = self.fields.len();
        match inst {
            // A node often goes into another node of its tree. Two tuples
            // can share a layout just because they have the same arity.
            Inst::Record(args)
                if (TUPLES..PAIR).contains(&repr(v).ty())
                    || f.args(args).iter().all(|&x| repr(x) != repr(v)) =>
            {
                self.fields.push((STATUS, ERROR));
                let fields = f.args(args)[status..].iter().enumerate();
                self.fields
                    .extend(fields.map(|(i, &x)| (narrow(i), repr(x))));
            }
            // A constructor without fields, and the zeros in place of them.
            Inst::Literal(start, end) if status == 0 => {
                self.fields.extend([(STATUS, ERROR), (0, Repr::NUMERAL)]);
                let zeros = (1..end - start).map(|i| (i, Repr::MISSING));
                self.fields.extend(zeros);
            }
            _ => return false,
        }
        let fields = Args::new(from + 1 - status..self.fields.len());
        self.values[v.index()] = Shape::Fields(fields);
        true
    }

    /// A recursive step can pass a parameter on unchanged in its own place.
    /// Remember any new record that it builds for a parameter we can split.
    fn recursive(&mut self, f: Body<'_>, args: &[Val]) {
        for (i, &x) in args.iter().enumerate().filter(|(i, x)| x.index() != *i) {
            if self.values[i] == Shape::Open
                && x.index() >= args.len()
                && f.repr[i] == f.repr[x.index()]
                && matches!(self.values[x.index()], Shape::Fields(_))
            {
                self.values[i] = self.values[x.index()];
                self.rebuilt.push((x, i));
            }
            if x.index() >= args.len()
                && self.values[x.index()] == Shape::Open
                && self.values[i] != Shape::Whole
                && f.repr[i] == f.repr[x.index()]
            {
                self.passed.push((x, i));
            } else {
                self.need(x);
            }
        }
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
        let tag = i == 0 && repr == Repr::HALF && self.tagged.may_have(Repr::of(record));
        if tag || repr.ty() == record || known.is_some_and(|r| r.2 != repr) {
            self.values[p.index()] = Shape::Whole;
        } else if known.is_none() {
            self.reads.push((p, i, repr));
        }
    }

    /// A parameter passed to a join or return needs every field, in order.
    /// A recursive step that builds a record gives its full layout.
    fn complete(&self, x: Val) -> bool {
        let Shape::Fields(layout) = self.values[x.index()] else {
            return false;
        };
        let mut reads = self.reads.iter().filter(|r| r.0 == x);
        let fields = &self.fields[layout.range()];
        reads.clone().count() == fields.len()
            && reads.all(|r| fields.get(wide(r.1)).is_some_and(|t| replaces(t.1, r.2)))
    }

    /// Take the types of the fields that nothing reads of a parameter from a record
    /// that the function makes.
    fn fill(&mut self, f: Body<'_>, x: Val) {
        let ty = f.repr[x.index()].ty();
        if self.values[x.index()] == Shape::Whole {
            return;
        }
        let made = f.code.iter().find_map(|&(v, inst)| match inst {
            Inst::Record(args) if f.repr[v.index()].ty() == ty => Some((v, args)),
            _ => None,
        });
        if let Some((v, args)) = made
            && let shape @ Shape::Fields(fields) = self.values[v.index()]
            // A tag can select a different layout.
            && !matches!(self.fields[fields.range()], [(_, Repr::NUMERAL | Repr::HALF), ..] | [])
        {
            self.values[x.index()] = shape;
            for (i, &y) in f.args(args).iter().enumerate() {
                let i = narrow(i);
                if !self.reads.iter().any(|r| (r.0, r.1) == (x, i)) {
                    self.reads.push((x, i, f.repr[y.index()].owned()));
                }
            }
        }
    }

    /// Decide which of the parameters to take apart.
    fn arguments(&mut self, f: Body<'_>) -> bool {
        let arity = f.arity();
        for block in f.blocks {
            if let End::Jump(_, args) | End::Return(args) = block.end {
                for &x in f.args(args) {
                    if x.index() < arity {
                        self.fill(f, x);
                    }
                    if x.index() < arity && !self.complete(x) {
                        self.values[x.index()] = Shape::Whole;
                    }
                }
            }
        }
        let mut count = arity;
        for (p, shape) in self.values[..arity].iter_mut().enumerate() {
            if *shape != Shape::Whole {
                self.fields.push((STATUS, ERROR));
                let from = self.fields.len();
                let reads = self.reads.iter().filter(|r| r.0.index() == p);
                self.fields.extend(reads.map(|r| (r.1, r.2)));
                // A rebuilt parameter can reach a join. Match the field order
                // of a record made in another branch.
                if matches!(shape, Shape::Fields(_)) {
                    self.fields[from..].sort_unstable_by_key(|r| r.0);
                }
                let fields = Args::new(from..self.fields.len());
                *shape = Shape::Fields(fields);
                count = count + fields.len() - 1;
            }
        }
        // A recursive step can reuse its caller's argument slots. Passing
        // rebuilt fields there avoids allocating their record on each step.
        if self.rebuilt.is_empty() {
            self.fit(arity, count);
        }
        let values = &self.values[..arity];
        // Only sink an allocation if the recursive call takes fields.
        // A jump into a loop could repeat the allocation.
        self.rebuilt
            .retain(|&(_, i)| !self.looping && matches!(values[i], Shape::Fields(_)));
        values.iter().any(|&shape| shape != Shape::Whole)
    }

    /// Keep the largest parameters whole until the others fit in registers.
    fn fit(&mut self, arity: usize, mut count: usize) {
        let words = |s: &Shape| match s {
            Shape::Fields(args) => args.len(),
            _ => 0,
        };
        while count > REGISTER_ARGUMENTS
            && let Some(most) = self.values[..arity].iter_mut().max_by_key(|s| words(s))
            && words(most) > 1
        {
            count = count + 1 - words(most);
            *most = Shape::Whole;
        }
    }

    /// The only other value passed to a join, if it has the same layout.
    fn alternative(&self, f: Body<'_>, x: Val, to: usize, arm: usize) -> Option<Val> {
        let p = Val::new(wide(f.blocks[to].params.start));
        if self.values[p.index()] != Shape::Open || !record(f.repr[p.index()]) {
            return None;
        }
        let mut jumps = self.jumps(to).filter(|&j| j != arm);
        let y = self.moves[self.incoming[jumps.next()?].start].1;
        (jumps.next().is_none()
            && f.repr[x.index()] == f.repr[y.index()]
            && !self.params[y.index()])
        .then_some(y)
    }

    /// One arm updates a record and the other passes it on. The test
    /// dominates both arms, so each can pass the fields it read.
    fn forward(&mut self, f: Body<'_>) {
        for (i, block) in f.blocks.iter().enumerate() {
            let End::Branch(_, yes, no) = block.end else {
                continue;
            };
            for arm in [yes.index(), no.index()] {
                let End::Jump(to, args) = f.blocks[arm].end else {
                    continue;
                };
                let &[x] = f.args(args) else { continue };
                let Some(y) = self.alternative(f, x, to.index(), arm) else {
                    continue;
                };
                let Some(fields) = self.values[y.index()].fields(self) else {
                    continue;
                };
                // A tag can select a different layout.
                if fields.len() < 2 || matches!(fields[0].1, Repr::NUMERAL | Repr::HALF) {
                    continue;
                }
                if self.values[x.index()] != Shape::Whole {
                    // A fresh record in the other arm gives a parameter's
                    // layout. Arguments will check that every field was read.
                    if x.index() < f.arity() && self.values[x.index()] == Shape::Open {
                        self.values[x.index()] = self.values[y.index()];
                    }
                    continue;
                }
                if let Some(reads) = f.reads(block, x, fields).or_else(|| {
                    let entry = self.before_loop(f, i)?;
                    f.reads(entry, x, fields)
                }) {
                    // Both arms now have the constructor's complete layout.
                    let edge = &mut self.incoming[arm];
                    self.moves[edge.start].1 = y;
                    edge.reads = reads;
                }
            }
        }
    }

    /// If the test follows a short loop, reuse fields read on entry.
    /// No edge can skip that block and enter the loop or its exit.
    fn before_loop<'a>(&self, f: Body<'a>, test: usize) -> Option<&'a Block> {
        let End::Jump(to, _) = f.blocks[test.checked_sub(1)?].end else {
            return None;
        };
        let start = to.index();
        let entry = start.checked_sub(1)?;
        if start >= test || test - start > super::COPY_LIMIT {
            return None;
        }
        let outside = |p| p < entry || p > test;
        if (start..=test).any(|i| self.jumps(i).any(outside)) {
            return None;
        }
        Some(&f.blocks[entry])
    }

    /// Find which fields the code after each join reads of a record.
    fn uses(&mut self, f: Body<'_>, results: Option<(Val, &[Val])>) {
        self.uses.clear();
        self.uses.resize(self.values.len(), ALL);
        for (p, ..) in &self.moves {
            if f.repr.get(p.index()).is_some_and(|&r| record(r)) {
                self.uses[p.index()] = 0;
            }
        }
        for i in 0..f.arity() {
            self.uses[i] = 0;
        }
        if let Some((first, results)) = results {
            for (i, v) in results.iter().enumerate() {
                if record(f.repr[v.index()]) {
                    self.uses[(first + i).index()] = RETURNED;
                }
            }
        } else if let Some(End::Return(results)) = f.blocks.last().map(|b| b.end) {
            for v in f.args(results) {
                self.uses[v.index()] = ALL;
            }
        }
        self.types.clear();
        for &(v, inst) in f.code {
            if let Inst::Field(p, i) = inst {
                let repr = f.repr[v.index()].owned();
                self.uses[p.index()] |= self.field(f.repr[p.index()].ty(), i, repr);
            }
        }
        self.propagate();
    }

    /// Carry each use back to the values that can reach it.
    fn propagate(&mut self) {
        let mut changed = true;
        while changed {
            changed = false;
            let passed = self.passed.iter().map(|&(x, i)| (Val::new(i), x));
            let moves = self.moves.iter().rev().map(|m| (m.0, m.1));
            for (to, from) in moves.chain(passed) {
                let uses = self.uses[from.index()] | self.uses[to.index()];
                changed |= uses != self.uses[from.index()];
                self.uses[from.index()] = uses;
            }
        }
    }

    /// What reading this field says in `uses`. Another variant may not have the
    /// fields that code reads after looking at the tag.
    fn field(&mut self, record: Ty, i: u32, repr: Repr) -> u64 {
        let known = self.types.iter().find(|t| (t.0, t.1) == (record, i));
        let fits = known.is_none_or(|t| t.2 == repr);
        if known.is_none() {
            self.types.push((record, i, repr));
        }
        if fits && (i > 0 || repr != Repr::HALF) && i < SELECTED.trailing_zeros() {
            1 << i
        } else {
            ALL
        }
    }

    /// Where a jump passes a whole record for a parameter that comes apart, pass
    /// only the fields that something reads. If some parameter can't come apart
    /// after all, change no other and return true.
    fn select(&mut self, f: Body<'_>) -> bool {
        let mut again = false;
        for shape in self.values.iter_mut().filter(|s| **s == Shape::Open) {
            *shape = Shape::Whole;
            again = true;
        }
        let mut changed = !again;
        while changed {
            changed = false;
            for &(to, from, _) in &self.moves {
                let read = self.values[from.index()] == Shape::Whole
                    || self.uses[from.index()] & SELECTED != 0;
                let uses = &mut self.uses[to.index()];
                if read && *uses & (ALL | SELECTED) == 0 && self.values[to.index()] != Shape::Whole
                {
                    *uses |= SELECTED;
                    changed = true;
                }
            }
        }
        if !again {
            for p in 0..self.values.len() {
                if self.uses[p] & SELECTED != 0 && self.selected(f, p).is_none() {
                    self.values[p] = Shape::Whole;
                    again = true;
                }
            }
        }
        for p in 0..self.values.len() {
            if self.uses[p] & SELECTED != 0 {
                self.uses[p] &= !SELECTED;
                if !again {
                    self.values[p] = self.selected(f, p).unwrap();
                }
            }
        }
        again
    }

    /// The fields in `uses` of a parameter or a result, unless one has a type that
    /// we don't know or that some record passed for it doesn't have.
    fn selected(&mut self, f: Body<'_>, p: usize) -> Option<Shape> {
        let End::Return(results) = f.blocks.last()?.end else {
            return None;
        };
        let result = |i: usize| f.repr[f.args(results)[i].index()];
        let repr = f.repr.get(p).copied();
        let ty = repr.unwrap_or_else(|| result(p - f.repr.len())).ty();
        let Shape::Fields(all) = self.values[p] else {
            return None;
        };
        let uses = self.uses[p];
        let returned = uses & RETURNED != 0;
        // The zero in place of a missing record is one word, whatever the type. A
        // caller could read more.
        if returned && all.len() == 1 && self.fields[all.range().start].1 == Repr::NUMERAL {
            return None;
        }
        self.fields.push((STATUS, ERROR));
        let start = self.fields.len();
        for i in 0..SELECTED.trailing_zeros() {
            let at = all.range().start + wide(i);
            let known = all.range().contains(&at);
            if uses >> i & 1 == 0 && !(returned && known) {
                continue;
            }
            let &(.., repr) = self.types.iter().find(|t| (t.0, t.1) == (ty, i))?;
            if i == 0 && repr == Repr::HALF || known && !replaces(self.fields[at].1, repr) {
                return None;
            }
            self.fields.push((i, repr));
        }
        Some(Shape::Fields(Args::new(start..self.fields.len())))
    }

    /// Give every value the shape of those passed to it. Return whether some
    /// shape changed.
    fn pass(&mut self, first: Val, arity: usize) -> bool {
        self.changed = false;
        for i in 0..self.moves.len() {
            let (to, from, pass) = self.moves[i];
            let (old, new) = (self.values[to.index()], self.values[from.index()]);
            if old == Shape::Whole {
                if from.index() >= arity {
                    self.need(from);
                    self.changed |= self.values[from.index()] != new;
                }
            } else {
                let new = match (pass, new) {
                    (Pass::Same, Shape::Whole)
                        if from < first && self.uses[to.index()] & ALL == 0 =>
                    {
                        continue;
                    }
                    (Pass::Same, _) | (Pass::Ok, Shape::Open | Shape::Whole) => new,
                    (Pass::Ok, Shape::Fields(args)) => {
                        Shape::Fields(Args::new(args.range().start - 1..args.range().end))
                    }
                    (Pass::Error, _) => Shape::Fields(Args::new(0..1)),
                    (Pass::Whole, _) => Shape::Whole,
                };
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
        if results.iter().map(count).sum::<usize>() > self.limit {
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
            self.fields.push((STATUS, ERROR));
            let start = self.fields.len();
            self.fields.extend_from_within(a.range());
            self.fields
                .extend_from_within(b.range().start + a.len()..b.range().end);
            a = Args::new(start..self.fields.len());
        }
        // A `Nat` can point to a large number. One constructor can have a `U64`
        // where another has a `Nat`, and the bits of the first could look the same.
        let tagged = matches!(self.fields[a.range().start].1, Repr::NUMERAL | Repr::HALF);
        for (a, b) in a.range().zip(b.range()) {
            let (x, y) = (self.fields[a].1, self.fields[b].1);
            if tagged && [(x, y), (y, x)].contains(&(Repr::WORD, Repr::NAT)) {
                return Shape::Whole;
            }
            if !replaces(y, x) && y != Repr::MISSING {
                if !replaces(x, y) && x != Repr::MISSING {
                    return Shape::Whole;
                }
                self.fields[a].1 = y;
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

impl Body<'_> {
    /// Whether the call before `code` already returns the only result of a function
    /// like this in parts. It can come from a function copied here.
    fn split(self, code: &[(Val, Inst)]) -> bool {
        results_after(code) > 0 && self.result().is_some()
    }

    /// Match all fields in layout order.
    fn reads(self, block: &Block, x: Val, fields: &[(u32, Repr)]) -> Option<Args> {
        let start = block
            .range()
            .find(|&i| matches!(self.code[i].1, Inst::Field(r, 0) if r == x))?;
        let range = start..start + fields.len();
        if range.end > block.range().end {
            return None;
        }
        for (&(v, inst), &(i, ty)) in self.code[range.clone()].iter().zip(fields) {
            if !matches!(inst, Inst::Field(r, j) if x == r && j == i)
                || self.repr[v.index()].owned() != ty
            {
                return None;
            }
        }
        Some(Args::new(range))
    }
}

impl Shape {
    /// Whether to pass the value itself or these fields.
    fn fields(self, shapes: &Shapes) -> Option<&[(u32, Repr)]> {
        match self {
            Self::Fields(args) => Some(&shapes.fields[args.range()]),
            _ => None,
        }
    }

    fn types(self, shapes: &Shapes, whole: Repr) -> impl Iterator<Item = Repr> {
        let fields = self.fields(shapes);
        let whole = fields.is_none().then_some(whole);
        whole
            .into_iter()
            .chain(fields.unwrap_or_default().iter().map(|r| r.1))
    }
}

impl Writer {
    /// Report whether splitting a jump argument exposed another fresh record.
    pub(super) fn unpack(&mut self, from: Source<'_>) -> bool {
        let mut nested = false;
        let (f, shapes) = (from.f, from.shapes);
        self.clear();
        self.names.clear();
        self.names.resize(f.repr.len(), Val::NONE);
        self.ssa.literals.extend_from_slice(f.literals);
        for (i, block) in f.blocks.iter().enumerate() {
            let types = block
                .params()
                .flat_map(|p| shapes.values[p.index()].types(shapes, f.repr[p.index()]));
            let first = self.start(types);
            let mut names = std::mem::take(&mut self.passed);
            names.clear();
            names.extend(self.ssa.blocks[i].params());
            if i > 0 && !names.is_empty() {
                self.join(i, first, &mut names, shapes);
            }
            let mut new = names.iter().copied();
            for p in block.params() {
                let fields = shapes.values[p.index()].fields(shapes);
                self.names[p.index()] = self.bind(&mut new, fields, None);
            }
            self.passed = names;
            self.rewrite(from, &f.code[block.range()]);
            nested |= self.leave(from, block);
        }
        nested
    }

    /// Give a parameter the incoming name if every jump agrees. Loop
    /// headers still need all their parameters when we write the back edge.
    fn join(&mut self, i: usize, first: Val, names: &mut [Val], shapes: &Shapes) {
        let last = shapes.incoming[i].last;
        if last >= i || shapes.incoming[last].previous >= i {
            return;
        }
        let jumps = shapes.jumps(i);
        let f = &mut self.ssa;
        let args = |j: usize| {
            let End::Jump(_, args) = f.blocks[j].end else {
                unreachable!()
            };
            args.range().start
        };
        let mut kept = first.index();
        for (n, name) in names.iter_mut().enumerate() {
            let v = f.operands[args(last) + n];
            if replaces(f.repr[v.index()], f.repr[name.index()])
                && jumps.clone().skip(1).all(|j| f.operands[args(j) + n] == v)
            {
                *name = v;
            } else {
                f.repr[kept] = f.repr[name.index()];
                *name = Val::new(kept);
                kept += 1;
            }
        }
        if kept == f.repr.len() {
            return;
        }
        f.repr.truncate(kept);
        f.blocks[i].params.end = narrow(kept);
        for j in jumps {
            let End::Jump(_, args) = &mut f.blocks[j].end else {
                unreachable!()
            };
            let start = args.range().start;
            for (n, &v) in names.iter().enumerate().filter(|(_, v)| **v >= first) {
                f.operands[start + (v.index() - first.index())] = f.operands[start + n];
            }
            *args = Args::new(start..start + (kept - first.index()));
        }
    }

    /// End a block as it did before.
    fn leave(&mut self, from: Source<'_>, block: &Block) -> bool {
        let (f, shapes) = (from.f, from.shapes);
        let mut nested = false;
        let end = match block.end {
            End::Return(args) => {
                let results = &shapes.values[f.repr.len()..];
                let args = self.apart(from, args, results.iter().copied());
                self.absent(f, 0);
                self.finish(args);
                return false;
            }
            End::Jump(to, args) => {
                let mut params = f.blocks[to.index()].params();
                let fields = params.clone().map(|p| shapes.values[p.index()]);
                let reads = shapes
                    .incoming
                    .get(self.block().index())
                    .map_or_else(Args::default, |e| e.reads);
                let args = if !reads.is_empty() && params.clone().any(|p| shapes.split(p)) {
                    self.ssa.arguments(
                        f.code[reads.range()]
                            .iter()
                            .map(|(v, _)| self.names[v.index()]),
                    )
                } else {
                    self.apart(from, args, fields)
                };
                nested = params.any(|p| shapes.split(p))
                    && self.ssa.args(args).iter().any(|&v| self.made(v).is_some());
                End::Jump(to, args)
            }
            End::Branch(test, yes, no) => End::Branch(self.names[test.index()], yes, no),
        };
        self.end(end, !block.code.is_empty());
        nested
    }

    /// Copy the instructions of a block.
    fn rewrite(&mut self, from: Source<'_>, code: &[(Val, Inst)]) {
        let body = from.f;
        let mut code = code.iter();
        while let Some(&(v, inst)) = code.next() {
            match inst {
                Inst::Call(to, args)
                    if !from.signature.is_empty()
                        && to.index() == from.id
                        && !body.split(code.as_slice()) =>
                {
                    let more = self.call(body, 0, (v, to, args), from.signature, from.shapes);
                    code = code.as_slice()[more..].iter();
                }
                Inst::Call(to, args) if !from.shapes.rebuilt.is_empty() => {
                    let args = self.apart(from, args, std::iter::repeat(Shape::Whole));
                    self.names[v.index()] = self.push(Inst::Call(to, args), body.repr[v.index()]);
                }
                // A join can widen the type of a field. Read it through
                // the record if its value cannot stand in for this read.
                Inst::Field(p, i) if from.shapes.split(p) => {
                    let repr = body.repr[v.index()];
                    let known = self.part(self.names[p.index()], i, repr);
                    self.names[v.index()] = known.unwrap_or_else(|| {
                        let fields = self.made(self.names[p.index()]).unwrap();
                        let record = self.make(fields, body.repr[p.index()]);
                        self.push(Inst::Field(record, i), repr)
                    });
                }
                Inst::Literal(tag, end) if from.shapes.values[v.index()] != Shape::Whole => {
                    self.instruction(body, 0, 0, (v, inst));
                    let first = self.push(Inst::Num(from.f.literals[wide(tag)]), Repr::NUMERAL);
                    let zeros = (tag + 1..end).map(|_| self.push(Inst::Num(0), Repr::MISSING));
                    let words = std::iter::once(first).chain(zeros).collect::<Vec<_>>();
                    let args = self.ssa.arguments(words);
                    self.records.push((self.names[v.index()], args));
                }
                _ => self.instruction(body, 0, 0, (v, inst)),
            }
        }
    }

    /// The recursive call takes the fields. A branch that needs their record
    /// can build it here, leaving the allocation off the recursive path.
    fn whole(&mut self, from: Source<'_>, x: Val) -> Val {
        let v = self.names[x.index()];
        if from.shapes.split(x) || from.shapes.rebuilt.iter().any(|&(v, _)| v == x) {
            let fields = self.made(v).unwrap();
            self.make(fields, from.f.repr[x.index()])
        } else {
            v
        }
    }

    /// Make a record, or the one in a result that isn't an error.
    fn make(&mut self, fields: Args, repr: Repr) -> Val {
        let repr = payload(repr.ty()).map_or(repr, Repr::of);
        if fields.is_empty() {
            return self.harmless(repr);
        }
        // Loop formation renames each instruction's operands in place.
        // Two copies of this record must not share the same slots.
        let start = self.ssa.operands.len();
        self.ssa.operands.extend_from_within(fields.range());
        let args = Args::new(start..self.ssa.operands.len());
        self.push(Inst::Record(args), repr)
    }

    /// Keep a result in parts, or put it together if `whole` says that something
    /// needs it. Its status comes before its fields.
    pub(super) fn result(&mut self, args: Args, repr: Repr) -> Val {
        let status = self.ssa.args(args)[0];
        let fields = Args::new(args.range().start + 1..args.range().end);
        if !self.whole {
            let v = self.push(Inst::Record(args), repr);
            self.records.push((v, fields));
            self.statuses.push((v, status));
            return v;
        }
        let zero = self.push(Inst::Num(0), ERROR);
        let test = self.push(Inst::Binary(Bin::Ge, status, zero), Repr::BOOL);
        let next = |k: usize| BlockId::new(self.ssa.blocks.len() + k);
        let (yes, no, join) = (next(0), next(1), next(2));
        self.end(End::Branch(test, yes, no), true);
        self.start(std::iter::empty());
        let record = self.make(fields, repr);
        let record = self.ssa.arguments([record]);
        self.end(End::Jump(join, record), true);
        self.start(std::iter::empty());
        let status = self.ssa.arguments([status]);
        self.end(End::Jump(join, status), true);
        self.start(std::iter::once(repr))
    }

    /// Copy a function as it is, except for what `self` says to change.
    pub(super) fn again(&mut self, spare: &Ssa) {
        let f = Body::of(spare);
        self.names.clear();
        self.names.resize(f.repr.len(), Val::NONE);
        self.start(f.blocks[0].params().map(|p| f.repr[p.index()]));
        for p in f.blocks[0].params() {
            self.names[p.index()] = p;
        }
        let results = self.copy(f, 0, None, None);
        self.absent(f, 0);
        self.finish(results);
    }

    /// Put together the results in parts that something still reads.
    pub(super) fn whole_results(&mut self, spare: &mut Ssa) {
        let result = |c: &(Val, Inst)| {
            matches!(c.1, Inst::Record(_)) && !record(self.ssa.repr[c.0.index()].owned())
        };
        if self.statuses.is_empty() || !self.ssa.code.iter().any(result) {
            return;
        }
        std::mem::swap(&mut self.ssa, spare);
        self.clear();
        self.whole = true;
        self.again(spare);
        self.whole = false;
    }

    /// Read the status of a result in parts instead of the result. Return any
    /// value that needs no instruction.
    pub(super) fn split_result(&mut self, inst: &mut Inst, repr: Repr) -> Option<Val> {
        match inst {
            Inst::Record(args) if repr.can_fail() => return Some(self.result(*args, repr)),
            Inst::Binary(Bin::To, x, _) if repr == ERROR => return self.status(*x),
            Inst::Binary(op, x, _) if op.compares() => {
                if let Some(status) = self.status(*x) {
                    *x = status;
                }
            }
            _ => {}
        }
        None
    }

    /// Keep what `f` says about the fields of its results.
    pub(super) fn absent(&mut self, f: Body<'_>, base: usize) {
        for &(status, field) in f.absent {
            let name = |v: Val| self.names[base + v.index()];
            let (status, field) = (name(status), name(field));
            if ![status, field].contains(&Val::NONE) {
                self.ssa.absent.push((status, field));
            }
        }
    }

    fn status(&self, v: Val) -> Option<Val> {
        let i = self.statuses.binary_search_by_key(&v, |r| r.0).ok()?;
        Some(self.statuses[i].1)
    }

    /// The values to pass for others. A variant with fewer fields than another has
    /// something harmless in place of the rest.
    fn apart(&mut self, from: Source<'_>, args: Args, to: impl Iterator<Item = Shape>) -> Args {
        self.passed.clear();
        for (&x, shape) in from.f.args(args).iter().zip(to) {
            let Some(fields) = shape.fields(from.shapes) else {
                let v = self.whole(from, x);
                self.passed.push(v);
                continue;
            };
            let v = self.names[x.index()];
            let error = from.f.repr[x.index()] == ERROR;
            let mut fields = fields;
            if fields.first().is_some_and(|r| r.0 == STATUS) {
                fields = &fields[1..];
                let status = if error { Some(v) } else { self.status(v) };
                let status = status.unwrap_or_else(|| self.push(Inst::Num(0), ERROR));
                self.passed.push(status);
            }
            let made = self.made(v);
            for &(i, repr) in fields {
                let field = made.and_then(|made| self.ssa.args(made).get(wide(i)));
                let field = match field {
                    Some(&x) if replaces(self.ssa.repr[x.index()], repr) => x,
                    None if made.is_none() && !error => self.push(Inst::Field(v, i), repr),
                    _ => self.harmless(repr),
                };
                self.passed.push(field);
            }
        }
        self.ssa.arguments(self.passed.iter().copied())
    }

    /// A value of any type that needs no release.
    fn harmless(&mut self, repr: Repr) -> Val {
        let word = narrow(self.ssa.literals.len());
        let inst = match payload(repr.ty()).unwrap_or_else(|| repr.ty()) {
            RECORD..=END_RECORD => {
                self.ssa.literals.push(0);
                Inst::Literal(word, word + 1)
            }
            NOTHING | FAILED | INT..=BOOL => Inst::Num(0),
            _ => Inst::Literal(word, word),
        };
        self.push(inst, repr)
    }

    /// A block parameter or call result arrives as one value or several fields.
    /// Only a call result can be read whole by an instruction. Give a
    /// parameter a name and leave its record for an exit that needs it.
    fn bind(
        &mut self,
        next: &mut impl Iterator<Item = Val>,
        fields: Option<&[(u32, Repr)]>,
        result: Option<Repr>,
    ) -> Val {
        let Some(fields) = fields else {
            return next.next().unwrap();
        };
        let (status, fields) = match fields {
            [(STATUS, _), fields @ ..] => (next.next(), fields),
            _ => (None, fields),
        };
        // A function that always succeeds can return a plain record.
        let fails = result.filter(|&r| !record(r));
        let status = status.or_else(|| fails.map(|_| self.push(Inst::Num(0), ERROR)));
        self.ssa.operands.extend(status);
        let start = self.ssa.operands.len();
        let count = fields.iter().map(|r| wide(r.0) + 1).max().unwrap_or(0);
        self.ssa.operands.resize(start + count, Val::NONE);
        for (&(field, _), v) in fields.iter().zip(next) {
            self.ssa.operands[start + wide(field)] = v;
            self.ssa.absent.extend(status.map(|s| (s, v)));
        }
        let args = Args::new(start..start + count);
        if let Some(repr) = fails {
            return self.result(Args::new(start - 1..start + count), repr);
        }
        let record = if let Some(repr) = result {
            self.push(Inst::Record(args), repr)
        } else {
            // A parameter only names its fields. Giving it an instruction
            // would keep an otherwise empty join from forwarding a tail call.
            let name = Val::new(self.ssa.repr.len());
            self.ssa.repr.push(Repr::NUMERAL);
            name
        };
        self.records.push((record, args));
        if let Some(status) = status {
            self.statuses.push((record, status));
        }
        record
    }

    /// Pass a function what it reads of these arguments.
    fn pass(&mut self, args: &[Val], base: usize, params: &[Shape], shapes: &Shapes) {
        self.passed.clear();
        for (x, &shape) in args.iter().zip(params) {
            let x = self.names[base + x.index()];
            let Some(fields) = shape.fields(shapes) else {
                self.passed.push(x);
                continue;
            };
            for &(i, repr) in fields {
                let known = self.part(x, i, repr);
                let value = known.unwrap_or_else(|| self.push(Inst::Field(x, i), repr));
                self.passed.push(value);
            }
        }
    }

    pub(super) fn split_pass(&mut self, args: &[Val], signature: Args, shapes: &Shapes) {
        self.pass(args, 0, &shapes.signatures[signature.range()], shapes);
        self.names.extend_from_slice(&self.passed);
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
        let new = Val::new(self.ssa.repr.len());
        let mut next = Some(Inst::Call(to, args));
        for (i, &shape) in results.iter().enumerate() {
            for repr in shape.types(shapes, f.repr[(v + i).index()]) {
                let k = self.ssa.repr.len() - new.index();
                let inst = next.take().unwrap_or_else(|| Inst::Result(narrow(k)));
                self.push(inst, repr);
            }
        }
        let mut new = (new.index()..self.ssa.repr.len()).map(Val::new);
        for (i, &shape) in results.iter().enumerate() {
            let v = v + i;
            let fields = shape.fields(shapes);
            self.names[base + v.index()] = self.bind(&mut new, fields, Some(f.repr[v.index()]));
        }
        results.len() - 1
    }
}

impl super::Functions {
    /// Keep the proofs for the new calling convention. Each parameter
    /// arrives either whole or as its fields in signature order.
    pub(super) fn parameter_ranges(&mut self, body: usize, signature: Args) {
        let ranges = &mut self.out.ssa.ranges;
        ranges.clear();
        if self.out.bounds.is_empty() {
            return;
        }
        ranges.reserve(self.out.ssa.repr.len());
        let f = self.all.get(body);
        let base = self.all.start(body)[0];
        let params = &self.shapes.signatures[signature.range()];
        for i in 0..f.arity() {
            let ty = f.repr[i];
            if let Some(fields) = params.get(i).and_then(|s| s.fields(&self.shapes)) {
                for &(field, repr) in fields {
                    let bound = if repr.exact() {
                        let bound = self.share.contents.field(ty, wide(field));
                        bound.map(|b| b.signed(repr))
                    } else {
                        None
                    };
                    ranges.push(bound.unwrap_or_else(|| Range::of(repr)));
                }
            } else {
                let bound = if ty.exact() || ty == Repr::WORD {
                    let bound = Range::natural(self.out.bounds[base + i].most());
                    bound.map(|b| b.signed(ty))
                } else {
                    None
                };
                ranges.push(bound.unwrap_or_else(|| Range::of(ty)));
            }
        }
    }
}
