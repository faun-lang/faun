//! Lets jumps skip a test when each way to it already decides the result.
//!
//! In `xs.get(i).ok_or(0)`, one arm of `get` gives an item and the other an
//! error. Then `ok_or` tests which one it got. Each arm can go straight on to
//! the right arm of that test.
use super::{Body, Writer, replaces};
use crate::check::{BOOL, FAILED, NAT, payload};
use crate::share::managed;
use crate::ssa::{Args, Bin, Block, BlockId, End, Host, Inst, Repr, Ssa, Val, narrow, wide};

/// What `Skips::defs` has for the parameter of a block.
const PARAM: Inst = Inst::Result(u32::MAX);

/// A jump to a block.
#[derive(Clone, Copy)]
struct Edge {
    from: u32,
    /// What it passes, in `Skips::passed`.
    args: Args,
    /// The next one to the same block, counted from 1.
    next: u32,
}

#[derive(Default)]
pub(super) struct Skips {
    defs: Vec<Inst>,
    /// The last block that reads each value.
    last: Vec<u32>,
    blocks: Vec<Way>,
    edges: Vec<Edge>,
    passed: Vec<Val>,
}

/// What becomes of a block.
#[derive(Clone, Copy, Default)]
struct Way {
    /// Its last edge, counted from 1.
    edge: u32,
    /// The block whose parameters it gets.
    inputs: u32,
    /// Whether it stays as it is, since a branch or a later block leads to it.
    fixed: bool,
    gone: bool,
    /// Where its jump goes in the end, and what it passes.
    goal: (BlockId, Args),
}

/// What a block tests, if it does nothing else: one of its parameters against a number.
fn test(f: &Ssa, block: &Block) -> Option<(Val, Option<(Bin, Val)>)> {
    let End::Branch(test, ..) = block.end else {
        return None;
    };
    let mut code = f.code[block.range()]
        .iter()
        .filter(|c| !matches!(c.1, Inst::Num(_)));
    match (code.next(), code.next()) {
        (None, _) => Some((test, None)),
        (Some(&(v, Inst::Binary(op, a, b))), None) if v == test && op.compares() => {
            Some((a, Some((op, b))))
        }
        _ => None,
    }
}

impl Skips {
    /// Find the tests to skip in a function. Return whether there are any.
    pub(super) fn find(&mut self, f: &Ssa) -> bool {
        let candidate = |b: &Block| {
            !b.params.is_empty()
                && test(f, b).is_some_and(|(v, _)| b.params.contains(&narrow(v.index())))
        };
        if !f.blocks[1..].iter().any(candidate) {
            return false;
        }
        self.read(f);
        let mut found = false;
        for i in 0..f.blocks.len() {
            let way = self.blocks[i];
            if i != 0 && !way.fixed {
                if way.edge == 0 {
                    self.blocks[i].gone = true;
                    continue;
                }
                if self.forward(f, i) {
                    self.blocks[i].gone = true;
                    continue;
                }
                if self.split(f, i) {
                    self.blocks[i].gone = true;
                    found = true;
                    continue;
                }
            }
            let mut next = self.blocks[i].edge;
            while let Some(at) = next.checked_sub(1) {
                let edge = self.edges[wide(at)];
                next = edge.next;
                self.blocks[wide(edge.from)].goal = (BlockId::new(i), edge.args);
            }
            match f.blocks[i].end {
                End::Jump(to, args) if to.index() > i => {
                    let from = self.passed.len();
                    self.passed.extend_from_slice(f.args(args));
                    self.edge(to, narrow(i), Args::new(from..self.passed.len()));
                }
                End::Branch(_, yes, no) => {
                    self.blocks[yes.index()].fixed = true;
                    self.blocks[no.index()].fixed = true;
                }
                _ => {}
            }
        }
        found
    }

    fn read(&mut self, f: &Ssa) {
        self.defs.clear();
        self.defs.resize(f.repr.len(), PARAM);
        self.last.clear();
        self.last.resize(f.repr.len(), 0);
        self.blocks.clear();
        self.blocks.resize(f.blocks.len(), Way::default());
        self.edges.clear();
        self.passed.clear();
        for (i, block) in f.blocks.iter().enumerate() {
            let at = narrow(i);
            self.blocks[i].inputs = at;
            for &(v, inst) in &f.code[block.range()] {
                if v != Val::NONE {
                    self.defs[v.index()] = inst;
                }
                inst.inputs(&f.operands, |x| self.last[x.index()] = at);
            }
            match block.end {
                End::Jump(to, args) => {
                    if to.index() <= i {
                        self.blocks[to.index()].fixed = true;
                    }
                    for v in f.args(args) {
                        self.last[v.index()] = at;
                    }
                }
                End::Return(args) => {
                    for v in f.args(args) {
                        self.last[v.index()] = at;
                    }
                }
                End::Branch(v, ..) => self.last[v.index()] = at,
            }
        }
    }

    fn edge(&mut self, to: BlockId, from: u32, args: Args) {
        let next = self.blocks[to.index()].edge;
        self.edges.push(Edge { from, args, next });
        self.blocks[to.index()].edge = narrow(self.edges.len());
    }

    fn edges(&self, block: usize) -> impl Iterator<Item = Edge> {
        let mut next = self.blocks[block].edge;
        std::iter::from_fn(move || {
            let edge = self.edges[wide(next.checked_sub(1)?)];
            next = edge.next;
            Some(edge)
        })
    }

    fn inputs(&self, f: &Ssa, block: usize) -> impl Iterator<Item = Val> {
        f.blocks[wide(self.blocks[block].inputs)].params()
    }

    /// Whether nothing from block `end` on reads what a block defines or gets.
    fn inside(&self, f: &Ssa, i: usize, end: usize) -> bool {
        let last = |v: Val| wide(self.last[v.index()]);
        self.inputs(f, i).all(|v| last(v) < end)
            && f.code[f.blocks[i].range()].iter().all(|c| last(c.0) <= i)
    }

    /// Send the edges of a block without code on to where it goes.
    fn forward(&mut self, f: &Ssa, i: usize) -> bool {
        let End::Jump(to, args) = f.blocks[i].end else {
            return false;
        };
        if !f.blocks[i].code.is_empty() || to.index() <= i || !self.inside(f, i, i + 1) {
            return false;
        }
        let mut next = self.blocks[i].edge;
        while let Some(at) = next.checked_sub(1) {
            let edge = self.edges[wide(at)];
            next = edge.next;
            let from = self.passed.len();
            for &v in f.args(args) {
                let k = self.inputs(f, i).position(|p| p == v);
                let v = k.map_or(v, |k| self.passed[edge.args.range()][k]);
                self.passed.push(v);
            }
            self.edge(to, edge.from, Args::new(from..self.passed.len()));
        }
        true
    }

    /// Send the edges of a test on to its arms, if they all decide it.
    fn split(&mut self, f: &Ssa, i: usize) -> bool {
        let (Some((v, by)), End::Branch(_, yes, no)) = (test(f, &f.blocks[i]), f.blocks[i].end)
        else {
            return false;
        };
        let Some(k) = self.inputs(f, i).position(|p| p == v) else {
            return false;
        };
        let by = match by {
            None => (Bin::Ne, 0),
            Some((op, b)) => match self.defs[b.index()] {
                Inst::Num(n) if !f.repr[v.index()].wraps() && f.repr[v.index()] != Repr::DOUBLE => {
                    (op, n)
                }
                _ => return false,
            },
        };
        let result = |e: Edge| self.result(f, self.passed[e.args.range()][k], by);
        if !self.edges(i).all(|e| result(e).is_some()) || !self.inside(f, i, end(f, yes, no)) {
            return false;
        }
        let mut next = self.blocks[i].edge;
        while let Some(at) = next.checked_sub(1) {
            let edge = self.edges[wide(at)];
            next = edge.next;
            let result = self.result(f, self.passed[edge.args.range()][k], by);
            let to = if result == Some(true) { yes } else { no };
            self.edge(to, edge.from, edge.args);
        }
        for to in [yes, no] {
            self.blocks[to.index()].inputs = self.blocks[i].inputs;
        }
        true
    }

    /// What comparing a value with a number gives, if that's known.
    fn result(&self, f: &Ssa, v: Val, (op, n): (Bin, i64)) -> Option<bool> {
        if let Inst::Num(m) = self.defs[v.index()] {
            return Some(match op {
                Bin::Eq => m == n,
                Bin::Ne => m != n,
                Bin::Lt => m < n,
                Bin::Ge => m >= n,
                Bin::Le => m <= n,
                Bin::Gt => m > n,
                _ => return None,
            });
        }
        let negative = self.negative(f, v)?;
        match op {
            Bin::Lt if n == 0 => Some(negative),
            Bin::Ge if n == 0 => Some(!negative),
            Bin::Eq if n < 0 && !negative => Some(false),
            Bin::Ne if n < 0 && !negative => Some(true),
            _ => None,
        }
    }

    /// Whether a value is negative, as an error is.
    fn negative(&self, f: &Ssa, v: Val) -> Option<bool> {
        let ty = f.repr[v.index()].ty();
        let value = payload(ty).is_none() && (managed(ty) || matches!(ty, NAT | BOOL));
        match self.defs[v.index()] {
            _ if ty == FAILED => Some(true),
            Inst::Record(_)
            | Inst::Literal(..)
            | Inst::Host(
                Host::Array | Host::Append | Host::Cons | Host::SetWord | Host::Concat,
                _,
            ) => Some(false),
            // The type of what goes around a loop doesn't say whether it's an error.
            Inst::Result(u32::MAX) => None,
            _ => value.then_some(false),
        }
    }
}

/// The first block after both arms of a branch that something else leads to.
fn end(f: &Ssa, yes: BlockId, no: BlockId) -> usize {
    let (first, second) = (yes.min(no).index(), yes.max(no).index());
    let to = f.blocks[first..second].iter().filter_map(|b| match b.end {
        End::Jump(to, _) if to.index() >= second => Some(to.index()),
        _ => None,
    });
    to.min().unwrap_or(f.blocks.len())
}

impl Writer {
    pub(super) fn skip(&mut self, f: &Ssa, skips: &Skips) {
        self.clear();
        self.names.clear();
        self.names.resize(f.repr.len(), Val::NONE);
        self.ssa.literals.extend_from_slice(&f.literals);
        self.starts.clear();
        for (i, block) in f.blocks.iter().enumerate() {
            self.starts.push(BlockId::new(self.ssa.blocks.len()));
            let way = skips.blocks[i];
            if way.gone {
                continue;
            }
            let own = wide(way.inputs) == i;
            if own {
                let new = self.start(block.params().map(|p| f.repr[p.index()]));
                for (i, p) in block.params().enumerate() {
                    self.names[p.index()] = new + i;
                }
            } else {
                self.arm(f, skips, i);
            }
            for &c in &f.code[block.range()] {
                self.instruction(Body::of(f), 0, 0, c);
            }
            let end = match block.end {
                End::Return(args) => {
                    let args = self.renamed(Body::of(f), 0, args);
                    self.finish(args);
                    break;
                }
                End::Jump(to, args) if to.index() <= i => {
                    End::Jump(to, self.renamed(Body::of(f), 0, args))
                }
                End::Jump(..) => {
                    let (to, args) = way.goal;
                    let args = skips.passed[args.range()].iter();
                    let args = args.map(|v| self.names[v.index()]);
                    End::Jump(to, self.ssa.arguments(args))
                }
                End::Branch(test, yes, no) => End::Branch(self.names[test.index()], yes, no),
            };
            self.end(end, !own || !block.code.is_empty());
        }
        for block in &mut self.ssa.blocks {
            match &mut block.end {
                End::Jump(to, _) => *to = self.starts[to.index()],
                End::Branch(_, yes, no) => {
                    *yes = self.starts[yes.index()];
                    *no = self.starts[no.index()];
                }
                End::Return(_) => {}
            }
        }
        self.starts.clear();
    }

    /// Start an arm of a test that jumps skip.
    fn arm(&mut self, f: &Ssa, skips: &Skips, i: usize) {
        let mut kept = vec![];
        for (k, p) in skips.inputs(f, i).enumerate() {
            if wide(skips.last[p.index()]) < i {
                continue;
            }
            let repr = f.repr[p.index()];
            let mut passed = skips.edges(i).map(|e| self.passed_by(e.from)[k]);
            let first = passed.next().unwrap();
            if passed.all(|v| v == first) && stands(self.ssa.repr[first.index()], repr) {
                self.names[p.index()] = first;
            } else {
                kept.push((k, p));
            }
        }
        let new = self.start(kept.iter().map(|p| f.repr[p.1.index()]));
        for (i, &(_, p)) in kept.iter().enumerate() {
            self.names[p.index()] = new + i;
        }
        for e in skips.edges(i) {
            let passed: Vec<_> = kept
                .iter()
                .map(|&(k, _)| self.passed_by(e.from)[k])
                .collect();
            let args = self.ssa.arguments(passed);
            let from = self.starts[wide(e.from)];
            self.ssa.blocks[from.index()].end = End::Jump(BlockId::new(i), args);
        }
    }

    fn passed_by(&self, from: u32) -> &[Val] {
        match self.ssa.blocks[self.starts[wide(from)].index()].end {
            End::Jump(_, args) => self.ssa.args(args),
            _ => &[],
        }
    }
}

/// Whether a value can take the place of a result that is known not to be an
/// error, or of an error.
fn stands(value: Repr, other: Repr) -> bool {
    let (a, b) = (value.ty(), other.ty());
    replaces(value, other) || managed(a) && payload(a).unwrap_or(a) == payload(b).unwrap_or(b)
}
