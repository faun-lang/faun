//! Translate the checked program into SSA, one function at a time. The walk
//! expands small functions in place and keeps values symbolic for as long as
//! it can: a constructor that is matched right away is never built, and a
//! comparison becomes the branch that asked for it.
use crate::image::{EMPTY, Image};
use crate::info::Info;
use crate::ssa::{Class, Cond, End, Inst, Kind, ListOp, NONE, NatOp, Part, Run, Ssa, Test, id, ix};
use crate::types::{Form, Types, slot};
use barb::{
    Atom, Body, Constant, ConstantView, CtorId, Definition, Expr, ExprId, Facts, FnId, Program,
    TypeId, TypeShape, type_shape,
};

/// The most expressions to expand into one function.
const BUDGET: u32 = 1500;
/// The largest function to copy to more than one place.
const SMALL: u32 = 24;
const DEEPEST: usize = 24;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Val {
    /// Words in the pool, by the type's layout.
    Words(Run),
    /// A number up to a bound.
    Int(u32, u64),
    N(u128),
    /// Arithmetic that may not fit in a word. Often only its low bits matter.
    Wide(u32),
    /// Fields in the pool of values.
    Con(CtorId, Run),
    /// A constant.
    K(u32),
    /// An expression to compute where it is used.
    Lazy(u32),
    /// A top-level value to compute once, when something first needs it.
    Top(FnId),
    /// The first constructor if the test holds, and otherwise the second.
    Cond(Cond, CtorId, CtorId),
    /// A double whose NaN is not the usual one.
    Float(u32),
    /// A list without its first elements: a buffer, a view and a number.
    Rest(u32, u32, u32),
    /// Control never gets here.
    Never,
}

pub(crate) type Typed = (Val, TypeId);

#[derive(Clone, Copy)]
pub(crate) enum Dest {
    /// Return it.
    Tail,
    /// Collect it at a join.
    Value(usize),
    /// Go to the arm for its constructor.
    Cases(usize),
}

/// A block that ends by handing a value to a join.
#[derive(Clone, Copy)]
struct Edge {
    block: u32,
    /// The constructor, if the join is an arm. The values are then its fields.
    ctor: Option<CtorId>,
    vals: Run,
    words: Run,
    /// For each value, its word if it's a natural that is known to fit in one,
    /// and otherwise `NONE`.
    plain: Run,
    ty: TypeId,
}

pub(crate) struct Lower<'a> {
    pub(crate) p: &'a Program,
    pub(crate) facts: Facts,
    pub(crate) info: Info,
    pub(crate) types: Types<'a>,
    pub(crate) image: Image,
    pub(crate) ssa: Ssa,
    pub(crate) error: Option<String>,
    pool: Vec<u32>,
    vals: Vec<Typed>,
    pub(crate) wides: Vec<(NatOp, Val, Val)>,
    lazies: Vec<(ExprId, usize, usize)>,
    pub(crate) consts: Vec<Constant<'a>>,
    joins: Vec<Vec<Edge>>,
    locals: Vec<Typed>,
    stack: Vec<FnId>,
    spent: u32,
    /// The number of each function that has one.
    targets: Vec<u32>,
    pub(crate) queue: Vec<FnId>,
    /// The cells whose fields are in registers, and where those are.
    open: Vec<(u32, u32)>,
    /// For each top-level value computed once, the cell that keeps it.
    kept: rustc_hash::FxHashMap<FnId, u64>,
    /// How many places call each function.
    callers: Vec<u32>,
    data: rustc_hash::FxHashMap<(TypeId, &'a [u8]), Vec<u64>>,
}

impl<'a> Lower<'a> {
    pub(crate) fn new(p: &'a Program) -> Self {
        let facts = p.meanings();
        let mut info = crate::info::scan(p, &facts);
        let types = Types::new(p, std::mem::take(&mut info.exposed));
        let count = p.functions().len();
        let mut callers = vec![0; count];
        for f in p.function_ids() {
            if let Some(body) = p.function(f).body() {
                count_calls(p, body, &mut callers);
            }
        }
        let mut lower = Self {
            p,
            facts,
            info,
            types,
            image: Image::new(),
            ssa: Ssa::default(),
            error: None,
            pool: vec![],
            vals: vec![],
            wides: vec![],
            lazies: vec![],
            consts: vec![],
            joins: vec![],
            locals: vec![],
            stack: vec![],
            spent: 0,
            targets: vec![NONE; count],
            queue: vec![],
            open: vec![],
            kept: rustc_hash::FxHashMap::default(),
            callers,
            data: rustc_hash::FxHashMap::default(),
        };
        lower.target(p.entry());
        lower
    }

    fn target(&mut self, f: FnId) -> u32 {
        if self.targets[f.index()] == NONE {
            self.targets[f.index()] = id(self.queue.len());
            self.queue.push(f);
        }
        self.targets[f.index()]
    }

    pub(crate) fn function(&mut self, f: FnId) {
        self.pool.clear();
        self.vals.clear();
        self.wides.clear();
        self.lazies.clear();
        self.consts.clear();
        self.locals.clear();
        self.joins.clear();
        self.open.clear();
        self.spent = 0;
        let mut kinds = Vec::new();
        for &ty in self.p.params(f) {
            let layout = self.types.layout(ty);
            kinds.extend(self.types.kinds(layout));
        }
        self.ssa.begin(&kinds);
        let mut next = 0;
        for &ty in self.p.params(f) {
            let v = self.unflatten(ty, &mut next);
            self.locals.push((v, ty));
        }
        self.skip(f, 0);
        self.stack.push(f);
        let body = self.p.function(f).body().expect("a function with a body");
        self.body(body, 0, Dest::Tail);
        self.stack.pop();
        for block in &mut self.ssa.blocks {
            if matches!(block.end, End::Open) {
                block.end = End::Stop;
            }
        }
    }

    // Take the words of a type from consecutive values.
    fn unflatten(&mut self, ty: TypeId, next: &mut u32) -> Val {
        let layout = self.types.layout(ty);
        let count = id(self.types.kinds(layout).len());
        let start = id(self.pool.len());
        self.pool.extend(*next..*next + count);
        *next += count;
        self.value_of(ty, Run { start, len: count })
    }

    pub(crate) fn take(&mut self, ty: TypeId, first: u32) -> Val {
        self.unflatten(ty, &mut { first })
    }

    fn value_of(&mut self, ty: TypeId, words: Run) -> Val {
        match self.types.form(ty) {
            Form::Bounded(most) => Val::Int(self.pool[ix(words.start)], most),
            _ => Val::Words(words),
        }
    }

    fn save(&mut self, words: &[u32]) -> Run {
        let start = id(self.pool.len());
        self.pool.extend(words);
        Run {
            start,
            len: id(words.len()),
        }
    }

    fn save_vals(&mut self, vals: &[Typed]) -> Run {
        let start = id(self.vals.len());
        self.vals.extend(vals);
        Run {
            start,
            len: id(vals.len()),
        }
    }

    // Bodies.

    fn body(&mut self, body: Body, base: usize, dest: Dest) {
        let p = self.p;
        for &e in p.bindings(body.bindings) {
            let v = if let Expr::Call(f, _) = p.expr(e)
                && self.is_top(f)
            {
                (Val::Top(f), p.function(f).result)
            } else if self.info.lazy[e.index()] {
                self.lazies.push((e, base, self.locals.len()));
                (
                    Val::Lazy(id(self.lazies.len() - 1)),
                    p.function(p.entry()).result,
                )
            } else {
                let v = self.value(e, base);
                self.settle(v)
            };
            self.locals.push(v);
        }
        self.eval(body.tail, base, dest);
    }

    fn eval(&mut self, e: ExprId, base: usize, dest: Dest) {
        if let Some(v) = self.simple(e, base) {
            return self.give(v, dest);
        }
        match self.p.expr(e) {
            Expr::Match(on, arms) => self.matching(on, arms, base, dest),
            Expr::Call(f, args) => self.call(f, args, base, dest),
            _ => unreachable!("simple expressions have values"),
        }
    }

    fn value(&mut self, e: ExprId, base: usize) -> Typed {
        if let Some(v) = self.simple(e, base) {
            return v;
        }
        self.joins.push(vec![]);
        self.eval(e, base, Dest::Value(self.joins.len() - 1));
        let edges = self.joins.pop().unwrap();
        self.join(&edges)
    }

    fn simple(&mut self, e: ExprId, base: usize) -> Option<Typed> {
        match self.p.expr(e) {
            Expr::Atom(a) => Some(self.local(a, base)),
            Expr::Static(c) => Some(self.constant(self.p.constant(c))),
            Expr::Con(ctor, args) => {
                let p = self.p;
                let fields: Vec<_> = (p.atoms(args).iter())
                    .map(|&a| {
                        let v = self.local(a, base);
                        self.settle_unless_number(v)
                    })
                    .collect();
                Some((self.construct(ctor, &fields), p.ctor(ctor).owner))
            }
            Expr::Call(f, args) => {
                let v = self.primitive(f, args, base)?;
                Some((v, self.p.function(f).result))
            }
            Expr::Match(..) => None,
        }
    }

    pub(crate) fn constant(&mut self, c: Constant<'a>) -> Typed {
        let ctor = c.constructor();
        let ty = self.p.ctor(ctor).owner;
        if let ConstantView::Natural(n) = c.view() {
            let n = n.to_biguint();
            if let Ok(n) = u128::try_from(&n) {
                return (Val::N(n), ty);
            }
        }
        if let ConstantView::Constructor(view) = c.view() {
            if self.p.fields(ctor).is_empty() {
                return (Val::Con(ctor, Run::EMPTY), ty);
            }
            if matches!(type_shape(self.p, ty), TypeShape::Wrapper { .. }) {
                return (self.constant(view.fields()[0]).0, ty);
            }
        }
        self.consts.push(c);
        (Val::K(id(self.consts.len() - 1)), ty)
    }

    pub(crate) fn local(&mut self, atom: Atom, base: usize) -> Typed {
        let v = self.locals[base + atom.0.index()];
        match v.0 {
            Val::Lazy(i) => self.force(i, None),
            Val::Top(f) => self.once(f),
            _ => v,
        }
    }

    // Compute a delayed expression, for a join if there is one. It binds
    // locals of its own after the ones that it can see.
    fn force(&mut self, lazy: u32, dest: Option<Dest>) -> Typed {
        let (e, base, top) = self.lazies[ix(lazy)];
        let start = self.locals.len();
        let base = if matches!(self.p.expr(e), Expr::Match(..)) {
            self.locals.extend_from_within(base..top);
            start
        } else {
            base
        };
        let v = if let Some(dest) = dest {
            self.eval(e, base, dest);
            (Val::Never, self.p.function(self.p.entry()).result)
        } else {
            self.value(e, base)
        };
        self.locals.truncate(start);
        v
    }

    // Prepare a value for more than one use.
    fn settle(&mut self, (v, ty): Typed) -> Typed {
        let v = match v {
            Val::Wide(_) => {
                let w = self.nat_word(v);
                Val::Words(self.save(&[w]))
            }
            Val::Cond(..) | Val::Rest(..) => {
                let words = self.flatten(v, ty);
                self.value_of(ty, words)
            }
            _ => v,
        };
        (v, ty)
    }

    // A word type keeps only the low bits, so its field can stay symbolic.
    fn settle_unless_number(&mut self, v: Typed) -> Typed {
        if matches!(v.0, Val::Wide(_)) {
            v
        } else {
            self.settle(v)
        }
    }

    fn construct(&mut self, ctor: CtorId, fields: &[Typed]) -> Val {
        let owner = self.p.ctor(ctor).owner;
        match type_shape(self.p, owner) {
            TypeShape::Wrapper { .. } => {
                if let Form::Bounded(most) = self.types.layout(owner).form {
                    return match fields[0].0 {
                        Val::Float(_) | Val::N(_) | Val::Never => fields[0].0,
                        Val::Int(v, hi) => Val::Int(v, hi.min(most)),
                        v => Val::Int(self.low(v), most),
                    };
                }
                self.settle(fields[0]).0
            }
            TypeShape::Natural { empty, .. } => {
                if ctor == empty {
                    return Val::N(0);
                }
                let v = self.nat(NatOp::Add, fields[0].0, Val::N(1));
                self.settle((v, owner)).0
            }
            TypeShape::Sequence {
                empty, recursive, ..
            } => {
                if ctor == empty {
                    let none = [self.ssa.num(EMPTY), self.ssa.num(0)];
                    return Val::Words(self.save(&none));
                }
                self.change(ListOp::Push, fields[recursive], None, fields[1 - recursive])
            }
            _ => {
                let fields: Vec<_> = fields.iter().map(|&v| self.settle(v)).collect();
                Val::Con(ctor, self.save_vals(&fields))
            }
        }
    }

    // Matching.

    fn matching(&mut self, on: Atom, arms: barb::Range, base: usize, dest: Dest) {
        let p = self.p;
        let top = self.locals.len();
        self.joins.push(vec![]);
        let cases = Dest::Cases(self.joins.len() - 1);
        let v = self.locals[base + on.0.index()];
        if let Val::Lazy(i) = v.0 {
            self.force(i, Some(cases));
        } else {
            let v = self.local(on, base);
            self.give(v, cases);
        }
        let edges = self.joins.pop().unwrap();
        for arm in p.arms(arms) {
            let mine: Vec<_> = (edges.iter())
                .filter(|e| e.ctor == Some(arm.ctor))
                .copied()
                .collect();
            if mine.is_empty() {
                continue;
            }
            let open = self.open.len();
            self.enter(&mine, edges.len() == 1, arm.ctor);
            self.body(arm.body, base, dest);
            self.open.truncate(open);
            self.locals.truncate(top);
        }
    }

    // Start an arm and bind the fields.
    fn enter(&mut self, edges: &[Edge], only: bool, ctor: CtorId) {
        if let &[edge] = edges {
            if !only || edge.block != self.ssa.current() {
                self.follow(edge.block);
            }
            self.locals.extend_from_slice(&self.vals[edge.vals.range()]);
            return;
        }
        self.meet(edges, self.p.fields(ctor));
    }

    // Continue in a new block after another one.
    fn follow(&mut self, block: u32) {
        let to = self.ssa.start(&[]);
        self.ssa.blocks[ix(block)].end = End::Jump(to, Run::EMPTY);
    }

    // Start a block that several others jump to, and bind the values that they
    // bring. Naturals that all fit in a word stay plain words.
    fn meet(&mut self, edges: &[Edge], types: &[TypeId]) {
        let mut kinds = Vec::new();
        let mut plain = Vec::new();
        for (i, &ty) in types.iter().enumerate() {
            let at = kinds.len();
            let layout = self.types.layout(ty);
            kinds.extend(self.types.kinds(layout));
            let fits = |e: &Edge| self.pool[ix(e.plain.start) + i] != NONE;
            let whole = self.types.form(ty) == Form::Nat && edges.iter().all(fits);
            if whole {
                kinds[at] = Kind::Raw;
            }
            plain.push(whole.then_some(at));
        }
        let to = self.ssa.start(&kinds);
        for edge in edges {
            let mut words = self.pool[edge.words.range()].to_vec();
            for (i, at) in plain.iter().enumerate() {
                if let Some(at) = *at {
                    words[at] = self.pool[ix(edge.plain.start) + i];
                }
            }
            let run = self.ssa.run(&words);
            self.ssa.blocks[ix(edge.block)].end = End::Jump(to, run);
        }
        let mut next = self.ssa.blocks[ix(to)].param;
        for (i, &ty) in types.iter().enumerate() {
            let v = if plain[i].is_some() {
                let most = edges
                    .iter()
                    .map(|e| match self.vals[ix(e.vals.start) + i].0 {
                        Val::Int(_, hi) => hi,
                        Val::N(n) => n as u64,
                        v => unreachable!("{v:?} is not a plain word"),
                    });
                next += 1;
                Val::Int(next - 1, most.max().unwrap_or(0))
            } else {
                self.unflatten(ty, &mut next)
            };
            self.locals.push((v, ty));
        }
    }

    fn join(&mut self, edges: &[Edge]) -> Typed {
        match edges {
            [] => {
                self.ssa.start(&[]);
                (Val::Never, self.p.function(self.p.entry()).result)
            }
            [edge] => {
                if edge.block != self.ssa.current() {
                    self.follow(edge.block);
                }
                self.vals[ix(edge.vals.start)]
            }
            [edge, ..] => {
                self.meet(edges, &[edge.ty]);
                self.locals.pop().unwrap()
            }
        }
    }

    // The word of a natural that is known to fit in one, or `NONE`.
    fn plain(&mut self, v: Val) -> u32 {
        match v {
            Val::Int(w, _) => w,
            Val::N(n) => u64::try_from(n).map_or(NONE, |n| self.ssa.num(n)),
            _ => NONE,
        }
    }

    /// Deliver a value. This ends the block.
    fn give(&mut self, (v, ty): Typed, dest: Dest) {
        if matches!(v, Val::Never) {
            return self.ssa.end(End::Stop);
        }
        match dest {
            Dest::Tail => {
                let words = self.flatten(v, ty);
                let run = self.ssa.run(&self.pool[words.range()]);
                self.ssa.end(End::Return(run));
            }
            Dest::Value(at) => {
                let plain = self.plain(v);
                let words = self.flatten(v, ty);
                let edge = Edge {
                    block: self.ssa.current(),
                    ctor: None,
                    vals: self.save_vals(&[(v, ty)]),
                    words,
                    plain: self.save(&[plain]),
                    ty,
                };
                self.joins[at].push(edge);
            }
            Dest::Cases(at) => self.cases(v, ty, at),
        }
    }

    fn edge(&mut self, at: usize, ctor: CtorId, fields: Run) {
        let mut words = Vec::new();
        let mut plain = Vec::new();
        for i in fields.range() {
            let (v, ty) = self.vals[i];
            plain.push(self.plain(v));
            let run = self.flatten(v, ty);
            words.extend_from_slice(&self.pool[run.range()]);
        }
        let edge = Edge {
            block: self.ssa.current(),
            ctor: Some(ctor),
            vals: fields,
            words: self.save(&words),
            plain: self.save(&plain),
            ty: self.p.ctor(ctor).owner,
        };
        self.joins[at].push(edge);
    }

    // Branch, and let each side deliver something. A known test needs neither.
    fn fork(&mut self, cond: Cond, yes: impl FnOnce(&mut Self), no: impl FnOnce(&mut Self)) {
        if let (Some(a), Some(b)) = (self.ssa.constant(cond.a), self.ssa.constant(cond.b))
            && cond.class != Class::Nat
        {
            let (a, b) = if cond.class == Class::Half {
                (a & 0xffff_ffff, b & 0xffff_ffff)
            } else {
                (a, b)
            };
            return if cond.test.holds(a, b) {
                yes(self)
            } else {
                no(self)
            };
        }
        let from = ix(self.ssa.current());
        let open = self.open.len();
        let left = self.ssa.start(&[]);
        yes(self);
        self.open.truncate(open);
        let right = self.ssa.start(&[]);
        no(self);
        self.open.truncate(open);
        self.ssa.blocks[from].end = End::Branch(cond, left, right);
    }

    fn cases(&mut self, v: Val, ty: TypeId, at: usize) {
        match type_shape(self.p, ty) {
            TypeShape::Uninhabited => self.ssa.end(End::Stop),
            TypeShape::Wrapper { constructor, field } => {
                let fields = self.save_vals(&[(v, field)]);
                self.edge(at, constructor, fields);
            }
            TypeShape::Natural { empty, push, .. } => self.natural_cases(v, ty, at, empty, push),
            TypeShape::Sequence {
                empty,
                push,
                recursive,
                element,
            } => {
                self.list_cases(v, ty, at, (empty, push, recursive, element));
            }
            _ => match v {
                Val::Con(ctor, fields) => self.edge(at, ctor, fields),
                Val::Cond(cond, a, b) => self.fork(
                    cond,
                    |s| s.edge(at, a, Run::EMPTY),
                    |s| s.edge(at, b, Run::EMPTY),
                ),
                Val::K(c) if let ConstantView::Constructor(view) = self.consts[ix(c)].view() => {
                    let fields: Vec<_> = view
                        .fields()
                        .into_iter()
                        .map(|c| self.constant(c))
                        .collect();
                    let fields = self.save_vals(&fields);
                    self.edge(at, view.constructor(), fields);
                }
                _ => {
                    let words = self.flatten(v, ty);
                    self.tags(ty, words, at);
                }
            },
        }
    }

    fn natural_cases(&mut self, v: Val, ty: TypeId, at: usize, zero: CtorId, succ: CtorId) {
        if let Val::N(n) = v {
            return if n == 0 {
                self.edge(at, zero, Run::EMPTY);
            } else {
                let fields = self.save_vals(&[(Val::N(n - 1), ty)]);
                self.edge(at, succ, fields);
            };
        }
        let v = if let Val::Int(..) = v {
            v
        } else {
            self.settle((v, ty)).0
        };
        let word = if let Val::Int(w, _) = v {
            w
        } else {
            self.nat_word(v)
        };
        let none = self.ssa.num(0);
        let cond = Cond {
            test: Test::Equal,
            class: Class::Word,
            a: word,
            b: none,
        };
        self.fork(
            cond,
            |s| s.edge(at, zero, Run::EMPTY),
            |s| {
                let less = s.nat(NatOp::Monus, v, Val::N(1));
                let less = s.settle((less, ty));
                let fields = s.save_vals(&[less]);
                s.edge(at, succ, fields);
            },
        );
    }

    fn list_cases(
        &mut self,
        v: Val,
        ty: TypeId,
        at: usize,
        (empty, push, recursive, element): (CtorId, CtorId, usize, TypeId),
    ) {
        let (cond, buffer, view, index) = if let Val::Rest(buffer, view, n) = v {
            let length = self.length(view);
            let cond = Cond {
                test: Test::AtLeast,
                class: Class::Word,
                a: n,
                b: length,
            };
            (cond, buffer, view, n)
        } else {
            let words = self.flatten(v, ty);
            let (buffer, view) = (self.pool[ix(words.start)], self.pool[ix(words.start) + 1]);
            let none = self.ssa.num(0);
            let cond = Cond {
                test: Test::Equal,
                class: Class::Half,
                a: view,
                b: none,
            };
            (cond, buffer, view, NONE)
        };
        self.fork(
            cond,
            |s| s.edge(at, empty, Run::EMPTY),
            |s| {
                let head = s.item(element, buffer, view, index);
                let view = if index == NONE {
                    view
                } else {
                    s.bin(crate::ssa::Bin::Drop, view, index)
                };
                let step = s.ssa.num((1 << 32) - 1);
                let rest = s.bin(crate::ssa::Bin::Add, view, step);
                let tail = (Val::Words(s.save(&[buffer, rest])), ty);
                let head = (head, element);
                let fields = if recursive == 0 {
                    [tail, head]
                } else {
                    [head, tail]
                };
                let fields = s.save_vals(&fields);
                s.edge(at, push, fields);
            },
        );
    }

    fn item(&mut self, ty: TypeId, buffer: u32, view: u32, index: u32) -> Val {
        let elem = self.types.element(ty);
        let layout = self.types.layout(ty);
        let kinds = self.types.kinds(layout).to_vec();
        let mut words = Vec::with_capacity(kinds.len());
        for (word, kind) in (0u8..).zip(kinds) {
            let part = Part {
                stride: u8::try_from(elem.stride()).unwrap(),
                width: u8::try_from(elem.width()).unwrap(),
                word,
            };
            words.push(self.ssa.push(kind, Inst::Item(buffer, view, index, part)));
        }
        let words = self.save(&words);
        self.value_of(ty, words)
    }

    // Find the constructor of a value in registers or in a cell.
    fn tags(&mut self, ty: TypeId, words: Run, at: usize) {
        let cell = self.types.form(ty) == Form::Cell;
        let count = id(self.p.ctors(ty).len());
        if count == 1 {
            return self.arm(ty, words, 0, at);
        }
        let first = self.pool[ix(words.start)];
        let tag = if cell {
            self.ssa.push(Kind::Raw, Inst::Tag(first))
        } else {
            first
        };
        self.search(ty, words, tag, (0, count), at);
    }

    fn search(&mut self, ty: TypeId, words: Run, tag: u32, (low, high): (u32, u32), at: usize) {
        if high - low == 1 {
            return self.arm(ty, words, low, at);
        }
        let middle = low.midpoint(high);
        let (test, b) = if middle == low + 1 {
            (Test::Equal, low)
        } else {
            (Test::Below, middle)
        };
        let b = self.ssa.num(b.into());
        let cond = Cond {
            test,
            class: Class::Word,
            a: tag,
            b,
        };
        self.fork(
            cond,
            |s| s.search(ty, words, tag, (low, middle), at),
            |s| s.search(ty, words, tag, (middle, high), at),
        );
    }

    fn arm(&mut self, ty: TypeId, words: Run, tag: u32, at: usize) {
        let ctor = self.p.ctor_at(ty, tag);
        let form = self.types.form(ty);
        let layout = self.types.layout(ty);
        let all = self.types.kinds(layout).to_vec();
        let mut used = [0; 3];
        let mut offset = 0;
        let mut fields = Vec::new();
        let first = self.pool[ix(words.start)..].first().copied();
        // Reading a field a second time would keep the cell from being freed,
        // and a list in it from changing in place.
        let known = self
            .open
            .iter()
            .find(|o| form == Form::Cell && Some(o.0) == first);
        let known = known.map(|o| o.1);
        let start = id(self.pool.len());
        for &field in self.p.fields(ctor) {
            let layout = self.types.layout(field);
            let kinds = self.types.kinds(layout).to_vec();
            for kind in kinds {
                let word = match form {
                    Form::Cell => match known {
                        Some(at) => self.pool[ix(at + offset)],
                        None => (self.ssa).push(kind, Inst::Load(first.unwrap(), 16 + 8 * offset)),
                    },
                    Form::Product(_) => self.pool[ix(words.start + offset)],
                    _ => {
                        let n = &mut used[kind as usize];
                        *n += 1;
                        self.pool[ix(words.start) + slot(&all, kind, *n - 1).unwrap()]
                    }
                };
                offset += 1;
                self.pool.push(word);
            }
        }
        if form == Form::Cell && known.is_none() && offset != 0 {
            self.open.push((first.unwrap(), start));
        }
        let mut at = (start, at);
        for &field in self.p.fields(ctor) {
            let layout = self.types.layout(field);
            let len = id(self.types.kinds(layout).len());
            let v = self.value_of(field, Run { start: at.0, len });
            at.0 += len;
            fields.push((v, field));
        }
        let at = at.1;
        let fields = self.save_vals(&fields);
        self.edge(at, ctor, fields);
    }

    // Calls.

    fn call(&mut self, f: FnId, args: barb::Range, base: usize, dest: Dest) {
        let p = self.p;
        let fact = self.info.facts[f.index()];
        if fact.pair.is_some() && self.stack.contains(&f) {
            // It started on its last round.
            return self.give((Val::Never, p.function(f).result), dest);
        }
        if self.is_top(f) {
            let v = self.once(f);
            return self.give(v, dest);
        }
        if self.expands(f) {
            self.spent += fact.size;
            let start = self.locals.len();
            let mut inputs = Vec::new();
            for (i, a) in p.atoms(args).iter().enumerate() {
                let v = self.locals[base + a.0.index()];
                inputs.push(
                    if i < 32 && fact.lazy >> i & 1 != 0 || matches!(v.0, Val::Top(_)) {
                        v
                    } else {
                        let v = self.local(*a, base);
                        self.settle(v)
                    },
                );
            }
            debug_assert_eq!(start, self.locals.len());
            self.locals.extend(inputs);
            self.skip(f, start);
            self.stack.push(f);
            let body = p.function(f).body().expect("only bodies expand");
            self.body(body, start, dest);
            self.stack.pop();
            self.locals.truncate(start);
            return;
        }
        let words = self.arguments(f, args, base);
        let run = self.ssa.run(&words);
        if matches!(dest, Dest::Tail) {
            let end = if f == self.stack[0] {
                End::Again(run)
            } else {
                End::Tail(self.target(f), run)
            };
            return self.ssa.end(end);
        }
        let target = self.target(f);
        let ty = p.function(f).result;
        let layout = self.types.layout(ty);
        let kinds = self.types.kinds(layout).to_vec();
        let call = Inst::Call(target, run, id(kinds.len()));
        let mut first = self.ssa.push_many(&kinds, call);
        let v = self.unflatten(ty, &mut first);
        self.give((v, ty), dest);
    }

    // Go straight to the last round of a function that only counts down.
    fn skip(&mut self, f: FnId, base: usize) {
        if let Some((a, b)) = self.info.facts[f.index()].pair {
            let (a, b) = (base + usize::from(a), base + usize::from(b));
            let (x, y) = (self.locals[a], self.locals[b]);
            let left = self.nat(NatOp::Monus, x.0, y.0);
            let right = self.nat(NatOp::Monus, y.0, x.0);
            self.locals[a] = self.settle((left, x.1));
            self.locals[b] = self.settle((right, y.1));
        }
    }

    fn is_top(&self, f: FnId) -> bool {
        let fact = self.info.facts[f.index()];
        self.p.params(f).is_empty() && fact.deep && !fact.effect
    }

    // A top-level value. The first use computes it, and a cell keeps it.
    fn once(&mut self, f: FnId) -> Typed {
        let ty = self.p.function(f).result;
        let layout = self.types.layout(ty);
        let kinds = self.types.kinds(layout).to_vec();
        let kept = self.kept.get(&f).copied().unwrap_or_else(|| {
            let parts = vec![(0, Kind::Raw); kinds.len() + 1];
            let at = self.image.cell(0, &parts);
            self.kept.insert(f, at);
            at
        });
        let cell = self.ssa.num(kept);
        let done = self.ssa.push(Kind::Raw, Inst::Load(cell, 16));
        let none = self.ssa.num(0);
        let from = ix(self.ssa.current());
        let left = self.ssa.start(&[]);
        let target = self.target(f);
        let call = Inst::Call(target, Run::EMPTY, id(kinds.len()));
        let first = self.ssa.push_many(&kinds, call);
        let mut words = vec![cell];
        words.extend(first..first + id(kinds.len()));
        let run = self.ssa.run(&words);
        let routine = crate::ssa::Routine {
            address: crate::runtime::KEEP,
            takes: !1,
            pure: false,
        };
        self.ssa.push_many(&[], Inst::Host(routine, run, 0));
        let right = self.ssa.start(&[]);
        let to = self.ssa.start(&[]);
        for block in [left, right] {
            self.ssa.blocks[ix(block)].end = End::Jump(to, Run::EMPTY);
        }
        let cond = Cond {
            test: Test::Equal,
            class: Class::Word,
            a: done,
            b: none,
        };
        self.ssa.blocks[from].end = End::Branch(cond, left, right);
        let words: Vec<_> = (kinds.iter().zip(0..))
            .map(|(&kind, i)| self.ssa.push(kind, Inst::Load(cell, 24 + 8 * i)))
            .collect();
        let words = self.save(&words);
        (self.value_of(ty, words), ty)
    }

    pub(crate) fn arguments(&mut self, f: FnId, args: barb::Range, base: usize) -> Vec<u32> {
        let p = self.p;
        let mut words = Vec::new();
        for (&a, &ty) in p.atoms(args).iter().zip(p.params(f)) {
            let v = self.local(a, base).0;
            let run = self.flatten(v, ty);
            words.extend_from_slice(&self.pool[run.range()]);
        }
        words
    }

    fn expands(&self, f: FnId) -> bool {
        let fact = self.info.facts[f.index()];
        let root = self.info.facts[self.stack[0].index()];
        let once = self.callers[f.index()] == 1;
        !fact.loops
            && (fact.size <= SMALL || once && fact.size <= BUDGET / 4)
            && self.spent + fact.size <= BUDGET
            && self.stack.len() < DEEPEST
            && !self.stack.contains(&f)
            // A cycle only opens up inside one of its own functions.
            && (!self.cyclic(f) || fact.cycle == root.cycle)
            && matches!(self.p.function(f).definition, Definition::Body(_))
    }

    // Whether another function in the same cycle calls it.
    fn cyclic(&self, f: FnId) -> bool {
        let cycle = self.info.facts[f.index()].cycle;
        self.info.members[ix(cycle)] > 1
    }

    // Words.

    pub(crate) fn words(&self, run: Run) -> &[u32] {
        &self.pool[run.range()]
    }

    pub(crate) fn length(&mut self, view: u32) -> u32 {
        let mask = self.ssa.num(0xffff_ffff);
        self.bin(crate::ssa::Bin::And, view, mask)
    }

    pub(crate) fn words_of(&mut self, words: &[u32]) -> Val {
        Val::Words(self.save(words))
    }

    pub(crate) fn change(&mut self, op: ListOp, list: Typed, at: Option<u32>, x: Typed) -> Val {
        let run = self.flatten(list.0, list.1);
        let mut args = self.pool[run.range()].to_vec();
        args.extend(at);
        let elem = self.types.element(x.1);
        let run = self.flatten(x.0, x.1);
        args.extend_from_slice(&self.pool[run.range()]);
        let run = self.ssa.run(&args);
        let elem = self.ssa.word(elem.0);
        let first = (self.ssa).push_many(&[Kind::Ptr, Kind::Raw], Inst::List(op, run, elem));
        self.words_of(&[first, first + 1])
    }

    pub(crate) fn flatten(&mut self, v: Val, ty: TypeId) -> Run {
        let mut ty = ty;
        loop {
            match self.types.layout(ty).form {
                Form::Same(_, field) => ty = field,
                Form::Bounded(_) => {
                    let w = self.low(v);
                    return self.save(&[w]);
                }
                Form::Nat => {
                    let w = self.nat_word(v);
                    return self.save(&[w]);
                }
                _ => break,
            }
        }
        match v {
            Val::Words(run) => run,
            Val::Con(ctor, fields) => {
                let mut parts = Vec::new();
                for i in fields.range() {
                    let (v, ty) = self.vals[i];
                    let run = self.flatten(v, ty);
                    let layout = self.types.layout(ty);
                    let kinds = self.types.kinds(layout);
                    parts.extend(
                        self.pool[run.range()]
                            .iter()
                            .copied()
                            .zip(kinds.iter().copied()),
                    );
                }
                self.assemble(ty, self.p.tag(ctor), &parts)
            }
            Val::Cond(cond, yes, no) => {
                let tag = self.choose(cond, self.p.tag(yes), self.p.tag(no));
                self.tagged(ty, tag, &[])
            }
            Val::Rest(buffer, view, n) => {
                let view = self.bin(crate::ssa::Bin::Drop, view, n);
                self.save(&[buffer, view])
            }
            Val::K(c) => {
                let words = self.fixed(self.consts[ix(c)], ty);
                let words: Vec<_> = words.into_iter().map(|w| self.ssa.num(w)).collect();
                self.save(&words)
            }
            Val::Never => {
                let layout = self.types.layout(ty);
                let words = vec![self.ssa.num(0); self.types.kinds(layout).len()];
                self.save(&words)
            }
            v => unreachable!("{v:?} is a number"),
        }
    }

    fn choose(&mut self, cond: Cond, yes: u32, no: u32) -> u32 {
        use crate::ssa::Bin::{Add, Mul};
        match (yes, no) {
            (1, 0) => self.ssa.push(Kind::Raw, Inst::Set(cond)),
            (0, 1) => {
                let test = cond.test.negate();
                self.ssa.push(Kind::Raw, Inst::Set(Cond { test, ..cond }))
            }
            _ => {
                let set = self.ssa.push(Kind::Raw, Inst::Set(cond));
                let step = self.ssa.num(u64::from(yes).wrapping_sub(no.into()));
                let first = self.ssa.num(no.into());
                let part = self.bin(Mul, set, step);
                self.bin(Add, part, first)
            }
        }
    }

    fn assemble(&mut self, ty: TypeId, tag: u32, parts: &[(u32, Kind)]) -> Run {
        match self.types.layout(ty).form {
            Form::Product(_) => {
                let words: Vec<_> = parts.iter().map(|p| p.0).collect();
                self.save(&words)
            }
            Form::Cell => {
                let cell = if parts.is_empty() {
                    let at = self.fixed_cell(ty, tag, &[]);
                    self.ssa.num(at)
                } else {
                    if parts.len() > 32 {
                        self.error = Some("a record has more than 32 words".into());
                        return self.save(&[0]);
                    }
                    let words: Vec<_> = parts.iter().map(|p| p.0).collect();
                    let run = self.ssa.run(&words);
                    self.ssa.push(Kind::Ptr, Inst::Cell(run, tag))
                };
                self.save(&[cell])
            }
            _ => {
                let tag = self.ssa.num(tag.into());
                self.tagged(ty, tag, parts)
            }
        }
    }

    // A tag and its fields. Slots that the constructor doesn't use still hold
    // something that is safe to retain and release.
    fn tagged(&mut self, ty: TypeId, tag: u32, parts: &[(u32, Kind)]) -> Run {
        let layout = self.types.layout(ty);
        let kinds = self.types.kinds(layout).to_vec();
        let mut words = vec![NONE; kinds.len()];
        words[0] = tag;
        let mut used = [0; 3];
        for &(w, kind) in parts {
            let n = &mut used[kind as usize];
            words[slot(&kinds, kind, *n).unwrap()] = w;
            *n += 1;
        }
        for (w, kind) in words.iter_mut().zip(kinds) {
            if *w == NONE {
                *w = self.ssa.num(if kind == Kind::Ptr { EMPTY } else { 0 });
            }
        }
        self.save(&words)
    }

    // Constants.

    fn fixed_cell(&mut self, ty: TypeId, tag: u32, fields: &[(u64, Kind)]) -> u64 {
        if !fields.is_empty() {
            return self.image.cell(tag, fields);
        }
        let key: (TypeId, &[u8]) = (ty, &[]);
        let known = self.data.entry(key).or_default();
        if known.is_empty() {
            known.resize(self.p.ctors(ty).len(), 0);
        }
        let at = &mut known[ix(tag)];
        if *at == 0 {
            *at = self.image.cell(tag, &[]);
        }
        *at
    }

    /// The words of a constant, whose parts are constants too.
    pub(crate) fn fixed(&mut self, c: Constant<'a>, ty: TypeId) -> Vec<u64> {
        let form = self.types.layout(ty).form;
        match c.view() {
            ConstantView::Natural(n) => {
                let limbs = n.to_biguint().to_u64_digits();
                vec![match limbs[..] {
                    [] => 0,
                    [n] if n < 1 << 63 => n,
                    _ => self.image.natural(&limbs),
                }]
            }
            ConstantView::Spine(list) if matches!(form, Form::List { .. }) => {
                let key = (ty, c.encoded());
                if let Some(words) = self.data.get(&key) {
                    return words.clone();
                }
                let words = self.fixed_list(list, form);
                self.data.insert(key, words.clone());
                words
            }
            ConstantView::Spine(list) => self.fixed_spine(list, ty),
            ConstantView::Constructor(view) => {
                let ctor = view.constructor();
                let fields = view.fields();
                if let Form::Bounded(_) = form {
                    return vec![self.fixed_number(fields[0])];
                }
                let parts = self.fixed_fields(&fields, ctor);
                self.fixed_parts(ty, self.p.tag(ctor), &parts)
            }
        }
    }

    fn fixed_number(&mut self, c: Constant<'a>) -> u64 {
        match c.view() {
            ConstantView::Natural(n) => n.try_u64().unwrap_or(0),
            ConstantView::Constructor(view) => self.fixed_number(view.fields()[0]),
            ConstantView::Spine(_) => unreachable!("a number"),
        }
    }

    fn fixed_fields(&mut self, fields: &[Constant<'a>], ctor: CtorId) -> Vec<(u64, Kind)> {
        let mut parts = Vec::new();
        for (&c, &ty) in fields.iter().zip(self.p.fields(ctor)) {
            let words = self.fixed(c, ty);
            let layout = self.types.layout(ty);
            parts.extend(
                words
                    .into_iter()
                    .zip(self.types.kinds(layout).iter().copied()),
            );
        }
        parts
    }

    fn fixed_parts(&mut self, ty: TypeId, tag: u32, parts: &[(u64, Kind)]) -> Vec<u64> {
        let layout = self.types.layout(ty);
        match layout.form {
            Form::Product(_) | Form::Same(..) => parts.iter().map(|p| p.0).collect(),
            Form::Cell => vec![self.fixed_cell(ty, tag, parts)],
            _ => {
                let kinds = self.types.kinds(layout);
                let empty = |k: &Kind| if *k == Kind::Ptr { EMPTY } else { 0 };
                let mut words: Vec<_> = kinds.iter().map(empty).collect();
                words[0] = tag.into();
                let mut used = [0; 3];
                for &(w, kind) in parts {
                    let n = &mut used[kind as usize];
                    words[slot(kinds, kind, *n).unwrap()] = w;
                    *n += 1;
                }
                words
            }
        }
    }

    fn fixed_list(&mut self, list: barb::SpineView<'a>, form: Form) -> Vec<u64> {
        let Form::List { element, .. } = form else {
            unreachable!("a list")
        };
        let elem = self.types.element(element);
        let mut bytes = Vec::new();
        let count = if elem.width() == 1
            && elem.words() == 1
            && let Some(text) = list.to_bytes()
        {
            bytes = text;
            bytes.len()
        } else {
            let elements = list.elements();
            for fields in &elements {
                let head = fields[0];
                for w in self.fixed(head, element) {
                    bytes.extend_from_slice(&w.to_le_bytes()[..elem.width() as usize]);
                }
            }
            elements.len()
        };
        if count == 0 {
            return vec![EMPTY, 0];
        }
        vec![self.image.list(elem, count as u64, &bytes), count as u64]
    }

    // A chain of cells, from its last element.
    fn fixed_spine(&mut self, list: barb::SpineView<'a>, ty: TypeId) -> Vec<u64> {
        let TypeShape::Spine {
            empty,
            push,
            recursive,
        } = type_shape(self.p, ty)
        else {
            unreachable!("a chain")
        };
        let mut next = self.fixed_parts(ty, self.p.tag(empty), &[]);
        for fields in list.elements().iter().rev() {
            let mut parts = Vec::new();
            let mut fields = fields.iter();
            for (i, &field) in self.p.fields(push).iter().enumerate() {
                if i == recursive {
                    parts.push((next[0], Kind::Ptr));
                    continue;
                }
                let words = self.fixed(*fields.next().unwrap(), field);
                let layout = self.types.layout(field);
                parts.extend(
                    words
                        .into_iter()
                        .zip(self.types.kinds(layout).iter().copied()),
                );
            }
            next = self.fixed_parts(ty, self.p.tag(push), &parts);
        }
        next
    }
}

fn count_calls(p: &Program, body: Body, callers: &mut [u32]) {
    for e in p.expressions(body) {
        match p.expr(e) {
            Expr::Call(f, _) => callers[f.index()] += 1,
            Expr::Match(_, arms) => {
                for arm in p.arms(arms) {
                    count_calls(p, arm.body, callers);
                }
            }
            _ => {}
        }
    }
}
