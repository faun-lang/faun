//! The least and the greatest value that a number can have.
use crate::check::{ERRORS, FAILED, NATS, NUMS, TRY, Ty, payload};
use crate::ssa::{Args, Bin, End, Host, Inst, RESULTS, Repr, Ssa, Val, narrow, wide};

pub(crate) type Results = [Range; RESULTS];

pub(crate) const FIELDS: usize = 128;

#[derive(Default)]
pub(crate) struct Contents {
    pub(crate) templates: Vec<Ty>,
    /// The most that each slot can hold, without its sign.
    pub(crate) most: Vec<u64>,
}

impl Contents {
    fn range(&self, i: usize) -> Option<Range> {
        Range::natural(*self.most.get(i)?)
    }

    pub(crate) fn field(&self, repr: Repr, i: usize) -> Option<Range> {
        self.range(self.slot(repr, i))
    }

    /// All applications of a generic record share its fields. Two
    /// unrelated fields can share a slot, which only widens their bound.
    pub(crate) fn slot(&self, repr: Repr, i: usize) -> usize {
        let t = repr.ty();
        let t = payload(t).unwrap_or(t);
        (wide(template(&self.templates, t)) * 17 + i) % FIELDS
    }
}

/// The declared type that `t` is an application of. Equal types can have several
/// numbers, but the same template.
pub(crate) fn template(templates: &[Ty], t: Ty) -> Ty {
    let app = wide((ERRORS - 1).wrapping_sub(t));
    templates.get(app).copied().unwrap_or(t)
}

/// Whether a test against `by` bounds the word `v` more than being an index does. The
/// comparison of a word with an integer has a sign, so it says less.
fn limits(f: &Ssa, all: &[Range], v: Val, by: Val) -> bool {
    let most = all[by.index()];
    f.repr[v.index()] == Repr::WORD
        && f.repr[by.index()].unborrowed() != Repr::INT
        && most.min >= 0
        && most.max < Range::INDEX.max
}

/// Bounds of an integer, which lie within `LIMIT`, or [`Range::ANY`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Range {
    pub min: i64,
    pub max: i64,
}

/// The bounds of a number in the blocks that only one arm of a test reaches. These
/// blocks are next to each other, and two such ranges are apart or one is in the other.
#[derive(Clone, Debug)]
pub struct Tested {
    pub v: Val,
    pub range: Range,
    pub blocks: std::ops::Range<u32>,
}

impl Ssa {
    /// Whether a test rules out that `v` is large in a block.
    pub(crate) fn small_in(&self, block: usize, v: Val) -> bool {
        let block = narrow(block);
        let reached = self.tested.partition_point(|t| t.blocks.start <= block);
        self.tested[..reached]
            .iter()
            .any(|t| t.v == v && block < t.blocks.end)
    }

    #[must_use]
    pub fn unreached(&self, block: usize) -> bool {
        block != 0 && matches!(self.incoming.get(block), Some(Incoming::None))
    }

    /// Whether a test on the way to this block proves that `a` is at least `b`.
    #[must_use]
    pub fn covers(&self, block: usize, mut a: Val, mut b: Val) -> bool {
        for (only, block) in self.path(block) {
            let params = || self.blocks[block].params();
            let places = [a, b].map(|x| params().position(|p| p == x));
            if let End::Jump(_, args) = self.blocks[only].end {
                // A loop can change the values that its first block takes.
                if places != [None; 2] && matches!(self.incoming[block], Incoming::Loop(_)) {
                    return false;
                }
                let passed = |x, at: Option<usize>| at.map_or(x, |at| self.args(args)[at]);
                (a, b) = (passed(a, places[0]), passed(b, places[1]));
            } else if let Some((op, x, y, yes, no)) = self.blocks[only].test(&self.code)
                && yes != no
                && self.tells(op, yes.index() == block, [x, y], [a, b])
            {
                return true;
            }
        }
        false
    }

    /// Whether the answer to a comparison of `x` and `y` means that `a` is at least `b`.
    fn tells(&self, op: Bin, yes: bool, [x, y]: [Val; 2], [a, b]: [Val; 2]) -> bool {
        let number = |v| match self.earlier(v) {
            Some(Inst::Num(word)) => Some(word),
            _ => None,
        };
        if x != a && y != a {
            return false;
        }
        let op = op.on_edge(yes, x != a);
        let other = if x == a { y } else { x };
        let least = match (op, number(other)) {
            (Bin::Ne, Some(0)) => 1,
            (Bin::Gt, Some(word)) => word.saturating_add(1),
            (Bin::Eq | Bin::Ge, Some(word)) => word,
            (Bin::Eq | Bin::Ge | Bin::Gt, None) => return other == b,
            _ => return false,
        };
        number(b).is_some_and(|b| (0..=least).contains(&b))
    }
}

impl Ssa {
    /// The answer to the test of a block, if the bounds of two numbers give it.
    fn decides(&self, all: &[Range], block: usize) -> Option<bool> {
        let (op, a, b, ..) = self.blocks[block].test(&self.code)?;
        let number = |v: Val| {
            let (repr, range) = (self.repr[v.index()], all[v.index()]);
            let number = repr == Repr::NUMERAL || repr.exact() || repr.wraps();
            (number && range.small() && range.min >= 0).then_some(range)
        };
        let (a, b) = (number(a)?, number(b)?);
        match op {
            Bin::Lt if a.max < b.min => Some(true),
            Bin::Lt if a.min >= b.max => Some(false),
            Bin::Ge if a.max < b.min => Some(false),
            Bin::Ge if a.min >= b.max => Some(true),
            _ => None,
        }
    }
}

/// The previous block on every path here, following only forward jumps.
/// At a join this is where the paths last agreed.
#[derive(Clone, Copy, Debug)]
pub enum Incoming {
    None,
    One(u32),
    Join(u32),
    Loop(u32),
}

impl Incoming {
    pub(crate) const fn parent(self) -> u32 {
        match self {
            Self::None => 0,
            Self::One(i) | Self::Loop(i) | Self::Join(i) => i,
        }
    }
}

impl Ssa {
    pub(crate) fn start_paths(&mut self) {
        self.incoming.clear();
        self.incoming.resize(self.blocks.len(), Incoming::None);
    }

    pub(crate) fn edge(&mut self, from: usize, to: usize) {
        Incoming::edge(&mut self.incoming, from, to);
    }

    pub(crate) fn path(&self, block: usize) -> impl Iterator<Item = (usize, usize)> + '_ {
        Incoming::path(&self.incoming, block)
    }
}

impl Incoming {
    /// Each parent has a smaller block number. Walk back from the later
    /// block until the paths meet.
    pub(crate) fn edge(edges: &mut [Self], from: usize, to: usize) {
        let old = edges[to];
        if from >= to {
            if let Self::One(first) = old {
                edges[to] = Self::Loop(first);
            }
        } else if matches!(old, Self::None) {
            edges[to] = Self::One(narrow(from));
        } else {
            let (mut a, mut b) = (old.parent(), narrow(from));
            while a != b {
                (a, b) = (a.min(b), edges[wide(a.max(b))].parent());
            }
            edges[to] = Self::Join(a);
        }
    }

    /// The edges taken on every path to this block.
    pub(crate) fn path(
        edges: &[Self],
        mut block: usize,
    ) -> impl Iterator<Item = (usize, usize)> + '_ {
        std::iter::from_fn(move || {
            while block != 0 {
                let to = block;
                let edge = edges[to];
                block = wide(edge.parent());
                if matches!(edge, Self::One(_) | Self::Loop(_)) {
                    return Some((block, to));
                }
            }
            None
        })
    }
}

/// The tests that lead to the block that `bound` has reached.
#[derive(Default)]
pub(crate) struct Tests {
    /// The bounds in use, by their place in `Ssa::tested`, and the wider ones
    /// that they replace.
    open: Vec<(usize, Range)>,
}

impl Tests {
    /// If the bounds decide a test, follow only the arm it takes.
    fn branch(f: &mut Ssa, all: &[Range], from: usize) {
        let End::Branch(_, yes, no) = f.blocks[from].end else {
            return;
        };
        if let Some(answer) = f.decides(all, from) {
            let to = if answer { yes } else { no };
            f.blocks[from].end = End::Jump(to, Args::default());
            f.edge(from, to.index());
        } else {
            f.edge(from, yes.index());
            f.edge(from, no.index());
        }
    }

    /// Go back to the wider bounds before a block, unless the test is at or before
    /// block `first`, which reaches it.
    fn close(&mut self, f: &mut Ssa, all: &mut [Range], block: usize, first: u32) {
        while let Some((i, range)) = self.open.pop_if(|t| f.tested[t.0].blocks.start > first) {
            f.tested[i].blocks.end = narrow(block);
            all[f.tested[i].v.index()] = range;
        }
    }

    /// Start a block with the bounds that the test before it gives.
    fn enter(&mut self, f: &mut Ssa, all: &mut [Range], block: usize) {
        let first = match f.incoming[block] {
            Incoming::One(first) => first,
            Incoming::Join(first) => return self.close(f, all, block, first),
            _ => return,
        };
        self.close(f, all, block, first);
        let Some((op, a, b, yes, no)) = f.blocks[wide(first)].test(&f.code) else {
            return;
        };
        let taken = yes.index() == block;
        let (v, by) = match op {
            _ if yes == no => return,
            Bin::Lt | Bin::Le if taken => (a, b),
            Bin::Ge | Bin::Gt if !taken => (a, b),
            Bin::Lt | Bin::Le | Bin::Ge | Bin::Gt => (b, a),
            Bin::Eq | Bin::Ne if taken == (op == Bin::Eq) => {
                for (v, by) in [(a, b), (b, a)] {
                    if f.repr[v.index()] == Repr::WORD && !limits(f, all, v, by) {
                        continue;
                    }
                    self.narrow(f, all, block, v, operand(f, all, by));
                }
                return;
            }
            _ => return,
        };
        // Below a small number an integer can still be large.
        let most = operand(f, all, by);
        let natural = f.repr[v.index()].unborrowed() == Repr::NAT;
        if most.small() && (natural || limits(f, all, v, by)) {
            let step = i64::from(matches!(op, Bin::Lt | Bin::Gt) == taken);
            self.narrow(f, all, block, v, Range::new(0, most.max.max(0) - step));
            // Inside a loop starting at zero, i < n also tells us n isn't zero.
            let least = all[v.index()].min;
            let bound = all[by.index()];
            if bound.min >= 0 && (0..=most.max).contains(&least) {
                self.narrow(f, all, block, by, Range::new(least + step, bound.max));
            }
        }
    }

    /// Use the bounds of `v` from a test at the start of this block on.
    fn narrow(&mut self, f: &mut Ssa, all: &mut [Range], block: usize, v: Val, range: Range) {
        let repr = f.repr[v.index()];
        if !(repr.number() || repr == Repr::WORD) || !range.small() {
            return;
        }
        let old = all[v.index()];
        let range = Range::new(range.min.max(old.min), range.max.min(old.max));
        if range == old || range.min > range.max {
            return;
        }
        self.open.push((f.tested.len(), old));
        all[v.index()] = range;
        f.tested.push(Tested {
            v,
            range,
            blocks: narrow(block)..0,
        });
        // No part of a natural sum is greater than it.
        let natural = |v: Val| f.repr[v.index()].unborrowed() == Repr::NAT;
        if natural(v)
            && let Some(Inst::Binary(op @ (Bin::Add | Bin::Mul), a, b)) = f.earlier(v)
        {
            let whole = |y: Val| match op {
                Bin::Add => natural(y) || operand(f, all, y).min >= 0,
                _ => all[y.index()].min > 0,
            };
            let parts = [(a, b), (b, a)].map(|(x, y)| natural(x) && whole(y));
            for (x, _) in [a, b].into_iter().zip(parts).filter(|p| p.1) {
                self.narrow(f, all, block, x, Range::new(0, range.max));
            }
        }
    }
}

/// Integers from `-LIMIT` to `LIMIT - 1` aren't pointers to large numbers.
const LIMIT: i64 = 1 << 61;

impl Range {
    /// Any number, which includes large ones and words with their top bits set.
    pub const ANY: Self = Self::new(i64::MIN, i64::MAX);
    /// A length or an index, which the address space limits.
    pub const INDEX: Self = Self::new(0, (1 << 48) - 1);
    /// A length. The program ends if it asks for a list of `2^40` items. Its space
    /// can have room for up to twice as many, which it can grow into.
    pub(crate) const LENGTH: Self = Self::new(0, 1 << 41);
    /// A number whose square is a length that the program asked for.
    pub(crate) const SIDE: Self = Self::new(0, (1 << 20) - 1);

    #[must_use]
    pub const fn new(min: i64, max: i64) -> Self {
        Self { min, max }
    }

    /// The most that a small number can be.
    pub(crate) const MOST: u64 = (LIMIT - 1).cast_unsigned();

    pub(crate) fn natural(most: u64) -> Option<Self> {
        (most <= Self::MOST).then(|| Self::new(0, most.cast_signed()))
    }

    /// An integer can also be as far below zero.
    pub(crate) fn signed(self, ty: Repr) -> Self {
        let min = if ty == Repr::INT { -self.max } else { 0 };
        Self::new(min, self.max)
    }

    /// The bounds that a type gives.
    #[must_use]
    pub const fn of(ty: Repr) -> Self {
        match ty {
            Repr::BOOL => Self::new(0, 1),
            Repr::U8 => Self::new(0, 0xff),
            Repr::U16 => Self::new(0, 0xffff),
            Repr::U32 => Self::new(0, 0xffff_ffff),
            Repr::NUMERAL => Self::new(-LIMIT, LIMIT - 1),
            _ => Self::ANY,
        }
    }

    /// Whether the bounds rule out a pointer to a large number.
    #[must_use]
    pub const fn small(self) -> bool {
        self.min >= -LIMIT && self.max < LIMIT
    }

    /// The most bits in a number, apart from its sign.
    #[must_use]
    pub const fn bits(self) -> u32 {
        64 - (self.min ^ self.min >> 63 | self.max ^ self.max >> 63).leading_zeros()
    }

    /// No number, which `join` ignores.
    const NONE: Self = Self::new(i64::MAX, i64::MIN);

    #[must_use]
    pub fn join(self, b: Self) -> Self {
        Self::new(self.min.min(b.min), self.max.max(b.max))
    }

    #[inline]
    fn corners(self, by: Self, f: impl Fn(i64, i64) -> i64) -> Self {
        let ends = |n| [f(self.min, n), f(self.max, n)];
        let [low, high] = [by.min, by.max].map(|n| {
            let [x, y] = ends(n);
            Self::new(x.min(y), x.max(y))
        });
        low.join(high)
    }

    /// The bounds of an exact result, which stops at zero if it's a natural.
    #[must_use]
    pub fn result(self, op: Bin, b: Self, natural: bool) -> Self {
        let least = if natural { 0 } else { i64::MIN };
        let [a, b] = [self, b].map(|x| Self::new(x.min.max(least), x.max.max(least)));
        let most = |x: Self| if x.min >= 0 { x.max } else { i64::MAX };
        let r = match op {
            Bin::Add => Self::new(a.min.saturating_add(b.min), a.max.saturating_add(b.max)),
            Bin::Sub => Self::new(a.min.saturating_sub(b.max), a.max.saturating_sub(b.min)),
            Bin::Mul => a.corners(b, i64::saturating_mul),
            Bin::Shl | Bin::Shr if b.min != b.max || !(0..61).contains(&b.min) => Self::ANY,
            Bin::Shl => a.corners(b, |x, n| x.saturating_mul(1 << n)),
            Bin::Shr if a.small() => a.corners(b, |x, n| x >> n),
            Bin::Div if a.small() && b.min > 0 => a.corners(b, i64::div_euclid),
            Bin::Div if a.small() => {
                let most = a.max.max(-a.min);
                Self::new(-most, most)
            }
            // A zero divisor leaves the dividend. Other remainders aren't negative.
            Bin::Rem if b.min > 0 => Self::new(0, most(a).min(b.max - 1)),
            Bin::Rem if a.min >= 0 => a.join(Self::new(0, 0)),
            Bin::And if a.min >= 0 || b.min >= 0 => Self::new(0, most(a).min(most(b))),
            Bin::Rem | Bin::And | Bin::Or | Bin::Xor if a.small() && b.small() => {
                // Bits that neither operand has stay clear.
                let end = 1 << a.join(b).bits();
                Self::new(if a.min.min(b.min) < 0 { -end } else { 0 }, end - 1)
            }
            Bin::To => a,
            Bin::Min => Self::new(a.min.min(b.min), a.max.min(b.max)),
            Bin::Max => Self::new(a.min.max(b.min), a.max.max(b.max)),
            _ => Self::ANY,
        };
        let r = Self::new(r.min.max(least), r.max.max(least));
        if r.small() { r } else { Self::ANY }
    }
}

/// The bounds of a constant. A word has no sign, and the bits of a double
/// aren't a number.
fn constant(n: i64, ty: Repr) -> Range {
    if ty == Repr::DOUBLE || n < 0 && ty == Repr::WORD {
        Range::ANY
    } else if n < 0 && !ty.exact() {
        Range::of(Repr::NUMERAL)
    } else {
        Range::new(n, n)
    }
}

/// Find the bounds of each value from the values before it. `results` has what
/// other functions return. Return the same for this function.
pub(crate) fn bound(
    f: &mut Ssa,
    id: usize,
    results: &[Results],
    globals: &mut Vec<Range>,
    stored: &Contents,
    forwarded: &mut Vec<(Val, Val)>,
    tests: &mut Tests,
) -> Results {
    let mut all = parameters(f);
    f.tested.clear();
    f.start_paths();
    for i in 0..f.blocks.len() {
        if f.unreached(i) {
            continue;
        }
        tests.enter(f, &mut all, i);
        follow(f, &mut all, i, results, globals, stored);
        let End::Jump(to, args) = f.blocks[i].end else {
            Tests::branch(f, &all, i);
            continue;
        };
        f.edge(i, to.index());
        if to.index() > i {
            let target = &f.blocks[to.index()];
            let passed = target.params().zip(f.args(args).iter().copied());
            if matches!(target.end, End::Return(_))
                && f.forwards(target)
                && let code = &f.code[f.blocks[i].range()]
                && let Some(call) = crate::ssa::returned_call(code, f.args(args))
                && matches!(code[call].1, Inst::Call(to, _) if to.index() == id)
            {
                forwarded.extend(passed);
            } else {
                passed.for_each(|(p, v)| pass(f, &mut all, p, v));
            }
        } else {
            // What follows looks at other blocks of the loop too.
            tests.close(f, &mut all, i + 1, narrow(to.index()));
            if repeated(f, &mut all, to.index(), i, args) {
                again(f, &mut all, to.index()..i + 1, globals, stored);
            }
        }
    }
    tests.close(f, &mut all, f.blocks.len(), 0);
    if f.constant {
        globals.push(contents(f));
    }
    f.ranges = all;
    returned(f)
}

/// Find the bounds of what block `i` computes.
fn follow(
    f: &mut Ssa,
    all: &mut [Range],
    i: usize,
    results: &[Results],
    globals: &[Range],
    stored: &Contents,
) {
    let code = &f.code[f.blocks[i].range()];
    let mut callee = None;
    for (j, &(v, inst)) in code.iter().enumerate() {
        if let Inst::Call(to, _) = inst {
            callee = results.get(to.index());
        } else if let Inst::Numeral(..) = inst {
            f.repr[v.index()] = f.repr[v.index()].borrowed();
        } else if let Inst::Host(Host::Array, args) = inst {
            size(f, all, i, &code[..j], f.args(args)[0]);
        }
        if let Some(range) = computed(f, all, v, inst, callee, globals, stored) {
            all[v.index()] = range;
        }
    }
}

/// The code of a loop came before the bounds of its variables. Use them in its
/// arithmetic.
#[cold]
fn again(
    f: &Ssa,
    all: &mut [Range],
    blocks: std::ops::Range<usize>,
    globals: &[Range],
    stored: &Contents,
) {
    for &(v, inst) in blocks.flat_map(|i| &f.code[f.blocks[i].range()]) {
        if matches!(inst, Inst::Binary(..))
            && let old = all[v.index()]
            && let Some(range) = computed(f, all, v, inst, None, globals, stored)
            && range.min >= old.min
            && range.max <= old.max
        {
            all[v.index()] = range;
        }
    }
}

fn returned(f: &Ssa) -> Results {
    let End::Return(args) = f.blocks.last().unwrap().end else {
        unreachable!("a function returns from its last block")
    };
    let mut results = [Range::ANY; RESULTS];
    for (slot, &v) in results.iter_mut().zip(f.args(args)) {
        let r = operand(f, &f.ranges, v);
        if r != Range::NONE {
            *slot = r;
        }
    }
    results
}

/// A constant made only of literals, records and lists can hold any of the
/// numbers written in it. This includes the fields of the list's items.
fn contents(f: &Ssa) -> Range {
    let mut range = Range::new(0, 0);
    for &(v, inst) in &f.code {
        match inst {
            Inst::Num(n) => range = range.join(constant(n, f.repr[v.index()])),
            Inst::Literal(..)
            | Inst::Record(_)
            | Inst::StoreBytes(..)
            | Inst::Store(..)
            | Inst::Host(Host::Array, _)
            | Inst::Effect(Host::Pin, _) => {}
            _ => return Range::ANY,
        }
    }
    for &n in &f.literals {
        range = range.join(Range::new(n, n));
    }
    if range.small() { range } else { Range::ANY }
}

/// The program ends if it asks for a list that memory can't hold. So a natural
/// `v` that is the size of a list is small if `code`, from the start of the block
/// to the list, computes it and does nothing else that others can see. The same
/// goes for `n` if the size is `n * n`.
fn size(f: &Ssa, all: &mut [Range], block: usize, code: &[(Val, Inst)], mut v: Val) {
    let mut range = Range::LENGTH;
    let large = |all: &[Range], v: Val| {
        f.repr[v.index()].unborrowed() == Repr::NAT && !all[v.index()].small()
    };
    for &(x, inst) in code.iter().rev() {
        if !large(all, v) {
            return;
        }
        match inst {
            Inst::Call(..) => return,
            Inst::Host(op, _) if op != Host::Array => return,
            _ if x == v => all[v.index()] = range,
            _ => continue,
        }
        match inst {
            Inst::Binary(Bin::Mul, a, b) if a == b && range == Range::LENGTH => {
                (v, range) = (a, Range::SIDE);
            }
            _ => return,
        }
    }
    if block == 0 && v.index() < f.arity() && large(all, v) {
        all[v.index()] = range;
    }
}

/// Widen the bounds of a parameter to include those of an argument.
fn pass(f: &Ssa, all: &mut [Range], p: Val, v: Val) {
    let range = if f.repr[p.index()].number() {
        operand(f, all, v)
    } else {
        all[v.index()]
    };
    all[p.index()] = all[p.index()].join(range);
}

/// A number that a loop only replaces with small ones is small. The jump back
/// from block `last` to the loop's `header` passes `args`. Return whether any
/// natural has new bounds.
fn repeated(f: &Ssa, all: &mut [Range], header: usize, last: usize, args: Args) -> bool {
    let Some(End::Jump(_, init)) = header.checked_sub(1).map(|i| f.blocks[i].end) else {
        return false;
    };
    let mut found = false;
    let passes = passes(f, all, header..last + 1, args, init);
    for ((p, &x), &first) in f.blocks[header]
        .params()
        .zip(f.args(args))
        .zip(f.args(init))
    {
        if f.repr[p.index()].number() && !all[p.index()].small() {
            let first = operand(f, all, first);
            let mut walk = (32, 0);
            if first.small()
                && let Some(next) = replaced(f, all, header..last + 1, p, x, &mut walk)
            {
                let mut range = first.join(next);
                let step = COUNT * walk.1.min(1);
                range.max = range.max.saturating_add(step);
                let natural = f.repr[p.index()] == Repr::NAT;
                let floor = if natural { 0 } else { i64::MIN };
                range.min = range.min.saturating_sub(step).max(floor);
                if range.small() {
                    (all[p.index()], found) = (range, found | natural);
                }
            }
        } else if let Some((counter, passes)) = passes
            && p != counter
            && f.repr[p.index()] == Repr::WORD
            && all[first.index()] == ZERO
            && let mut walk = (32, 0)
            && let Some(next) = replaced(f, all, header..last + 1, p, x, &mut walk)
            && walk.1 <= 1
            && next.max <= 0
        {
            // It can't get ahead of the counter.
            (all[p.index()], found) = (passes, true);
        }
    }
    found
}

const ZERO: Range = Range::new(0, 0);

/// The counter of a loop that goes up by 1 from 0 to a length, and its bounds.
fn passes(
    f: &Ssa,
    all: &[Range],
    blocks: std::ops::Range<usize>,
    args: Args,
    init: Args,
) -> Option<(Val, Range)> {
    let header = &f.blocks[blocks.start];
    let (Bin::Lt, p, by, yes, no) = header.test(&f.code)? else {
        return None;
    };
    let i = header.params().position(|x| x == p)?;
    let Inst::Binary(Bin::Add, from, step) = f.earlier(f.args(args)[i])? else {
        return None;
    };
    let counts = from == p
        && all[step.index()] == Range::new(1, 1)
        && all[f.args(init)[i].index()] == ZERO
        && blocks.contains(&yes.index())
        && !blocks.contains(&no.index())
        && limits(f, all, p, by);
    counts.then(|| (p, Range::new(0, all[by.index()].max)))
}

/// How far a loop can move a number that changes by less than 2^8 in each step. It
/// would take 2^49 steps to go further.
const COUNT: i64 = 1 << 57;

/// The bounds of the small numbers that `x` can be, if it's always `p`, one of those
/// or one step from them. `p` belongs to the loop of these `blocks`. Look at up to
/// `walk.0` jumps and steps, and add to `walk.1` how far the steps lead in one pass.
fn replaced(
    f: &Ssa,
    all: &[Range],
    blocks: std::ops::Range<usize>,
    p: Val,
    x: Val,
    walk: &mut (u32, i64),
) -> Option<Range> {
    if x == p {
        return Some(Range::NONE);
    }
    let word = f.repr[p.index()] == Repr::WORD;
    let range = if word {
        all[x.index()]
    } else {
        operand(f, all, x)
    };
    if range.small() {
        return Some(range);
    }
    if let Some(Inst::Binary(op @ (Bin::Add | Bin::Sub), a, b)) = f.earlier(x) {
        let near = |v: Val| operand(f, all, v).bits() <= 8;
        let (from, by) = match op {
            _ if near(b) => (a, b),
            Bin::Add if near(a) => (b, a),
            _ => return None,
        };
        let by = operand(f, all, by);
        // A word below zero would wrap around.
        if word && (op == Bin::Sub || by.min < 0) {
            return None;
        }
        walk.0 = walk.0.checked_sub(1)?;
        walk.1 += by.max.max(-by.min);
        return replaced(f, all, blocks, p, from, walk);
    }
    let params = |i: usize| f.blocks[i].params();
    let join = (blocks.start + 1..blocks.end).find(|&i| params(i).any(|v| v == x))?;
    let at = params(join).position(|v| v == x)?;
    let mut range = Range::NONE;
    for i in blocks.clone() {
        if let End::Jump(to, args) = f.blocks[i].end
            && to.index() == join
        {
            // A loop inside this one can change `x` in other ways.
            walk.0 = walk.0.checked_sub(1).filter(|_| i < join)?;
            range = range.join(replaced(f, all, blocks.clone(), p, f.args(args)[at], walk)?);
        }
    }
    Some(range)
}

/// A word without other bounds in exact arithmetic is a length or an index.
fn operand(f: &Ssa, all: &[Range], v: Val) -> Range {
    match all[v.index()] {
        Range::ANY if f.repr[v.index()] == Repr::WORD => Range::INDEX,
        range => range,
    }
}

/// The bounds of a result, unless only its type gives them.
#[expect(
    clippy::inline_always,
    reason = "`bound` calls this for each instruction"
)]
#[inline(always)]
fn computed(
    f: &Ssa,
    all: &[Range],
    v: Val,
    inst: Inst,
    callee: Option<&Results>,
    globals: &[Range],
    stored: &Contents,
) -> Option<Range> {
    let ty = *f.repr.get(v.index())?;
    let natural = ty == Repr::NAT;
    let wrapped = |a: Val| ty == Repr::WORD && f.repr[a.index()] == Repr::NAT;
    // Anything can write to a list or a record from elsewhere.
    let open = |x: Val| ty.exact() && all[x.index()] == Range::ANY;
    Some(match inst {
        Inst::Num(n) => constant(n, ty),
        Inst::Length(_) | Inst::Host(Host::ArgSize, _) => Range::LENGTH,
        Inst::Host(Host::ArgSide, _) => Range::SIDE,
        Inst::Global(slot) if ty.number() || ty.pointer() => *globals.get(usize::from(slot) - 1)?,
        Inst::Read(x, _, 0) | Inst::MoveItem(x, _)
            if open(x) && matches!(f.repr[x.index()].ty(), NATS | NUMS) =>
        {
            stored.range(FIELDS)?.signed(ty)
        }
        Inst::Read(x, _, i) if open(x) && f.repr[x.index()].packed() => {
            stored.field(f.repr[x.index()], i.into())?.signed(ty)
        }
        Inst::Field(x, i) if open(x) => stored.field(f.repr[x.index()], wide(i))?.signed(ty),
        Inst::Read(x, _, 1..) if !f.repr[x.index()].packed() => Range::of(ty),
        Inst::Field(x, _) | Inst::Read(x, _, _) if ty.number() || ty.pointer() => all[x.index()],
        Inst::Binary(Bin::To, a, _) if ty.number() || wrapped(a) => {
            all[a.index()].result(Bin::To, Range::ANY, natural || wrapped(a))
        }
        Inst::Binary(op, a, b) if ty.exact() => {
            operand(f, all, a).result(op, operand(f, all, b), natural)
        }
        // These give small results for any word.
        Inst::Binary(Bin::Shr, _, b) if ty == Repr::WORD => match all[b.index()].min {
            min @ 3..64 => Range::new(0, i64::MAX >> (min - 1)),
            _ => return None,
        },
        Inst::Binary(op @ (Bin::And | Bin::Rem), a, b) if ty.wraps() => {
            all[a.index()].result(op, all[b.index()], true)
        }
        Inst::Call(..) if ty.number() => callee?[0],
        Inst::Result(i) if ty.number() => callee?[wide(i)],
        _ => return None,
    })
}

/// Forward jumps supply the bounds of a parameter. A back edge comes
/// after every forward edge and rules out using those bounds. Either
/// kind of jump can pass an error in place of a pointer.
fn parameters(ssa: &mut Ssa) -> Vec<Range> {
    // The incoming arguments already have their bounds in the order passed.
    let mut ranges = std::mem::take(&mut ssa.ranges);
    ranges.extend(ssa.repr[ranges.len()..].iter().map(|&ty| Range::of(ty)));
    let mut again = true;
    while std::mem::take(&mut again) {
        for i in 0..ssa.blocks.len() {
            let End::Jump(to, args) = ssa.blocks[i].end else {
                continue;
            };
            for (p, x) in ssa.blocks[to.index()].params().zip(args.range()) {
                // Passing a number unchanged around a loop adds no possibilities.
                if p == ssa.operands[x] && !ssa.repr[p.index()].pointer() {
                    continue;
                }
                ranges[p.index()] = if to.index() > i {
                    Range::NONE
                } else {
                    Range::of(ssa.repr[p.index()])
                };
                let x = ssa.repr[ssa.operands[x].index()];
                let repr = ssa.repr[p.index()];
                if (x.can_fail() || x.ty() == FAILED) && repr.pointer() && !repr.can_fail() {
                    ssa.repr[p.index()] = Repr::of(TRY + repr.ty());
                    again |= to.index() <= i;
                }
            }
        }
    }
    ranges
}

#[cfg(test)]
fn apply(op: Bin, x: i64, y: i64) -> i128 {
    let (p, q) = (i128::from(x), i128::from(y));
    match op {
        Bin::Add => p + q,
        Bin::Sub => p - q,
        Bin::Mul => p * q,
        Bin::Div => p.checked_div_euclid(q).unwrap_or(0),
        Bin::Rem => p.checked_rem_euclid(q).unwrap_or(p),
        Bin::And => p & q,
        Bin::Or => p | q,
        Bin::Xor => p ^ q,
        Bin::Shl => p << y,
        Bin::Min => p.min(q),
        Bin::Max => p.max(q),
        _ => p >> y,
    }
}

#[test]
fn ranges_hold() {
    use Bin::{Add, And, Div, Max, Min, Mul, Or, Rem, Shl, Shr, Sub, Xor};
    let edges = [0, 1, 2, 7, 8, 200, 1 << 30, 1 << 48, 1 << 60, LIMIT];
    let mut points: Vec<i64> = edges.iter().flat_map(|x| [-x, (x - 1).max(0)]).collect();
    points.sort_unstable();
    points.dedup();
    let mut spans = Vec::new();
    for (i, &min) in points.iter().enumerate() {
        spans.extend(points[i..].iter().map(|&max| Range::new(min, max)));
    }
    let pairs = |a| spans.iter().map(move |&b| (a, b));
    let some = |r: Range| [r.min, r.max, r.min.midpoint(r.max), 0.clamp(r.min, r.max)];
    let mut known = 0;
    for (a, b) in spans.iter().flat_map(|&a| pairs(a)) {
        for op in [Add, Sub, Mul, Div, Rem, And, Or, Xor, Shl, Shr, Min, Max] {
            for natural in [true, false] {
                let r = a.result(op, b, natural);
                if natural && a.min.min(b.min) < 0 || r == Range::ANY {
                    continue;
                }
                known += 1;
                for (x, y) in some(a).into_iter().flat_map(|x| some(b).map(|y| (x, y))) {
                    let v = apply(op, x, y).max(if natural { 0 } else { i128::MIN });
                    let holds = (r.min.into()..=r.max.into()).contains(&v);
                    assert!(
                        holds,
                        "{x} {op:?} {y} is {v}, but {a:?} and {b:?} give {r:?}"
                    );
                }
            }
        }
    }
    assert!(known > 100_000);
}

/// For every forward graph on six blocks, compare the edges on the path
/// with the intersection of all ways to get there.
#[test]
fn shared_edges() {
    let bit = |from: usize, to: usize| 1u32 << (to * (to - 1) / 2 + from);
    let mut f = Ssa::default();
    for graph in 0..1u32 << 15 {
        f.incoming.clear();
        f.incoming.resize(6, Incoming::None);
        let mut common = [None; 6];
        common[0] = Some(0);
        for to in 1..6 {
            for from in 0..to {
                if let Some(prefix) = common[from]
                    && graph & bit(from, to) != 0
                {
                    f.edge(from, to);
                    let path = prefix | bit(from, to);
                    *common[to].get_or_insert(path) &= path;
                }
            }
            assert_eq!(f.unreached(to), common[to].is_none());
            let edges = f.path(to).fold(0, |mask, (a, b)| mask | bit(a, b));
            assert_eq!(edges, common[to].unwrap_or(0));
        }
    }
}

#[test]
fn return_after_a_strict_test() {
    let text = "small : Nat -> Nat
small(n) -> if n < 8 then n else small(n - 8)
main!(h) -> h.exit!(U8.wrap(small(h.args!().size())))";
    for (check, last) in [("n < 8", 7), ("n <= 8", 8), ("8 > n", 7)] {
        let program = crate::verify::build("main.fn", &text.replace("n < 8", check)).unwrap();
        let main = &program.functions[&0];
        let (v, _) = main
            .code
            .iter()
            .find(|(_, i)| matches!(i, Inst::Call(..)))
            .unwrap();
        assert_eq!(main.ranges[v.index()], Range::new(0, last), "{check}");
    }
}

#[test]
fn a_loop_body_knows_the_length_is_positive() {
    let text = "main!(h) -> h.exit!(U8.wrap(h.args!().fold(0, |sum, s| sum + s.size())))";
    let program = crate::verify::build("main.fn", text).unwrap();
    let f = &program.functions[&0];
    assert!(f.blocks.iter().any(|b| {
        matches!(b.test(&f.code), Some((Bin::Lt, _, n, yes, _)) if f.tested.iter().any(|t|
            t.v == n && t.range.min == 1 && wide(t.blocks.start) == yes.index()))
    }));
}
