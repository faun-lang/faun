//! List lengths, indices and natural items before inlining. A function can
//! have a bound on a parameter even when its callers pass different values.
use super::{Args, Bin, Body, End, Functions, Host, Inst, Repr, Val, narrow, wide};
use crate::check::{FAILED, KINDS, NATS, NUMS, payload};
use crate::range::{Contents, FIELDS, Incoming, Range};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Size {
    /// No source yet. A back edge can supply one later.
    Open,
    Known(u32),
    /// One constructor reaches every use. Its field values start here.
    Record(u32),
    /// A positive number that isn't greater.
    AtMost(u32),
    /// A number that isn't greater when present, without its sign.
    Most(u64),
    Unknown,
    /// A store at index -1 writes the length word.
    Header,
}
use Size::{AtMost, Header, Known, Most, Open, Record, Unknown};

/// The most that a number below 2^57 can reach in any number of steps that each add
/// less than 2^8. It would take 2^49 steps to get further.
const COUNT: u64 = (1 << 58) - 1;

/// The most that an index and a length can be.
const INDEX: Size = Most(Range::INDEX.max.cast_unsigned());
const LENGTH: Size = Most(Range::LENGTH.max.cast_unsigned());

impl Size {
    /// A number up to `n`. Only a `COUNT` has exactly that bound.
    const fn of(n: u64) -> Self {
        match n {
            COUNT => Most(COUNT + 1),
            0..=Range::MOST => Most(n),
            _ => Unknown,
        }
    }

    /// Any number of a type. Only small words have a bound.
    fn of_type(ty: Repr) -> Self {
        if ty.wraps() {
            Self::of(Range::of(ty).max.cast_unsigned())
        } else {
            Unknown
        }
    }

    /// Either of two numbers.
    const fn one(n: u64) -> Self {
        if n == COUNT { Most(n) } else { Self::of(n) }
    }

    /// Whether the sum is a step of a `COUNT`.
    fn steps(self, b: Self) -> bool {
        let most = self.most().max(b.most());
        self.most().min(b.most()) < 1 << 8 && (most < 1 << 57 || most == COUNT)
    }

    fn result(self, op: Bin, b: Self) -> Self {
        let least = self.most().min(b.most());
        let most = self.most().max(b.most());
        match (op, b) {
            (Bin::Rem, Known(n @ 1..) | AtMost(n)) => Self::one(self.most().min(u64::from(n) - 1)),
            (Bin::Div | Bin::Shr, _) if !self.small() => Unknown,
            (Bin::Div, Known(n @ 2..)) => Self::of(self.most() / u64::from(n)),
            (Bin::Shr, Known(n @ 1..64)) => Self::of(self.most() >> n),
            (Bin::Div | Bin::Shr | Bin::Rem, _) => Self::one(self.most()),
            (Bin::And, _) => Self::one(least),
            (Bin::Max, _) => Self::one(most),
            // Bits that neither operand has stay clear.
            (Bin::Xor | Bin::Or, _) => Self::of(u64::MAX.unbounded_shr(most.leading_zeros())),
            (Bin::Mul, _) => Self::of(self.most().saturating_mul(b.most())),
            _ if most == COUNT && self.steps(b) => Most(COUNT),
            _ => Self::of(self.most().saturating_add(b.most())),
        }
    }

    /// The most that a number can be, without its sign.
    pub(super) fn most(self) -> u64 {
        match self {
            Known(n) | AtMost(n) => n.into(),
            Most(n) => n,
            Header => 1,
            _ => u64::MAX,
        }
    }

    pub(super) fn small(self) -> bool {
        self.most() <= Range::MOST
    }

    pub(super) fn below(self, n: i64) -> bool {
        self != Header && self.small() && self.most().cast_signed() < n
    }

    #[inline]
    fn join(&mut self, source: Self) -> bool {
        if *self == source || source == Open {
            return false;
        }
        let next = match (*self, source) {
            (Open, size) => size,
            (Known(a @ 1..) | AtMost(a), Known(b @ 1..) | AtMost(b)) => AtMost(a.max(b)),
            (Unknown, _) => Unknown,
            (a, b) if a.small() && b.small() => Most(a.most().max(b.most())),
            _ => Unknown,
        };
        let changed = next != *self;
        *self = next;
        changed
    }

    fn combine(self, other: Self, op: impl FnOnce(u32, u32) -> Option<u32>) -> Self {
        match (self, other) {
            (Known(a), Known(b)) => op(a, b).map_or(Unknown, Known),
            (Open, _) | (_, Open) => Open,
            _ => Unknown,
        }
    }
}

enum Source {
    Value(Val),
    Add(Val, Val),
    Next(Val),
    Width(Bin, Val, Val),
    Length(Val),
    Limit(Val),
    Sub(Val, Val),
    Min(Val, Val, bool),
    Slice(Val, Val, Val),
}

impl Source {
    fn length(host: Host, args: &[Val], base: usize) -> Option<Self> {
        let arg = |i: usize| args[i] + base;
        Some(match host {
            Host::Array | Host::RepeatWord => Self::Value(arg(args.len() - 1)),
            Host::Private | Host::Swap | Host::SetWord | Host::Reverse | Host::Rotate => {
                Self::Value(arg(0))
            }
            Host::Concat | Host::Grow => Self::Add(arg(0), arg(1)),
            Host::ConcatPart => Self::Add(arg(0), arg(3)),
            Host::Append => Self::Next(arg(0)),
            Host::Prefix => Self::Value(arg(1)),
            Host::Sublist => Self::Slice(arg(0), arg(1), arg(2)),
            _ => return None,
        })
    }

    fn size(&self, sizes: &[Size]) -> Size {
        let get = |x: Val| sizes[x.index()];
        let min = |a: u32, b| Some(a.min(b));
        match *self {
            Self::Value(x) => get(x),
            Self::Length(x) => match get(x) {
                Unknown | Header => LENGTH,
                n => n,
            },
            Self::Limit(x) => match get(x) {
                Open => Open,
                a if a.small() => Most(a.most()),
                _ => Unknown,
            },
            Self::Width(op, a, b) => match (get(a), get(b)) {
                (Open, _) | (_, Open) => Open,
                (a, b) => a.result(op, b),
            },
            Self::Add(a, b) => get(a).combine(get(b), u32::checked_add),
            Self::Next(x) => get(x).combine(Known(1), u32::checked_add),
            Self::Sub(a, b) => get(a).combine(get(b), u32::checked_sub),
            Self::Min(a, b, strict) => {
                match get(a).combine(get(b), |x, y| min(x, y.saturating_sub(u32::from(strict)))) {
                    Unknown => Size::one(
                        get(a)
                            .most()
                            .min(get(b).most().saturating_sub(u64::from(strict))),
                    ),
                    size => size,
                }
            }
            Self::Slice(x, from, n) => get(x)
                .combine(get(from), |a, b| Some(a.saturating_sub(b)))
                .combine(get(n), min),
        }
    }
}

#[derive(Default)]
struct Lengths {
    contents: Contents,
    incoming: Vec<Incoming>,
    here: usize,
    compared: u64,
    /// The kind of each list of records that code changes, and a number that the new
    /// one is at most.
    stores: Vec<(usize, Val)>,
    /// The kinds with a field that code reads as an integer, which can have a sign.
    signed: u128,
    sizes: Vec<Size>,
    fields: Vec<(u32, Val)>,
    sources: Vec<(Val, Source)>,
    rewrites: Vec<(usize, Val)>,
}

impl Lengths {
    /// The slot before the last joins all writes to lists of naturals. This also
    /// covers aliases through records, nested lists and recursive calls.
    const fn items(&self) -> Val {
        Val::new(self.sizes.len() - 2)
    }

    fn field(&self, repr: Repr, i: usize) -> Val {
        Val::new(self.items().index() - FIELDS + self.contents.slot(repr, i))
    }

    /// Records and numbers can share a slot in different variants.
    fn nested(&self, repr: Repr, i: usize) -> Val {
        Val::new(self.field(repr, i).index() - FIELDS)
    }

    /// Bound the cost of very long call chains. Only a fixed point is safe.
    fn solve(&mut self) -> bool {
        for round in 0..32 {
            let mut changed = false;
            self.sources.retain(|(v, source)| {
                let mut size = source.size(&self.sizes);
                let steps = matches!(*source, Source::Width(Bin::Add, a, b)
                    if self.sizes[a.index()].steps(self.sizes[b.index()]));
                let old = &mut self.sizes[v.index()];
                // Don't count all the way up on a growing recurrence.
                if let Source::Width(Bin::Mul | Bin::Add, ..) = source
                    && round > 1
                    && old.most() < size.most()
                {
                    size = if steps { Most(COUNT) } else { Unknown };
                }
                changed |= old.join(size);
                *old != Unknown
            });
            if !changed {
                return true;
            }
        }
        false
    }

    /// Only successful jumps supply a number. As in exact arithmetic, a
    /// word in place of a natural must be a length or an index.
    fn natural(&mut self, target: Val, source: Val, ty: Repr) {
        if ty == Repr::WORD {
            self.sizes[target.index()].join(INDEX);
        } else if ty.ty() != FAILED {
            self.sources.push((target, Source::Value(source)));
        }
    }

    /// A jump and a call both pass the bounds from the arm they're in.
    fn argument(&mut self, f: Body<'_>, base: usize, p: Val, x: Val) {
        let ty = f.repr[x.index()];
        if ty == Repr::NAT
            && let Some((strict, limit)) = self.upper(f, x, |_| true)
        {
            self.sources
                .push((p, Source::Min(x + base, limit + base, strict)));
        } else {
            self.natural(p, x + base, ty);
        }
    }

    fn define(&mut self, f: Body<'_>, base: usize, at: usize) {
        let (v, inst) = f.code[at];
        let ty = f.repr[v.index()];
        if let Inst::Read(list, ..) = inst
            && ty.unborrowed() == Repr::INT
            && let Some(kind) = f.repr[list.index()].kind()
        {
            self.signed |= 1 << kind;
        }
        let source = match inst {
            Inst::Record(args) if !args.is_empty() => return self.record(f, base, v, args),
            Inst::Field(r, i) if ty.is_record() => {
                Some(Source::Value(self.nested(f.repr[r.index()], wide(i))))
            }
            Inst::Field(r, i) if ty.exact() => {
                Some(Source::Value(self.field(f.repr[r.index()], wide(i))))
            }
            Inst::Read(r, _, i) if ty.exact() && f.repr[r.index()].packed() => {
                Some(Source::Value(self.field(f.repr[r.index()], usize::from(i))))
            }
            Inst::Length(x) => Some(Source::Length(x + base)),
            Inst::Read(x, _, 0) | Inst::MoveItem(x, _)
                if ty.exact() && matches!(f.repr[x.index()].ty(), NATS | NUMS) =>
            {
                Some(Source::Value(self.items()))
            }
            Inst::Binary(op, a, b) => self.binary(f, base, at, op, a, b),
            Inst::Host(host, args) => Source::length(host, f.args(args), base),
            _ => None,
        };
        if let Some(source) = source {
            self.sources.push((v + base, source));
        } else {
            self.sizes[base + v.index()] = match inst {
                Inst::Binary(Bin::To, x, _) if ty.exact() => Size::of_type(f.repr[x.index()]),
                _ => self.initial(base, ty, inst),
            };
        }
    }

    fn binary(
        &self,
        f: Body<'_>,
        base: usize,
        at: usize,
        op: Bin,
        a: Val,
        b: Val,
    ) -> Option<Source> {
        let ty = f.repr[f.code[at].0.index()];
        match (op, ty, f.repr[a.index()]) {
            (Bin::Sub, Repr::NAT, _) | (Bin::Div | Bin::Shr, Repr::INT, _) => {
                Some(Source::Limit(self.operand(f, base, a)))
            }
            (Bin::Div | Bin::Rem | Bin::Shr, Repr::NAT, _) => {
                Some(Source::Width(op, self.operand(f, base, a), b + base))
            }
            (Bin::Mul | Bin::Add | Bin::Xor | Bin::Or | Bin::Max, Repr::NAT, _)
            | (Bin::And, Repr::WORD, _) => Some(self.width(f, base, op, a, b)),
            (Bin::To, Repr::NAT, Repr::WORD)
            | (Bin::To, Repr::WORD, Repr::NAT)
            | (Bin::To, Repr::INT, Repr::NAT | Repr::INT | Repr::NUMERAL) => {
                Some(Source::Value(a + base))
            }
            (Bin::Min, Repr::NAT, _) => Some(Source::Min(
                self.operand(f, base, a),
                self.operand(f, base, b),
                false,
            )),
            (Bin::Rem, Repr::WORD, _) => Some(Source::Width(op, a + base, b + base)),
            (Bin::Sub, Repr::WORD, _) => Some(Source::Sub(a + base, b + base)),
            (Bin::Min, Repr::WORD, _) => Some(Source::Min(a + base, b + base, false)),
            // The bound leaves out the sign.
            (Bin::Add | Bin::Sub | Bin::Mul | Bin::Rem | Bin::Min | Bin::Max, Repr::INT, _) => {
                let op = match op {
                    Bin::Mul => op,
                    Bin::Add | Bin::Sub => Bin::Add,
                    _ => Bin::Max,
                };
                let [a, b] = [a, b].map(|v| self.operand(f, base, v));
                Some(Source::Width(op, a, b))
            }
            _ => None,
        }
    }

    /// An upper bound for a natural at this use, and whether it's strict.
    fn upper(&self, f: Body<'_>, x: Val, accept: impl Fn(Val) -> bool) -> Option<(bool, Val)> {
        if self.compared & x.bit() == 0 {
            return None;
        }
        Incoming::path(&self.incoming, self.here).find_map(|(from, to)| {
            let (op, a, b, yes, no) = f.blocks[from].test(f.code)?;
            if yes == no || a != x && b != x {
                return None;
            }
            let by = if a == x { b } else { a };
            let op = op.on_edge(yes.index() == to).swap_if(a != x);
            (matches!(op, Bin::Lt | Bin::Le | Bin::Eq) && accept(by)).then_some((op == Bin::Lt, by))
        })
    }

    /// Under i < limit, i + 1 can reach limit but can't pass it.
    fn width(&self, f: Body<'_>, base: usize, op: Bin, a: Val, b: Val) -> Source {
        if matches!(op, Bin::Add | Bin::Mul)
            && f.repr[a.index()] == Repr::NAT
            && let Some((strict, limit)) = self.upper(f, a, |_| true)
        {
            if strict && op == Bin::Add && self.sizes[base + b.index()] == Known(1) {
                return Source::Limit(limit + base);
            }
            return Source::Width(op, limit + base, b + base);
        }
        let [a, b] = [a, b].map(|v| match op {
            Bin::And => v + base,
            _ => self.operand(f, base, v),
        });
        Source::Width(op, a, b)
    }

    /// An operand of exact arithmetic. A word there is a length or an index.
    fn operand(&self, f: Body<'_>, base: usize, v: Val) -> Val {
        if f.repr[v.index()] == Repr::WORD {
            Val::new(self.sizes.len() - 1)
        } else {
            v + base
        }
    }

    fn initial(&mut self, base: usize, ty: Repr, inst: Inst) -> Size {
        match inst {
            Inst::Num(-1) if ty != Repr::WORD => Header,
            Inst::Num(n @ ..0) if ty == Repr::INT || ty == Repr::NUMERAL => {
                Size::of(n.unsigned_abs())
            }
            Inst::Host(Host::ArgSize, _) => LENGTH,
            Inst::Host(Host::ArgSide, _) => Most(Range::SIDE.max.cast_unsigned()),
            Inst::Binary(Bin::Shr, _, b) if ty == Repr::WORD => {
                match self.sizes[base + b.index()] {
                    Known(n @ 3..64) => Most(u64::MAX >> n),
                    _ => Unknown,
                }
            }
            Inst::Num(n)
                if ty.exact() || matches!(ty, Repr::NUMERAL | Repr::WORD | Repr::MISSING) =>
            {
                u32::try_from(n).map_or(Unknown, Known)
            }
            Inst::Literal(start, end) => Known(end - start),
            Inst::Store(x, index, ..) if self.sizes[base + index.index()] == Header => {
                self.sizes[base + x.index()] = Unknown;
                Unknown
            }
            _ => Size::of_type(ty),
        }
    }

    /// A record can reach a read through a list, a recursive call or
    /// another record. Include all its constructors in the same proof.
    fn record(&mut self, f: Body<'_>, base: usize, v: Val, args: Args) {
        self.sizes[base + v.index()] = Record(narrow(self.fields.len()));
        for (i, &x) in f.args(args).iter().enumerate() {
            self.fields.push((narrow(i), x + base));
            let ty = f.repr[x.index()];
            if ty.is_record() {
                let target = self.nested(f.repr[v.index()], i);
                self.sources.push((target, Source::Value(x + base)));
            } else if matches!(ty, Repr::NUMERAL | Repr::WORD) || ty.number() {
                self.natural(self.field(f.repr[v.index()], i), x + base, ty);
            }
        }
    }

    /// Note what code stores in lists of records that are only numbers. Let a copy
    /// keep its source's layout. Other producers need a whole word.
    fn layout(&mut self, f: Body<'_>, base: usize, list: Repr, op: Inst) {
        let Some(kind) = list.kind() else { return };
        let mut most = Val::new(self.sizes.len() - 1);
        match op {
            Inst::Host(host, _) if copies(host) => return,
            Inst::Literal(start, end) if start == end => return,
            Inst::Store(_, _, x, i) | Inst::Replace(_, _, x, i) => {
                let ty = f.repr[x.index()].unborrowed();
                if matches!(ty, Repr::BOOL | Repr::MISSING) {
                    return;
                }
                if ty.wraps() || ty.exact() || ty == Repr::NUMERAL {
                    most = x + base;
                }
                // The old number can be large unless every number that this joins is small.
                if let Inst::Replace(..) = op {
                    self.stores.push((kind, self.field(list, i.into())));
                }
            }
            _ => {}
        }
        self.stores.push((kind, most));
    }

    /// Every list with the same kind of records has to agree, across calls and joins.
    fn widths(&self) -> Vec<u8> {
        let mut bits = vec![1; KINDS];
        for &(kind, x) in &self.stores {
            bits[kind] = bits[kind].max(self.sizes[x.index()].most().bit_width());
        }
        bits.iter()
            .enumerate()
            .map(|(kind, n)| {
                (n + u32::from(self.signed >> kind & 1 != 0))
                    .div_ceil(8)
                    .next_power_of_two()
                    .min(8)
                    .to_le_bytes()[0]
            })
            .collect()
    }

    /// A store runs only if its index fits. In `if x <= i then xs.set(i, x)`,
    /// `x` must therefore fit too.
    fn at_most_index(&self, f: Body<'_>, index: Val, x: Val) -> bool {
        x == index || self.upper(f, x, |bound| bound == index).is_some()
    }

    fn write(&mut self, f: Body<'_>, base: usize, code: usize, at: usize) {
        let (v, inst) = f.code[at];
        let list = match inst {
            Inst::Store(x, ..) | Inst::Replace(x, ..) => f.repr[x.index()],
            Inst::Literal(..) | Inst::Host(..) => f.repr[v.index()],
            _ => return,
        };
        let kind = list.ty();
        self.layout(f, base, list, inst);
        if !list.packed() && !matches!(payload(kind).unwrap_or(kind), NATS | NUMS) {
            return;
        }
        match inst {
            Inst::Store(_, _, _, i) | Inst::Replace(_, _, _, i)
                if list.pointers() >> i & 1 != 0 => {}
            Inst::Store(_, index, x, i) | Inst::Replace(_, index, x, i) => {
                let target = if list.packed() {
                    self.field(list, usize::from(i))
                } else {
                    self.items()
                };
                let ty = f.repr[x.index()];
                if matches!(inst, Inst::Replace(..)) && (list.packed() || kind == NATS) {
                    self.rewrites.push((code + at, target));
                    if ty == Repr::NAT && self.at_most_index(f, index, x) {
                        self.sizes[target.index()].join(INDEX);
                        return;
                    }
                }
                self.natural(target, x + base, ty);
            }
            Inst::Literal(a, b) if a == b => {}
            Inst::Host(host, _) if copies(host) => {}
            _ if list.packed() => {
                for i in 0..list.stride() / 8 {
                    let target = self.field(list, usize::from(i));
                    self.sizes[target.index()] = Unknown;
                }
            }
            _ => self.items_from(f, base, inst),
        }
    }

    fn items_from(&mut self, f: Body<'_>, base: usize, inst: Inst) {
        let target = self.items();
        let slot = &mut self.sizes[target.index()];
        let x = match inst {
            Inst::Host(Host::SetWord, args) => f.args(args)[2],
            Inst::Host(Host::RepeatWord, args) => f.args(args)[0],
            Inst::Literal(start, end) => {
                for &n in &f.literals[wide(start)..wide(end)] {
                    slot.join(Size::of(n.unsigned_abs()));
                }
                return;
            }
            _ => {
                *slot = Unknown;
                return;
            }
        };
        self.natural(target, x + base, f.repr[x.index()]);
    }

    fn code(&mut self, fs: &Functions, f: Body<'_>, base: usize, code: usize) {
        let mut callee = 0;
        for i in f.blocks[self.here].range() {
            let (v, inst) = f.code[i];
            if let Inst::Call(to, args) = inst {
                callee = to.index();
                let to = wide(fs.table[callee].body);
                let target = Val::new(fs.all.start(to)[0]);
                for (j, &x) in f.args(args).iter().enumerate() {
                    if fs.all.all.repr[target.index() + j].exact() {
                        self.argument(f, base, target + j, x);
                    } else {
                        self.sources.push((target + j, Source::Value(x + base)));
                    }
                }
            }
            self.write(f, base, code, i);
            if v == Val::NONE {
                continue;
            }
            match inst {
                Inst::Global(n) => {
                    let id = fs.constants[usize::from(n) - 1];
                    self.sources.push((v + base, fs.result(id, 0)));
                }
                Inst::Call(..) => self.sources.push((v + base, fs.result(callee, 0))),
                Inst::Result(j) => self.sources.push((v + base, fs.result(callee, wide(j)))),
                _ => {
                    if let Inst::Length(x) = inst {
                        self.rewrites.push((code + i, x + base));
                    }
                    self.define(f, base, i);
                }
            }
        }
    }

    fn jump(&mut self, f: Body<'_>, base: usize, to: usize, args: Args) {
        for (p, &x) in f.blocks[to].params().zip(f.args(args)) {
            if f.repr[p.index()].number() {
                self.argument(f, base, p + base, x);
            } else if f.repr[p.index()].pointer() {
                self.sources.push((p + base, Source::Value(x + base)));
            } else {
                self.sizes[base + p.index()] = Size::of_type(f.repr[p.index()]);
            }
        }
    }

    fn function(&mut self, fs: &Functions, id: usize, body: usize) {
        let f = fs.all.get(body);
        let [base, _, code, ..] = fs.all.start(body);
        if id == 0 || fs.table[id].constant {
            self.sizes[base..base + f.arity()].fill(Unknown);
        }
        self.compared = 0;
        self.incoming.clear();
        self.incoming.resize(f.blocks.len(), Incoming::None);
        let mut skip = 0;
        for (index, block) in f.blocks.iter().enumerate() {
            self.here = index;
            self.code(fs, f, base, code);
            let mut end = block.end;
            end.each_target(|to| Incoming::edge(&mut self.incoming, index, to.index()));
            match end {
                End::Jump(to, args) if index >= skip => {
                    self.jump(f, base, to.index(), args);
                }
                End::Branch(..) => {
                    if let Some((_, a, b, ..)) = block.test(f.code) {
                        self.compared |= a.bit() | b.bit();
                    }
                    if let Some((p, a, b)) = minimum(f, index) {
                        let (a, b) = (a + base, b + base);
                        let least = if f.repr[p.index()] == Repr::INT {
                            Source::Width(Bin::Max, a, b)
                        } else {
                            Source::Min(a, b, false)
                        };
                        self.sources.push((p + base, least));
                        skip = index + 3;
                    }
                }
                End::Return(_) | End::Jump(..) => {}
            }
        }
    }
}

impl Body<'_> {
    /// Whether the result `x` is at least as large as the operands, except for a
    /// constant factor.
    fn grows(self, x: Val, op: Bin, a: Val, b: Val) -> bool {
        let factor = |v: Val| {
            let is = |c: &&(Val, Inst)| c.0 == v && matches!(c.1, Inst::Num(1..));
            self.code.iter().any(|c| is(&c))
        };
        match (op, self.repr[x.index()]) {
            (Bin::To, Repr::WORD) | (Bin::Add | Bin::Max, Repr::NAT) => true,
            (Bin::Mul, Repr::NAT) => a == b || factor(a) || factor(b),
            _ => false,
        }
    }
}

/// Whether only the code after an instruction can see what it does.
const fn quiet(inst: Inst) -> bool {
    matches!(
        inst,
        Inst::Num(_)
            | Inst::Numeral(..)
            | Inst::Literal(..)
            | Inst::Binary(..)
            | Inst::Record(_)
            | Inst::Field(..)
            | Inst::Result(_)
            | Inst::Store(..)
            | Inst::Host(Host::Array | Host::ArgNat, _)
    )
}

// Each item of the result already belonged to a list or comes from an
// explicit store. A new routine that can supply its own items needs a bound.
pub(super) const fn copies(host: Host) -> bool {
    matches!(
        host,
        Host::Array
            | Host::Append
            | Host::Cons
            | Host::Concat
            | Host::ConcatPart
            | Host::Reverse
            | Host::Rotate
            | Host::Swap
            | Host::Prefix
            | Host::Suffix
            | Host::Sublist
            | Host::Private
            | Host::Sort
            | Host::SortNumbers
            | Host::Flatten
    )
}

// Both arms have a single predecessor, so the two jumps together
// contribute the smaller input to the join.
fn minimum(f: Body<'_>, index: usize) -> Option<(Val, Val, Val)> {
    let (Bin::Lt, a, b, yes, no) = f.blocks[index].test(f.code)? else {
        return None;
    };
    if yes.index() != index + 1 || no.index() != index + 2 {
        return None;
    }
    let End::Jump(left, xs) = f.blocks[index + 1].end else {
        return None;
    };
    let End::Jump(right, ys) = f.blocks[index + 2].end else {
        return None;
    };
    if left == right && f.args(xs) == [a] && f.args(ys) == [b] {
        Some((f.blocks[left.index()].params().next()?, a, b))
    } else {
        None
    }
}

impl Functions {
    /// A result, or a later field of a tuple returned in registers.
    fn result(&self, id: usize, index: usize) -> Source {
        let (base, results) = self.all.results(wide(self.table[id].body));
        Source::Value(results[index] + base)
    }

    /// Find the arguments of the program that it uses as the size of a list. If
    /// one is too large, the program can then end as soon as it reads it.
    fn arguments(&mut self) {
        let body = wide(self.table[0].body);
        let code = self.all.start(body)[2];
        for i in 0..self.all.get(body).code.len() {
            if let (v, Inst::Host(Host::ArgNat, args)) = self.all.all.code[code + i]
                && let Some(square) = self.is_size(self.all.get(body), i + 1, v, 4)
            {
                let size = if square { Host::ArgSide } else { Host::ArgSize };
                self.all.all.code[code + i].1 = Inst::Host(size, args);
            }
        }
    }

    /// Whether the code from `at` on makes a list of at least `v` items before it
    /// does anything that others can see. A function can do so for its caller.
    /// Return whether the list even has `v * v` items.
    fn is_size(&self, f: Body<'_>, at: usize, v: Val, depth: u32) -> Option<bool> {
        let depth = depth.checked_sub(1)?;
        let block = f.blocks.iter().find(|b| b.range().end > at)?;
        // No less than `v`, or than its square.
        let (mut more, mut square) = (v, false);
        for &(x, inst) in &f.code[at..block.range().end] {
            let from = |y: Val| (y == v || y == more).then_some(square && y == more);
            match inst {
                Inst::Binary(op, a, b) => {
                    if let Some(known) = from(a).or_else(|| from(b))
                        && f.grows(x, op, a, b)
                    {
                        (more, square) = (x, known || op == Bin::Mul && a == b);
                    }
                }
                Inst::Host(Host::Array | Host::RepeatWord, args)
                    if let Some(square) = f.args(args).last().and_then(|&n| from(n)) =>
                {
                    return Some(square);
                }
                Inst::Call(to, args) => {
                    let to = self.all.get(wide(self.table[to.index()].body));
                    let size = |(i, &x)| {
                        let square = from(x)?;
                        Some(self.is_size(to, 0, Val::new(i), depth)? || square)
                    };
                    let found = f.args(args).iter().enumerate().find_map(size);
                    let quiet = to.blocks.len() == 1 && to.code.iter().all(|c| quiet(c.1));
                    if found.is_some() || !quiet {
                        return found;
                    }
                }
                _ if quiet(inst) => {}
                _ => return None,
            }
        }
        None
    }

    pub(super) fn sizes(&mut self, types: &crate::check::Types) {
        let count = self.all.all.repr.len() + 2 * FIELDS + 2;
        crate::ssa::fits(count);
        self.arguments();
        let mut lengths = Lengths::default();
        lengths.contents.templates.extend(types.layouts());
        lengths.sizes.resize(count, Open);
        lengths.sizes[count - FIELDS - 2..].fill(Most(0));
        lengths.sizes[count - 1] = INDEX;
        for (id, entry) in self.table.iter().enumerate() {
            lengths.function(self, id, wide(entry.body));
        }
        if lengths.solve() {
            for &(i, source) in &lengths.rewrites {
                let op = &mut self.all.all.code[i].1;
                match (*op, lengths.sizes[source.index()]) {
                    (Inst::Length(_), Known(n)) => *op = Inst::Num(i64::from(n)),
                    (Inst::Replace(to, at, x, field), Most(_)) => {
                        *op = Inst::Store(to, at, x, field);
                    }
                    _ => {}
                }
            }
            let fields = &lengths.sizes[count - FIELDS - 2..count - 1];
            lengths
                .contents
                .most
                .extend(fields.iter().copied().map(Size::most));
            self.share.widths = lengths.widths();
            self.share.contents = lengths.contents;
            self.out.fields = lengths.fields;
            self.out.bounds = lengths.sizes;
        }
    }
}
