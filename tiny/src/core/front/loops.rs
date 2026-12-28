//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Length::Local, Value};
use crate::check::{
    BOOL, BYTES, DOUBLES, DWORDS, EMPTY, END_LIST, END_RECORD, END_RECORDS, F64, FLAGS, INT, INTS,
    LAST, LONGS, NAT, NATS, NUM, NUMS, PAIR, RANGE, RECORD, RECORDS, ROWS, SHORTS, STRIDE, TEXT,
    TEXTS, TRY_NAT, TRY_PAIR, TUPLE, Ty, Types, U8, U16, U32, U64, inner, integer, leaf, numerals,
    payload,
};
use crate::ssa::{Args, Bin, BlockId, End, Host, Inst, Repr, Ssa, Val};
#[allow(clippy::enum_glob_use, reason = "one arm for each operation")]
use crate::standard::Op::*;
use crate::standard::{Length, Op, ty};
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, EqEq, Ge, Gt, Ident, Le, Lt, Ne, RParen, TypeIdent,
};

pub(crate) const fn item(t: Ty) -> Option<Ty> {
    Some(match t {
        ROWS => EMPTY,
        RANGE | NATS => NAT,
        INTS => INT,
        BYTES => U8,
        SHORTS => U16,
        DWORDS => U32,
        LONGS => U64,
        NUMS => NUM,
        DOUBLES => F64,
        FLAGS => BOOL,
        TEXTS => TEXT,
        RECORDS..=END_RECORDS => t - RECORDS + RECORD,
        t if t > END_RECORDS && t <= END_LIST => t - STRIDE,
        _ => return None,
    })
}
pub(crate) const fn list_of(t: Ty) -> Option<Ty> {
    Some(match t {
        EMPTY => ROWS,
        INT => INTS,
        NAT => NATS,
        U8 => BYTES,
        U16 => SHORTS,
        U32 => DWORDS,
        U64 => LONGS,
        NUM => NUMS,
        F64 => DOUBLES,
        BOOL => FLAGS,
        TEXT => TEXTS,
        RECORD..=END_RECORD => t - RECORD + RECORDS,
        INTS..=END_LIST if t + STRIDE <= END_LIST => t + STRIDE,
        _ => return None,
    })
}

// Lists of integers whose type is still open. `items` links each to the
// type of its integers, which can be in lists inside it.
impl Front<'_, '_> {
    /// The type of the items that a list has from now on.
    pub(super) fn item(&mut self, v: Val, t: Ty) -> Option<Ty> {
        if t != EMPTY && !numerals(t) {
            let link = self.types.root(self.link(v));
            let record = Types::is_open(link) && matches!(t, RECORDS..=END_RECORDS);
            return if record { Some(link) } else { item(t) };
        }
        let types = &mut self.types;
        let link = *self.items.entry(v).or_insert_with(|| types.numeral(0));
        if matches!(t, NUMS | EMPTY) {
            Some(link)
        } else {
            item(t)
        }
    }

    pub(super) fn read(&mut self, (v, t): Value, at: Val) -> Option<Value> {
        let ty = self.item(v, t)?;
        let x = self.ssa.read(v, at, ty);
        Some(self.with_items(x, ty, self.link(v)))
    }

    /// An index that is only used to find an element.
    fn index(&mut self, next: u16) -> Option<Val> {
        let mark = self.ssa.position();
        let at = self.typed(NAT, next)?;
        self.ssa.loosen(at, mark);
        Some(at)
    }

    /// The type of the numerals in a list, if anything has read or computed
    /// them.
    pub(super) fn link(&self, v: Val) -> Ty {
        self.items.get(&v).copied().unwrap_or(NUM)
    }

    pub(super) fn list_type(&mut self, item: Ty) -> Option<Ty> {
        let item = self.types.layout(item);
        if self.types.undecided(item) {
            Some(NUMS)
        } else {
            list_of(item)
        }
    }

    pub(super) fn with_items(&mut self, v: Val, t: Ty, link: Ty) -> Value {
        if link != NUM && (numerals(t) || Types::is_open(self.types.root(link))) {
            self.items.insert(v, link);
        }
        (v, t)
    }

    /// Give a new list its type after storing `item` in it.
    fn list_with(&mut self, v: Val, (x, t): Value) -> Option<Value> {
        let list = self.list_type(t)?;
        self.ssa.refine(v, list);
        let link = if matches!(list, NUMS | RECORDS..=END_RECORDS) {
            t
        } else {
            self.link(x)
        };
        Some(self.with_items(v, list, link))
    }

    /// The type of a list that is known to be `expected`, or else a list of
    /// naturals.
    pub(super) fn settle(&mut self, (v, t): Value, expected: Ty) -> Option<Ty> {
        let t = self.types.root(t);
        if self.types.has_arguments(t) {
            if !matches!(expected, NUM) {
                self.types.unify(t, expected)?;
            }
            return self.types.fix(t);
        }
        if Types::is_open(t) {
            if matches!(expected, RECORD..=END_RECORD) || Types::is_open(expected) {
                self.types.unify(t, expected)?;
            } else {
                self.types.declared(t);
            }
            return Some(self.types.layout(t));
        }
        if !numerals(t) {
            let link = self.types.root(self.link(v));
            if Types::is_open(link) {
                if inner(expected).is_some() && t == expected {
                    self.types.unify(link, leaf(expected))?;
                } else {
                    self.types.declared(link);
                }
            }
            return Some(t);
        }
        let Some(&link) = self.items.get(&v) else {
            return Some(t);
        };
        if let Some((list, _)) = inner(expected)
            && let Some(item) = item(list)
            && integer(item)
        {
            self.types.unify(link, item)?;
        } else {
            let root = self.types.root(link);
            if self.types.undecided(root) {
                self.types.unify(root, NAT)?;
            }
        }
        Some(t - NUMS + list_of(self.types.root(link))?)
    }

    /// The type of a value that can also be another of type `t` with numerals
    /// of type `other`. Return the type of its numerals too.
    pub(super) fn lists(&mut self, (v, u): Value, t: Ty, other: Ty) -> Option<(Ty, Ty)> {
        let u = self.types.root(u);
        let ty = self.types.common(t, u)?;
        let Some((list, layers)) = inner(ty) else {
            return Some((ty, ty));
        };
        if list >= RECORDS {
            // A list without a link has the declared types.
            let mut link = None;
            for (t, x) in [(u, self.link(v)), (t, other)] {
                if inner(t).is_some() {
                    let x = if x == NUM { leaf(ty) } else { x };
                    link = Some(match link {
                        Some(y) => self.types.common(x, y)?,
                        None => x,
                    });
                }
            }
            return Some((ty, link?));
        }
        if list > NUMS {
            return Some((ty, NUM));
        }
        let mut link = item(list)?;
        for x in [self.link(v), other] {
            if self.types.root(x) != NUM {
                link = self.types.common(link, x)?;
            }
        }
        Some((self.list_type(link)? + layers * STRIDE, link))
    }

    /// Whether something can still decide the type of the numerals in a value.
    pub(super) fn open(&mut self, v: Val, t: Ty) -> bool {
        numerals(t) || Types::is_open(t) || Types::is_open(self.types.root(self.link(v)))
    }

    pub(super) fn either(&mut self, a: Value, b: Value) -> Option<(Ty, Ty)> {
        let t = self.types.root(b.1);
        self.lists(a, t, self.link(b.0))
    }

    /// The type of the items in a list that also holds `x`, and of their
    /// numerals.
    fn with(&mut self, (v, t): Value, (x, u): Value) -> Option<(Ty, Ty)> {
        let ty = self.item(v, t)?;
        if ty == EMPTY || inner(ty).is_some() {
            return self.lists((x, u), ty, self.link(v));
        }
        self.types.unify(ty, u)?;
        Some((ty, ty))
    }
}

impl Front<'_, '_> {
    fn element(&mut self, v: Val, list: Ty, at: Val, ty: Ty) -> Val {
        if list == RANGE {
            at
        } else {
            self.ssa.read(v, at, ty)
        }
    }

    pub(super) fn list(&mut self, op: Op, next: u16) -> Option<Value> {
        if op == Range {
            let n = self.typed(NAT, next)?;
            self.end_args()?;
            return Some((n, RANGE));
        }
        (op == Repeat).then_some(())?;
        let (v, t) = self.expr(next)?;
        self.eat(Comma)?;
        let n = self.typed(NAT, next)?;
        self.end_args()?;
        let list = self.ssa.host(Host::RepeatWord, &[v, n], NUMS);
        self.bounds.insert(list, Local(n));
        self.list_with(list, (v, t))
    }

    pub(super) fn list_method(&mut self, v: Value, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let name = self
            .take(Ident)
            .or_else(|| self.take(faun_syntax::lex::Kind::EffectIdent))?;
        self.eat(CallParen)?;
        let entry = crate::standard::lookup(ty::LIST, name)?;
        if let Some(op) = entry.op
            && (self.types.root(v.1) != EMPTY
                || matches!(op, Append | Map | KeepIf | KeepWhile | Sum | Fold))
        {
            return self.sequence_call(v, op, next);
        }
        let def = self.library_def(entry)?;
        self.call(def, Some(v), next)
    }

    pub(super) fn sequence_call(
        &mut self,
        (v, t): Value,
        mut op: Op,
        mut next: u16,
    ) -> Option<Value> {
        let (v, t) = match op {
            Sort | SortOn => self.materialize((v, t)),
            _ => (v, t),
        };
        let t = self.types.root(t);
        if op == Append && t == EMPTY {
            let x = self.expr(next)?;
            self.end_args()?;
            let list = self.list_type(x.1)?;
            let copy = self.copy_list(v, list);
            let update = self.ssa.host(Host::Append, &[copy, x.0], list);
            return self.list_with(update, x);
        }
        if matches!(op, Keep | Drop | Slice | SplitAt | Concat) {
            let (v, t) = self.materialize((v, t));
            let out = if op == Concat {
                let other = self.expr(next)?;
                let other = self.materialize(other);
                let list = self.concat((v, t), other)?;
                self.end_args()?;
                return Some(list);
            } else {
                let n = self.typed(NAT, next)?;
                let (from, count) = match op {
                    Keep | SplitAt => (self.ssa.int(0), n),
                    Drop => (n, self.bound(v)),
                    _ => {
                        self.eat(Comma)?;
                        (n, self.typed(NAT, next)?)
                    }
                };
                let front = self.ssa.host(Host::Sublist, &[v, from, count], t);
                if op == SplitAt {
                    self.end_args()?;
                    let end = self.bound(v);
                    let rest = self.ssa.host(Host::Sublist, &[v, n, end], t);
                    return self.pair((front, t), (rest, t));
                }
                front
            };
            self.end_args()?;
            return Some(self.with_items(out, t, self.link(v)));
        }
        // The receiver of `times` counts the steps.
        let ty = if op == Times { NAT } else { self.item(v, t)? };
        if op == Flatten && matches!(ty, INTS..=END_LIST) {
            self.end_args()?;
            let list = self.ssa.host(Host::Flatten, &[v], ty);
            return Some(self.with_items(list, ty, self.link(v)));
        }
        if matches!(op, Swap | Append) && matches!(t, INTS..=END_LIST) {
            if op == Swap {
                let i = self.typed(NAT, next)?;
                self.eat(Comma)?;
                let j = self.typed(NAT, next)?;
                self.end_args()?;
                let list = self.copy_list(v, t);
                let update = self.ssa.host(Host::Swap, &[list, i, j], t);
                return Some(self.with_items(update, t, self.link(v)));
            }
            let x = self.expr(next)?;
            self.end_args()?;
            let (item, link) = self.with((v, t), x)?;
            let t = self.list_type(item)?;
            let list = self.copy_list(v, t);
            let update = self.ssa.host(Host::Append, &[list, x.0], t);
            return Some(self.with_items(update, t, link));
        }
        if matches!(op, Set | Update | Replace) && matches!(t, INTS..=ROWS) {
            let i = self.index(next)?;
            self.eat(Comma)?;
            let x = if op == Update {
                let length = self.bound(v);
                let test = self.ssa.binary(Bin::Lt, i, length, BOOL);
                let yes = self.ssa.start();
                let old = self.read((v, t), i)?;
                let new = self.apply(&[old], next)?;
                let (ty, link) = self.with((v, t), new)?;
                self.ssa.refine(old.0, ty);
                let no = self.ssa.start();
                // The update ignores a missing element. Keep both arms in the same register class.
                let missing = if ty == F64 {
                    self.ssa.bind(Inst::Num(0), F64)
                } else {
                    self.ssa.int(0)
                };
                let x = self.ssa.join(test, (yes, [new.0]), (no, [missing]), [ty]);
                self.with_items(x, ty, link)
            } else {
                self.expr(next)?
            };
            self.end_args()?;
            let (item, link) = self.with((v, t), x)?;
            let found = (op == Replace).then(|| {
                let n = self.bound(v);
                let test = self.ssa.binary(Bin::Lt, i, n, BOOL);
                let old = self.ssa.branch(
                    test,
                    item,
                    |s, yes| if yes { s.read(v, i, item) } else { x.0 },
                );
                self.with_items(old, item, link)
            });
            let t = self.list_type(item)?;
            let list = self.copy_list(v, t);
            let new = self.ssa.host(Host::SetWord, &[list, i, x.0], t);
            let new = self.with_items(new, t, link);
            return found.map_or(Some(new), |old| self.pair(old, new));
        }
        let mut bound = match t {
            EMPTY => self.ssa.int(0),
            RANGE | NAT => v,
            _ => self.bound(v),
        };

        if op == StepBy {
            let step = self.typed(NAT, next)?;
            self.end_args()?;
            let zero = self.ssa.int(0);
            let one = self.ssa.int(1);
            let empty = self.ssa.binary(Bin::Eq, bound, zero, BOOL);
            let n = self.ssa.branch(empty, NAT, |s, empty| {
                if empty {
                    return zero;
                }
                let last = s.binary(Bin::Sub, bound, one, NAT);
                let n = s.binary(Bin::Div, last, step, NAT);
                s.binary(Bin::Add, n, one, NAT)
            });
            let dst = self.ssa.host(Host::Array, &[zero, n], NUMS);
            let (header, i) = self.ssa.loop_start(n, zero, []);
            let at = self.ssa.binary(Bin::Mul, i, step, NAT);
            let x = if t == RANGE {
                (at, NAT)
            } else {
                self.read((v, t), at)?
            };
            self.ssa.store(dst, i, x.0);
            self.ssa.loop_end(header, i, []);
            return self.list_with(dst, x);
        }
        let indexed = op == WithIndex;
        if indexed {
            self.eat(RParen)?;
            op = self.method(ty::LIST)?;
        }
        let times = op == Times;
        if times != (t == NAT) || (indexed && !matches!(op, Map | Map2 | Fold | FlatMap | KeepIf)) {
            return None;
        }
        if matches!(op, Size | IsEmpty) {
            self.end_args()?;
            if op == Size {
                return Some((bound, NAT));
            }
            let zero = self.ssa.int(0);
            return Some((self.ssa.binary(Bin::Eq, bound, zero, BOOL), BOOL));
        }
        if matches!(op, Min | Max) {
            self.end_args()?;
            self.expect_method(ty::RESULT, OkOr)?;
            let fallback = self.typed(ty, next)?;
            self.end_args()?;
            let cmp = if op == Min { Bin::Lt } else { Bin::Gt };
            self.types.binary(cmp, ty, ty)?;
            let zero = self.ssa.int(0);
            let (header, i) = self.ssa.loop_start(bound, zero, [(fallback, ty)]);
            let x = self.element(v, t, i, ty);
            let first = self.ssa.binary(Bin::Eq, i, zero, BOOL);
            let better = self.ssa.binary(cmp, x, i + 1, BOOL);
            let take = self.ssa.binary(Bin::Or, first, better, BOOL);
            let value = self.ssa.select(take, x, i + 1, ty);
            self.ssa.loop_end(header, i, [value]);
            return Some((i + 1, ty));
        }
        if matches!(op, Get | First | Last) {
            let at = match op {
                First => self.ssa.int(0),
                Last => {
                    let one = self.ssa.int(1);
                    // An empty list has no element 0 either.
                    self.ssa.binary(Bin::Sub, bound, one, NAT)
                }
                // An index in a range is also the element there.
                _ if t == RANGE => self.typed(NAT, next)?,
                _ => self.index(next)?,
            };
            self.end_args()?;
            if matches!(self.kind(), EqEq | Ne) && matches!(t, INTS..=NUMS | FLAGS) {
                let equal = self.kind() == EqEq;
                self.frame.at += 1;
                (self.take(TypeIdent)? == ty::OK).then_some(())?;
                self.eat(CallParen)?;
                let wanted = self.typed(ty, next)?;
                self.end_args()?;
                // The comparison consumed here also counts for the chain limit.
                (!matches!(self.kind(), EqEq | Ne | Lt | Le | Gt | Ge)).then_some(())?;
                let test = self.ssa.binary(Bin::Lt, at, bound, BOOL);
                let result = self.ssa.branch(test, BOOL, |s, valid| {
                    if valid {
                        let x = s.read(v, at, ty);
                        s.binary(if equal { Bin::Eq } else { Bin::Ne }, x, wanted, BOOL)
                    } else {
                        s.bind(Inst::Num(i64::from(!equal)), BOOL)
                    }
                });
                return Some((result, BOOL));
            }
            self.expect_method(ty::RESULT, OkOr)?;
            let start = self.ssa.ssa().repr.len();
            let (fallback, u) = self.expr(next)?;
            let (ty, link) = self.with((v, t), (fallback, u))?;
            self.end_args()?;
            let test = self.ssa.binary(Bin::Ge, at, bound, BOOL);
            let val = self.ssa.branch(test, ty, |s, missing| {
                if missing {
                    if matches!(ty, RECORD..=END_RECORD) && fallback.index() >= start {
                        s.sink_record(fallback);
                    }
                    fallback
                } else if t == RANGE {
                    at
                } else {
                    s.read(v, at, ty)
                }
            });
            return Some(self.with_items(val, ty, link));
        }
        let zero = self.ssa.int(0);
        let mut other = None;
        let mut zipped = None;
        let mut block_width = None;
        while matches!(op, Zip | Map2) {
            let (p, u) = self.expr(next)?;
            let u = self.types.root(u);
            matches!(u, INTS..=END_LIST).then_some(())?;
            other = Some((p, u));
            let n = self.bound(p);
            let test = self.ssa.binary(Bin::Lt, n, bound, BOOL);
            bound = self.ssa.select(test, n, bound, NAT);
            if op == Zip {
                self.end_args()?;
                op = self.method(ty::LIST)?;
                matches!(op, Fold | Map | Map2 | FlatMap).then_some(())?;
                zipped = other.take();
            } else {
                self.eat(Comma)?;
                break;
            }
        }
        if op == Blocks {
            matches!(t, INTS..=END_LIST).then_some(())?;
            let width = self.typed(NAT, next)?;
            self.end_args()?;
            self.eat(Dot)?;
            (self.take(Ident)? == "complete").then_some(())?;
            op = self.method(ty::LIST)?;
            matches!(op, Fold | Map | FlatMap).then_some(())?;
            bound = self.ssa.binary(Bin::Div, bound, width, NAT);
            block_width = Some(width);
        }
        let mut wanted = None;
        let init = match op {
            FindIndex => (self.ssa.bind(Inst::Num(-1), TRY_NAT), TRY_NAT),
            Contains => {
                self.types.scalar(ty)?;
                wanted = Some(self.typed(ty, next)?);
                op = Any;
                (zero, BOOL)
            }
            TryFold | Fold | FoldRight | Times | RunningFold | MapWithState => {
                let x = self.expr(next)?;
                self.eat(Comma)?;
                let (v, t) = self.materialize(x);
                // A step has to return a result, so its list can't stay open.
                if op == TryFold && self.types.root(t) == EMPTY {
                    (v, NUMS)
                } else {
                    (v, t)
                }
            }
            Reverse | Sort | SortOn | Map2 | Count | TryEach | Map | FlatMap | KeepIf
            | KeepWhile => (zero, U64),
            Sum => (zero, ty),
            All | Any => (self.ssa.bind(Inst::Num(i64::from(op == All)), BOOL), BOOL),
            _ => return None,
        };
        let output = op.length().map(|length| {
            let dst = self.ssa.host(Host::Array, &[zero, bound], NUMS);
            if op != Map && matches!(length, Length::Input | Length::Minimum) {
                self.bounds.insert(dst, Local(bound));
            }
            dst
        });
        let folding = matches!(op, Fold | FoldRight | Times);
        let mut fields = match init.1 {
            TUPLE if folding && self.kind() == Bar => Some(self.tuple_values(init)?),
            TUPLE | TRY_PAIR => return None,
            PAIR if matches!(op, RunningFold | MapWithState) => return None,
            _ => None,
        };
        // The steps decide the type of a state that starts as a numeral.
        for x in fields.iter_mut().flat_map(|f| &mut f.0) {
            x.1 = self.types.open(x.1);
        }
        let (a, b) = self.split(init).map_or((init, None), |(a, b)| (a, Some(b)));
        let a = (a.0, self.types.open(a.1));
        let b = b.map(|b| (b.0, self.types.open(b.1)));
        let array = |t| matches!(t, RECORD..=ROWS | EMPTY);
        let checkpoint = (fields.is_some()
            || op == TryEach
            || array(self.types.layout(a.1))
            || b.is_some_and(|b| array(self.types.layout(b.1))))
        .then(|| [a.1, b.map_or(U64, |b| b.1)].map(|t| self.types.layout(t)))
        .filter(|types| !types.iter().any(|&t| self.is_linked(t)))
        .map(|_| self.ssa.host(Host::Checkpoint, &[], U64));
        let rows = match (a, b) {
            ((_, ROWS), None) => Some((a.0, 1)),
            ((_, ROWS), Some((_, t))) if self.scalar(t) => Some((a.0, 1)),
            ((_, t), Some((v, ROWS))) if self.scalar(t) => Some((v, 2)),
            _ => None,
        }
        .filter(|&(v, _)| folding && empty_rows(self.ssa.ssa(), v));
        // Each loop slot starts with its own copy, even in a fold over (xs, xs).
        let mut initial = |(v, t): Value| {
            if matches!(self.types.root(t), INTS..=FLAGS) || t == ROWS && rows.is_some() {
                (self.copy_list(v, t), t)
            } else if matches!(t, RECORD..=END_RECORD)
                && folding
                && b.is_none()
                && self.state_arg(self.frame.id).is_some_and(|(_, ty)| ty == t)
            {
                (self.copy_state(v, t), t)
            } else {
                (v, t)
            }
        };
        let (first, second) = (initial(a), b.map(initial));
        // A singleton is already sorted and never calls its key function.
        let trips = if op == SortOn {
            let one = self.ssa.int(1);
            let singleton = self.ssa.binary(Bin::Eq, bound, one, BOOL);
            self.ssa.select(singleton, zero, bound, NAT)
        } else {
            bound
        };
        let (header, i) = match (second, &fields) {
            (Some(second), _) => self.ssa.loop_start(trips, zero, [first, second]),
            (_, Some((xs, _))) => self.ssa.loop_start(trips, zero, xs),
            _ => self.ssa.loop_start(trips, zero, [first]),
        };
        let rows = rows.map(|(_, slot)| (slot, self.ssa.host(Host::Checkpoint, &[], U64)));
        for (slot, (v, t)) in std::iter::once((i + 1, a)).chain(b.map(|b| (i + 2, b))) {
            let t = self.types.root(t);
            if self.open(v, t) {
                self.item(v, t);
                self.with_items(slot, t, self.link(v));
            }
        }
        let acc = if let Some((xs, groups)) = &mut fields {
            for (n, x) in xs.iter_mut().enumerate() {
                x.0 = i + 1 + n;
            }
            self.tuple(xs, groups)?
        } else if let Some(b) = b {
            self.pair((i + 1, a.1), (i + 2, b.1))?
        } else {
            (i + 1, a.1)
        };
        let at = if matches!(op, FoldRight | Reverse) {
            let one = self.ssa.int(1);
            let end = self.ssa.binary(Bin::Sub, bound, one, U64);
            self.ssa.binary(Bin::Sub, end, i, U64)
        } else {
            i
        };
        let mut x = if let Some(width) = block_width {
            let offset = self.ssa.binary(Bin::Mul, i, width, U64);
            let block = self.ssa.host(Host::Sublist, &[v, offset, width], t);
            self.with_items(block, t, self.link(v))
        } else if matches!(t, RANGE | NAT | EMPTY) {
            (at, NAT)
        } else {
            self.read((v, t), at)?
        };
        if let Some(list) = zipped {
            let second = self.read(list, i)?;
            x = self.pair(x, second)?;
        }
        if indexed {
            x = self.pair((i, NAT), x)?;
        }
        if matches!(op, Map | KeepIf | Sum) {
            let mut filters = Vec::new();
            while op != Sum {
                let y = self.apply(&[x], next)?;
                self.end_args()?;
                if op == Map {
                    x = y;
                } else {
                    self.types.unify(y.1, BOOL)?;
                    filters.push((y.0, self.ssa.start()));
                }
                // A surrounding call consumes its first argument at the comma,
                // just as a method consumes its receiver at the dot.
                if matches!(self.peek_method(ty::LIST), Some(Map | KeepIf | Sum)) {
                    op = self.method(ty::LIST)?;
                } else if self.kind() == Comma
                    && let Some((_, _, outer)) = self
                        .consumers
                        .pop_if(|s| s.0 == self.frame.id && s.1 == next)
                {
                    self.eat(Comma)?;
                    op = outer;
                    next += 1;
                } else {
                    break;
                }
            }
            // A recursive sum can reach its own result before its input is known.
            let mut ty = self.types.root(x.1);
            if op == Sum && ty > LAST && !self.types.undecided(ty) {
                self.types.unify(ty, NAT)?;
                ty = NAT;
            }
            if op == Sum {
                ty = self.types.open(ty);
            }
            self.list_type(ty)?;
            let filtered = !filters.is_empty();
            let mut step = if op == Sum {
                self.types.scalar(ty)?;
                self.end_args()?;
                if let Some(dst) = output {
                    // Drop the tentative array allocation just before the loop.
                    self.ssa.remove_last(header, dst);
                }
                self.ssa.refine(acc.0, ty);
                self.ssa.binary(Bin::Add, acc.0, x.0, ty)
            } else if filtered {
                self.ssa.store(output?, acc.0, x.0);
                let one = self.ssa.int(1);
                self.ssa.binary(Bin::Add, acc.0, one, U64)
            } else {
                self.bounds.insert(output?, Local(bound));
                self.ssa.store(output?, i, x.0);
                acc.0
            };
            for (test, yes) in filters.into_iter().rev() {
                let no = self.ssa.start();
                let ty = if op == Sum { ty } else { U64 };
                step = self.ssa.join(test, (yes, [step]), (no, [acc.0]), [ty]);
            }
            self.ssa.loop_end(header, i, [step]);
            if op == Sum {
                return Some((acc.0, ty));
            }
            if filtered {
                let length = self.ssa.int(-1);
                self.ssa.store(output?, length, acc.0);
            }
            return self.list_with(output?, (x.0, ty));
        }
        if matches!(op, Count | Any | All | FindIndex | KeepWhile) {
            let test = if let Some(y) = wanted {
                self.ssa.binary(Bin::Eq, x.0, y, BOOL)
            } else {
                let (test, ty) = self.apply(&[x], next)?;
                self.types.unify(ty, BOOL)?;
                test
            };
            self.end_args()?;
            if op == Count {
                let n = self.ssa.binary(Bin::Add, acc.0, test, U64);
                self.ssa.loop_end(header, i, [n]);
                return Some((acc.0, NAT));
            }
            // A short-circuit stops the loop by setting the index to its bound.
            let one = self.ssa.int(1);
            let advance = self.ssa.binary(Bin::Add, i, one, U64);
            let yes = self.ssa.start();
            let (a, b) = match op {
                KeepWhile => {
                    self.ssa.store(output?, i, x.0);
                    ([advance, advance], [bound, i])
                }
                FindIndex => ([bound, i], [advance, init.0]),
                Any => ([bound, test], [advance, test]),
                _ => ([advance, test], [bound, test]),
            };
            let no = self.ssa.start();
            let step = self.ssa.join(test, (yes, a), (no, b), [U64, init.1]);
            self.ssa.loop_jump(header, step, [step + 1]);
            if op == KeepWhile {
                let length = self.ssa.int(-1);
                self.ssa.store(output?, length, acc.0);
                return self.list_with(output?, x);
            }
            return Some(acc);
        }
        let result = match op {
            Times => self.apply(&[acc], next)?,
            FoldRight => self.apply(&[x, acc], next)?,
            Sort | Reverse => x,
            SortOn | TryEach | FlatMap => self.apply(&[x], next)?,
            Map2 => {
                let y = self.read(other?, i)?;
                self.apply(&[x, y], next)?
            }
            _ => self.apply(&[acc, x], next)?,
        };
        self.end_args()?;
        if op == TryFold {
            let ty = self.types.root(result.1);
            let state = self.state(i + 1, a.1, (result.0, payload(ty)?))?;
            (crate::check::result(self.types.root(state))? == ty).then_some(())?;
            let missing = self.ssa.int(-1);
            let failed = self.ssa.binary(Bin::Eq, result.0, missing, BOOL);
            let one = self.ssa.int(1);
            let advanced = self.ssa.binary(Bin::Add, i, one, U64);
            let step = self.ssa.select(failed, bound, advanced, U64);
            if let Some(mark) = checkpoint {
                self.restore(mark, result, (zero, U64));
            }
            self.ssa.loop_jump(header, step, [result.0]);
            return Some((acc.0, ty));
        }
        if let Some(dst) = output {
            if matches!(op, Sort | SortOn) {
                let key = self.types.root(result.1);
                let sort = if matches!(key, U8 | U16 | U32 | U64) {
                    Host::Sort
                } else {
                    if key != INT {
                        self.types.unify(key, NAT)?;
                    }
                    Host::SortNumbers
                };
                self.ssa.store(dst, i, result.0);
                self.ssa.loop_end(header, i, [i + 1]);
                let sorted = self.ssa.host(sort, &[v, dst], t);
                self.bounds.insert(sorted, Local(bound));
                return Some(self.with_items(sorted, t, self.link(v)));
            }
            if op == MapWithState {
                let (state, value) = self.split(result)?;
                let ty = self.state(i + 1, a.1, state)?;
                self.ssa.store(dst, i, value.0);
                let (_, list) = self.list_with(dst, value)?;
                if let Some(mark) = checkpoint
                    && !matches!(list, RECORDS..=END_LIST | TEXTS)
                {
                    self.restore(mark, (state.0, ty), (zero, U64));
                }
                self.ssa.loop_end(header, i, [state.0]);
                return self.pair((i + 1, ty), (dst, list));
            }
            let mut ty = self.types.root(result.1);
            self.ssa.store(dst, i, result.0);
            if op == RunningFold {
                ty = self.state(i + 1, a.1, result)?;
                self.ssa.loop_end(header, i, [result.0]);
            } else {
                self.ssa.loop_end(header, i, [i + 1]);
            }
            if op == FlatMap {
                matches!(ty, INTS..=END_LIST).then_some(())?;
                let list = self.ssa.host(Host::Flatten, &[dst], ty);
                return Some(self.with_items(list, ty, self.link(result.0)));
            }
            return self.list_with(dst, (result.0, ty));
        }
        if let Some((mut xs, groups)) = fields {
            let (ys, other) = self.tuple_values(result)?;
            (xs.len() == ys.len() && groups == other).then_some(())?;
            for (x, y) in xs.iter_mut().zip(&ys) {
                x.1 = self.state(x.0, x.1, *y)?;
            }
            // A tuple carries only scalars. All temporaries die on this edge.
            self.restore(checkpoint?, (zero, U64), (zero, U64));
            self.ssa.loop_end(header, i, ys.iter().map(|x| x.0));
            return self.tuple(&xs, &groups);
        }
        let (x, y) = self
            .split(result)
            .map_or((result, None), |(x, y)| (x, Some(y)));
        let t = self.state(i + 1, a.1, x)?;
        let value = match (b, y) {
            (Some(b), Some(y)) => {
                let u = self.state(i + 2, b.1, y)?;
                self.pair((i + 1, t), (i + 2, u))?
            }
            (None, None) => (i + 1, t),
            _ => return None,
        };
        if let Some(mark) = checkpoint {
            let y = y.unwrap_or((zero, U64));
            if let Some((slot, step)) = rows
                && let (table, other) = if slot == 1 { (x, y) } else { (y, x) }
                && self.scalar(other.1)
                && matches!(item(self.types.layout(table.1)), Some(INTS..=FLAGS))
                && append_rows(self.ssa.edit(), header, i + slot, table.0, mark).is_some()
            {
                // The original checkpoint becomes the shape of one numeric list.
                self.ssa.set_int(mark, 1);
                self.ssa.host(Host::Restore, &[step, table.0, table.0], U64);
            } else {
                if rows.is_some() {
                    self.ssa.edit().blocks[header.index() + 1].code.start += 1;
                }
                self.restore(mark, x, y);
            }
        }
        match y {
            Some(y) => self.ssa.loop_end(header, i, [x.0, y.0]),
            None => self.ssa.loop_end(header, i, [x.0]),
        }
        Some(value)
    }

    // The type of a loop's state after a step.
    fn state(&mut self, slot: Val, start: Ty, next: Value) -> Option<Ty> {
        let (t, link) = self.either((slot, start), next)?;
        self.ssa.refine(slot, t);
        self.with_items(slot, t, link);
        Some(t)
    }

    fn restore(&mut self, mark: Val, x: Value, y: Value) {
        for (v, t) in [x, y] {
            let t = self.types.layout(t);
            let shape = super::records::shape(t);
            if shape == 8 && self.state_arg(self.frame.id).is_some_and(|(_, ty)| ty == t) {
                self.ssa.host(Host::KeepState, &[v, mark], U64);
            } else if shape > 1 {
                let kind = self.ssa.int(shape);
                self.ssa.host(Host::Keep, &[v, kind], U64);
            }
        }
        self.ssa.host(Host::Restore, &[mark, x.0, y.0], U64);
    }

    pub(super) fn apply<const N: usize>(&mut self, args: &[Value; N], next: u16) -> Option<Value> {
        if self.eat(Bar).is_some() {
            let base = self.locals.len();
            let outer = self.frame.outer;
            for (i, &v) in args.iter().enumerate() {
                self.separator(i)?;
                self.frame.outer = self.locals.len();
                self.pattern(v)?;
            }
            self.frame.outer = base;
            self.eat(Bar)?;
            let result = self.expr(next)?;
            self.locals.truncate(base);
            self.frame.outer = outer;
            return Some(result);
        }
        if let [v] = &args[..] {
            if self.kind() == Dot {
                if matches!(self.types.root(v.1), INTS..=END_LIST | RANGE | EMPTY) {
                    return self.list_method(*v, next);
                }
                let t = self.types.root(v.1);
                if matches!(self.types.layout(t), RECORD..=END_RECORD) {
                    return self.project(v.0, t, next);
                }
                return self.numeric_method(*v, next);
            }
            if let Some(c) = self.constructor() {
                return self.construct_from(c, args);
            }
            if let Some(tag @ (ty::U8 | ty::U16 | ty::U32 | ty::STR)) = self.take(TypeIdent) {
                if tag == ty::STR {
                    self.types.unify(v.1, TEXT)?;
                    return (self.reference(tag)? == ToUtf8).then_some((v.0, BYTES));
                }
                (self.reference(tag)? == Wrap).then_some(())?;
                return self.wrap(*v, self.frame.file.scalar(tag)?);
            }
        }
        let name = self.take(Ident)?;
        let (Arg::Callback(def), _) = self.lookup(name)? else {
            return None;
        };
        self.invoke_values(def, args)
    }

    pub(super) fn invoke_values<const N: usize>(
        &mut self,
        def: super::DefId,
        args: &[Value; N],
    ) -> Option<Value> {
        let base = self.inputs.len();
        let mut types = [Arg::Data(NUM); N];
        for (i, &v) in args.iter().enumerate() {
            types[i] = self.pass(v, def, i, true)?;
        }
        let (id, t) = self.instance(def, &types)?;
        self.invoke(id, t, base)
    }
}

// A shallow copy owns every nonempty row when all the rows start empty.
fn empty_rows(f: &Ssa, v: Val) -> bool {
    let def = |v| f.code.iter().rev().find(|x| x.0 == v).map(|x| x.1);
    matches!(def(v), Some(Inst::Host(Host::RepeatWord, a))
        if matches!(def(f.args(a)[0]), Some(Inst::Literal(i, j)) if i == j))
}

// Prove an unbroken chain of checked row appends. Each update reads a row
// only to append one scalar and writes it back to the same slot. No earlier
// version may escape. The accumulator then owns every row across the back edge.
fn append_rows(f: &mut Ssa, header: BlockId, mut table: Val, out: Val, one: Val) -> Option<()> {
    let start = header.index() + 1;
    let body = &f.blocks[start..];
    let (changes, tail) = body[1..].as_chunks::<3>();
    (!changes.is_empty() && tail.is_empty()).then_some(())?;
    let mut edits = Vec::with_capacity(changes.len());
    let layout = f.repr[out.index()];
    let mut before = &body[0];
    let mut from = before.range().start;
    for [yes, no, join] in changes {
        let (End::Branch(test, left, right), End::Jump(target, pass), End::Jump(other, skip)) =
            (before.end, yes.end, no.end)
        else {
            return None;
        };
        let i = start + edits.len() * 3;
        let arms = [left.index(), right.index(), target.index()];
        let same = matches!(f.code[no.range()], [(v, Inst::Num(_))] if f.args(skip) == [v]);
        (arms == [i + 1, i + 2, i + 3] && target == other && same).then_some(())?;
        let &[
            (row, Inst::Read(t, at)),
            ref middle @ ..,
            (copy, Inst::Host(Host::Copy, a)),
            (new, Inst::Host(Host::Append, b)),
        ] = &f.code[yes.range()]
        else {
            return None;
        };
        let j = join.range().start;
        let [
            (outer, Inst::Host(Host::Copy, c)),
            (next, Inst::Host(Host::SetWord, d)),
        ] = *f.code.get(j..j + 2)?
        else {
            return None;
        };
        let [
            prefix @ ..,
            (len, Inst::Length(base)),
            (cond, Inst::Binary(Bin::Lt, index, n)),
        ] = f.code.get(from..before.range().end)?
        else {
            return None;
        };
        ((*base, *cond, *index, *n) == (table, test, at, *len)
            && table == t
            && f.repr[t.index()] == layout
            && f.args(a) == [row]
            && f.args(b)[0] == copy
            && f.args(pass) == [new]
            && f.args(c) == [table]
            && f.args(d) == [outer, at, join.params().next()?])
        .then_some(())?;
        // An extra use could save an alias to this row or any earlier table.
        let mut shared = false;
        for &(_, op) in prefix.iter().chain(middle) {
            op.inputs(&f.operands, |v| {
                shared |= v == row || f.repr.get(v.index()) == Some(&layout);
            });
        }
        (!shared).then_some(())?;
        edits.push((table, b, pass, d));
        table = next;
        before = join;
        from = j + 2;
    }
    (out == table && from == f.code.len()).then_some(())?;
    // Keep only the changed rows at this iteration's checkpoint. Reuse the
    // two calls in the success arm and drop the outer copy at each join.
    for (i, (old, append, pass, set)) in edits.into_iter().enumerate() {
        let yes = start + 3 * i + 1;
        let arm = f.blocks[yes].range();
        let k = arm.end - 2;
        f.operands[append.range().start] = f.code[arm.start].0;
        f.code[k].1 = Inst::Host(Host::Append, append);
        let row = f.code[k].0;
        f.operands[pass.range().start] = row;
        let args = f.operands.len();
        f.operands.extend([row, one]);
        f.code[k + 1].1 = Inst::Host(Host::Keep, Args::new(args..args + 2));
        f.repr[f.code[k + 1].0.index()] = Repr::of(U64);
        f.blocks[yes + 2].code.start += 1;
        f.operands[set.range().start] = old;
    }
    Some(())
}
