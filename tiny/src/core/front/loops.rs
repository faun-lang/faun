//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Length::Local, Value};
use crate::check::{
    BOOL, BYTES, DOUBLES, DWORDS, EMPTY, F64, FLAGS, INT, INTS, LAST, LONGS, NAT, NATS, NUM, NUMS,
    PAIR, RANGE, RECORD, RECORDS, TEXT, TEXTS, TRY_NAT, Ty, U8, U32, U64,
};
use crate::standard::ty;
use crate::{
    facts::{Length, Op, Op::*},
    ssa::{Bin, Host, Inst, Val},
};
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, EqEq, Ge, Gt, Ident, Le, Lt, Ne, RParen, TypeIdent,
};

pub(crate) const fn item(t: Ty) -> Option<Ty> {
    Some(match t {
        RANGE | NATS => NAT,
        INTS => INT,
        BYTES => U8,
        NUMS => NUM,
        DOUBLES => F64,
        LONGS => U64,
        TEXTS => TEXT,
        DWORDS => U32,
        RECORDS => RECORD,
        _ => return None,
    })
}
pub(super) const fn list_of(t: Ty) -> Option<Ty> {
    Some(match t {
        INT => INTS,
        NAT => NATS,
        U8 => BYTES,
        NUM => NUMS,
        F64 => DOUBLES,
        U64 => LONGS,
        TEXT => TEXTS,
        U32 => DWORDS,
        RECORD => RECORDS,
        _ => return None,
    })
}

// Lists of integers whose type is still open. `items` links each to the
// type of its items.
impl Front<'_, '_> {
    /// The type of the items that a list has from now on.
    pub(super) fn item(&mut self, v: Val, t: Ty) -> Option<Ty> {
        if matches!(t, NUMS | EMPTY) {
            let types = &mut self.types;
            return Some(*self.items.entry(v).or_insert_with(|| types.numeral(0)));
        }
        item(t)
    }

    pub(super) fn list_type(&mut self, item: Ty) -> Option<Ty> {
        let item = self.types.root(item);
        if self.types.undecided(item) {
            Some(NUMS)
        } else {
            list_of(item)
        }
    }

    pub(super) fn with_items(&mut self, v: Val, t: Ty, item: Ty) -> Value {
        if t == NUMS && item != NUM {
            self.items.insert(v, item);
        }
        (v, t)
    }

    /// A new list of items that have one type.
    fn list_with(&mut self, v: Val, item: Ty) -> Option<Value> {
        let t = self.list_type(item)?;
        self.ssa.refine(v, t);
        Some(self.with_items(v, t, item))
    }

    /// The type of a list that is known to be `expected`, or else a list of
    /// naturals.
    pub(super) fn settle(&mut self, (v, t): Value, expected: Ty) -> Option<Ty> {
        if t != NUMS {
            return Some(t);
        }
        let Some(&item) = self.items.get(&v) else {
            return Some(t);
        };
        if matches!(expected, INTS..=LONGS) {
            self.types.unify(item, self::item(expected)?)?;
        } else {
            let root = self.types.root(item);
            if self.types.undecided(root) {
                self.types.unify(root, NAT)?;
            }
        }
        list_of(self.types.root(item))
    }

    /// The type of a list and its items after it's combined with a list of
    /// type `t`, whose items have type `other`.
    pub(super) fn lists(&mut self, (v, u): Value, t: Ty, other: Option<Ty>) -> Option<(Ty, Ty)> {
        let u = self.types.root(u);
        let ty = self.types.common(t, u)?;
        if !matches!(ty, INTS..=NUMS) {
            return Some((ty, NUM));
        }
        let mut result = item(ty)?;
        for x in [self.items.get(&v).copied(), other].into_iter().flatten() {
            if result != NUM || self.types.root(x) != NUM {
                result = self.types.common(result, x)?;
            }
        }
        Some((self.list_type(result)?, result))
    }

    pub(super) fn either(&mut self, a: Value, b: Value) -> Option<(Ty, Ty)> {
        let t = self.types.root(b.1);
        self.lists(a, t, self.items.get(&b.0).copied())
    }
}

impl Front<'_, '_> {
    pub(super) fn list(&mut self, op: Op, next: u16) -> Option<Value> {
        if op == Range {
            let n = self.typed(NAT, next)?;
            self.end_args()?;
            return Some((n, RANGE));
        }
        (op == Repeat).then_some(())?;
        let (v, t) = self.expr(next)?;
        self.take(Comma)?;
        let n = self.typed(NAT, next)?;
        self.end_args()?;
        if self.types.root(t) == BOOL {
            return Some((self.ssa.host(Host::Repeat, &[v, n], FLAGS), FLAGS));
        }
        let out = self.list_type(t)?;
        let list = self.ssa.host(Host::RepeatWord, &[v, n], out);
        self.bounds.insert(list, Local(n));
        Some(self.with_items(list, out, t))
    }

    pub(super) fn list_method(&mut self, v: Value, next: u16) -> Option<Value> {
        self.take(Dot)?;
        let name = self
            .take(Ident)
            .or_else(|| self.take(faun_syntax::lex::Kind::EffectIdent))?;
        self.take(CallParen)?;
        let entry = crate::standard::lookup(ty::LIST, name)?;
        if let Some(op) = entry.op
            && (self.types.root(v.1) != EMPTY || matches!(op, Map | KeepIf | KeepWhile | Sum))
        {
            return self.sequence_call(v, op, next);
        }
        let def = self.library_def(entry)?;
        self.call(def, Some(v), next)
    }

    pub(super) fn sequence_call(&mut self, (v, t): Value, mut op: Op, next: u16) -> Option<Value> {
        let t = self.types.root(t);
        if matches!(op, Keep | Drop | Slice | Concat) {
            let (v, t) = self.materialize((v, t));
            let out = if op == Concat {
                let other = self.expr(next)?;
                let other = self.materialize(other);
                let list = self.concat((v, t), other)?;
                self.end_args()?;
                return Some(list);
            } else {
                let from = if op == Keep {
                    self.ssa.int(0)
                } else {
                    self.typed(NAT, next)?
                };
                if op == Slice {
                    self.take(Comma)?;
                }
                let count = if op == Drop {
                    self.bound(v)
                } else {
                    self.typed(NAT, next)?
                };
                self.ssa.host(Host::Sublist, &[v, from, count], t)
            };
            self.end_args()?;
            if let Some(&item) = self.items.get(&v) {
                self.items.insert(out, item);
            }
            return Some((out, t));
        }
        // The receiver of `times` counts the steps.
        let ty = if op == Times { NAT } else { self.item(v, t)? };
        if matches!(op, Swap | Append) && matches!(t, INTS..=RECORDS) {
            let update = if op == Swap {
                let i = self.typed(NAT, next)?;
                self.take(Comma)?;
                let j = self.typed(NAT, next)?;
                let list = self.copy_list(v, t);
                self.ssa.host(Host::Swap, &[list, i, j], t)
            } else {
                let x = self.typed(ty, next)?;
                let list = self.copy_list(v, t);
                self.ssa.host(Host::Append, &[list, x], t)
            };
            self.end_args()?;
            return self.list_with(update, ty);
        }
        if matches!(op, Set | Update) && matches!(t, INTS..=DOUBLES) {
            let i = self.typed(NAT, next)?;
            self.take(Comma)?;
            let x = if op == Set {
                self.typed(ty, next)?
            } else {
                let length = self.bound(v);
                let test = self.ssa.binary(Bin::Lt, i, length, BOOL);
                let yes = self.ssa.start();
                let old = self.ssa.read(v, i, ty);
                let (x, u) = self.apply(&[(old, ty)], next)?;
                self.types.unify(ty, u)?;
                let no = self.ssa.start();
                // The update ignores a missing element. Keep both arms in the same register class.
                let missing = if ty == F64 {
                    self.ssa.bind(Inst::Num(0), F64)
                } else {
                    self.ssa.int(0)
                };
                self.ssa.join(test, (yes, [x]), (no, [missing]), [ty])
            };
            self.end_args()?;
            let list = self.copy_list(v, t);
            let update = self.ssa.host(Host::SetWord, &[list, i, x], t);
            return self.list_with(update, ty);
        }
        let mut bound = if t == EMPTY {
            self.ssa.int(0)
        } else if matches!(t, RANGE | NAT) {
            v
        } else {
            self.bound(v)
        };

        let indexed = op == WithIndex;
        if indexed {
            self.take(RParen)?;
            op = self.method(ty::LIST)?;
        }
        let times = op == Times;
        if times != (t == NAT)
            || (indexed && !matches!(op, Map | Map2 | Fold | FlatMap | KeepIf))
        {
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
        if matches!(op, Get | First | Last) {
            let at = match op {
                First => self.ssa.int(0),
                Last => {
                    let one = self.ssa.int(1);
                    // An empty list has no element 0 either.
                    self.ssa.binary(Bin::Sub, bound, one, NAT)
                }
                _ => self.typed(NAT, next)?,
            };
            self.end_args()?;
            if matches!(self.kind(), EqEq | Ne) && matches!(t, INTS..=NUMS) {
                let equal = self.take(EqEq).is_some();
                if !equal {
                    self.take(Ne)?;
                }
                (self.take(TypeIdent)? == ty::OK).then_some(())?;
                self.take(CallParen)?;
                let wanted = self.typed(ty, next)?;
                self.end_args()?;
                // The comparison consumed here also counts for the chain limit.
                if matches!(self.kind(), EqEq | Ne | Lt | Le | Gt | Ge) {
                    return None;
                }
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
            let fallback = self.typed(ty, next)?;
            self.end_args()?;
            let test = self.ssa.binary(Bin::Lt, at, bound, BOOL);
            let val = self.ssa.branch(test, ty, |s, yes| {
                if !yes {
                    fallback
                } else if t == RANGE {
                    at
                } else {
                    s.read(v, at, ty)
                }
            });
            return Some((val, ty));
        }
        let zero = self.ssa.int(0);
        let mut other = None;
        let mut block_width = None;
        if matches!(op, Zip | Map2) {
            let (p, u) = self.expr(next)?;
            let u = self.types.root(u);
            if !matches!(u, INTS..=RECORDS) {
                return None;
            }
            other = Some((p, self.item(p, u)?));
            let n = self.bound(p);
            let test = self.ssa.binary(Bin::Lt, n, bound, BOOL);
            bound = self
                .ssa
                .branch(test, NAT, |_, yes| if yes { n } else { bound });
            if op == Zip {
                self.end_args()?;
                op = self.method(ty::LIST)?;
                matches!(op, Fold | Map | FlatMap).then_some(())?;
            } else {
                self.take(Comma)?;
            }
        } else if op == Blocks {
            matches!(t, INTS..=RECORDS).then_some(())?;
            let width = self.typed(NAT, next)?;
            self.end_args()?;
            self.take(Dot)?;
            (self.take(Ident)? == "complete").then_some(())?;
            op = self.method(ty::LIST)?;
            matches!(op, Fold | Map | FlatMap).then_some(())?;
            bound = self.ssa.binary(Bin::Div, bound, width, NAT);
            block_width = Some(width);
        }
        let mut wanted = None;
        let init = match op {
            FindIndex => (
                self.ssa.bind(Inst::Num(-1), TRY_NAT),
                TRY_NAT,
            ),
            Contains => {
                self.types.scalar(ty)?;
                wanted = Some(self.typed(ty, next)?);
                op = Any;
                (zero, BOOL)
            }
            Fold | FoldRight | Times | RunningFold | MapWithState => {
                let x = self.expr(next)?;
                self.take(Comma)?;
                self.materialize(x)
            }
            Map2 | Count | TryEach | Map | FlatMap | KeepIf | KeepWhile => (zero, U64),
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
        if matches!(op, RunningFold | MapWithState) && init.1 == PAIR {
            return None;
        }
        // The steps decide the type of a state that starts as a numeral.
        let (a, b) = self.split(init).map_or((init, None), |(a, b)| (a, Some(b)));
        let a = (a.0, self.types.open(a.1));
        let b = b.map(|b| (b.0, self.types.open(b.1)));
        let array = |t| matches!(t, INTS..=RECORDS | EMPTY | RECORD);
        let checkpoint = (op == TryEach
            || array(self.types.root(a.1))
            || b.is_some_and(|b| array(self.types.root(b.1))))
        .then(|| self.ssa.host(Host::Checkpoint, &[], U64));
        // Each loop slot starts with its own copy, even in a fold over (xs, xs).
        let mut initial = |(v, t): Value| {
            if matches!(self.types.root(t), INTS..=DOUBLES) {
                (self.copy_list(v, t), t)
            } else {
                (v, t)
            }
        };
        let (first, second) = (initial(a), b.map(initial));
        let (header, i) = match second {
            Some(second) => self.ssa.loop_start(bound, zero, [first, second]),
            None => self.ssa.loop_start(bound, zero, [first]),
        };
        for (slot, (v, t)) in [(i + 1, a)].into_iter().chain(b.map(|b| (i + 2, b))) {
            if t == NUMS {
                let item = self.item(v, t)?;
                self.items.insert(slot, item);
            }
        }
        let acc = if let Some(b) = b {
            self.pair((i + 1, a.1), (i + 2, b.1))?
        } else {
            (i + 1, a.1)
        };
        let at = if op == FoldRight {
            let one = self.ssa.int(1);
            let end = self.ssa.binary(Bin::Sub, bound, one, U64);
            self.ssa.binary(Bin::Sub, end, i, U64)
        } else {
            i
        };
        let mut x = if let Some(width) = block_width {
            let offset = self.ssa.binary(Bin::Mul, i, width, U64);
            let block = self.ssa.host(Host::Sublist, &[v, offset, width], t);
            self.with_items(block, t, ty)
        } else if matches!(t, RANGE | NAT | EMPTY) {
            (at, NAT)
        } else {
            (self.ssa.read(v, at, ty), ty)
        };
        if let Some((p, u)) = other
            && op != Map2
        {
            let second = self.ssa.read(p, i, u);
            x = self.pair(x, (second, u))?;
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
                if !matches!(self.peek_method(ty::LIST), Some(Map | KeepIf | Sum)) {
                    break;
                }
                op = self.method(ty::LIST)?;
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
            return self.list_with(output?, ty);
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
                return self.list_with(output?, ty);
            }
            return Some(acc);
        }
        let result = match op {
            Times => self.apply(&[acc], next)?,
            FoldRight => self.apply(&[x, acc], next)?,
            TryEach | FlatMap => self.apply(&[x], next)?,
            Map2 => {
                let (p, u) = other?;
                let y = self.ssa.read(p, i, u);
                self.apply(&[x, (y, u)], next)?
            }
            _ => self.apply(&[acc, x], next)?,
        };
        self.end_args()?;
        if let Some(dst) = output {
            if op == MapWithState {
                let (state, value) = self.split(result)?;
                let ty = self.state(i + 1, a.1, state)?;
                self.ssa.store(dst, i, value.0);
                let (_, list) = self.list_with(dst, value.1)?;
                if let Some(mark) = checkpoint
                    && !matches!(list, RECORDS | TEXTS)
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
                if !matches!(ty, INTS..=RECORDS) {
                    return None;
                }
                let list = self.ssa.host(Host::Flatten, &[dst], ty);
                let item = self.items.get(&result.0).copied().unwrap_or(NUM);
                return Some(self.with_items(list, ty, item));
            }
            return self.list_with(dst, ty);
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
            self.restore(mark, x, y.unwrap_or((zero, U64)));
        }
        match y {
            Some(y) => self.ssa.loop_end(header, i, [x.0, y.0]),
            None => self.ssa.loop_end(header, i, [x.0]),
        }
        Some(value)
    }

    // The type of a loop's state after a step.
    fn state(&mut self, slot: Val, start: Ty, next: Value) -> Option<Ty> {
        let (t, item) = self.either((slot, start), next)?;
        self.ssa.refine(slot, t);
        self.with_items(slot, t, item);
        Some(t)
    }

    fn restore(&mut self, mark: Val, x: Value, y: Value) {
        // A list of strings can keep any number of new byte arrays alive.
        if self.types.root(x.1) == TEXTS || self.types.root(y.1) == TEXTS {
            return;
        }
        for (v, t) in [x, y] {
            match self.types.root(t) {
                RECORD => self.ssa.host(Host::KeepRecord, &[v], U64),
                RECORDS => self.ssa.host(Host::KeepRecords, &[v], U64),
                _ => continue,
            };
        }
        self.ssa.host(Host::Restore, &[mark, x.0, y.0], U64);
    }

    pub(super) fn apply<const N: usize>(&mut self, args: &[Value; N], next: u16) -> Option<Value> {
        if self.take(Bar).is_some() {
            let base = self.locals.len();
            let outer = self.frame.outer;
            for (i, &v) in args.iter().enumerate() {
                if i != 0 {
                    self.take(Comma)?;
                }
                self.frame.outer = self.locals.len();
                self.pattern(v)?;
            }
            self.frame.outer = base;
            self.take(Bar)?;
            let result = self.expr(next)?;
            self.locals.truncate(base);
            self.frame.outer = outer;
            return Some(result);
        }
        if let [v] = &args[..] {
            if self.kind() == Dot {
                if matches!(self.types.root(v.1), INTS..=RECORDS | RANGE | EMPTY) {
                    return self.list_method(*v, next);
                }
                return self.numeric_method(*v, next);
            }
            if self.take(TypeIdent) == Some(ty::U8) {
                (self.reference(ty::U8)? == Wrap).then_some(())?;
                return self.wrap(*v, U8);
            }
        }
        let name = self.take(Ident)?;
        let (Arg::Callback(def), _) = self.lookup(name)? else {
            return None;
        };
        let base = self.inputs.len();
        let mut types = [Arg::Data(NUM); N];
        for (i, &v) in args.iter().enumerate() {
            types[i] = self.pass(v, def, i)?;
        }
        let (id, t) = self.instance(def, &types)?;
        self.invoke(id, t, base)
    }
}
