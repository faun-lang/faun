//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Length::Local, Value, update::scalar};
use crate::check::{
    BOOL, DOUBLES, EMPTY, END_LIST, END_RECORD, END_RECORDS, F64, FLAGS, INT, LONGS, NAT, PAIR,
    RANGE, RECORD, RECORDS, SHORTS, STRIDE, TEXTS, U16, U64, WORDS,
};
use crate::check::{ROWS, Ty};
#[allow(clippy::enum_glob_use, reason = "one arm for each operation")]
use crate::facts::Op::*;
use crate::standard::ty;
use crate::{
    facts::{Length, Op},
    ssa::{Args, Bin, BlockId, End, Host, Inst, Repr, Ssa, Val},
};
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, EqEq, Ge, Gt, Ident, Le, Lt, Ne, RParen, TypeIdent,
};

pub(crate) const fn item(t: Ty) -> Option<Ty> {
    match t {
        ROWS => Some(EMPTY),
        RANGE => Some(NAT),
        WORDS | NAT | INT => Some(INT),
        DOUBLES => Some(F64),
        LONGS => Some(U64),
        TEXTS => Some(crate::check::TEXT),
        crate::check::DWORDS => Some(crate::check::U32),
        SHORTS => Some(U16),
        FLAGS => Some(BOOL),
        RECORDS..=END_RECORDS => Some(t - RECORDS + RECORD),
        WORDS..=END_LIST => Some(t - STRIDE),
        _ => None,
    }
}
pub(crate) const fn list_of(t: Ty) -> Option<Ty> {
    match t {
        EMPTY => Some(ROWS),
        INT | NAT => Some(WORDS),
        F64 => Some(DOUBLES),
        U64 => Some(LONGS),
        crate::check::TEXT => Some(TEXTS),
        crate::check::U32 => Some(crate::check::DWORDS),
        U16 => Some(SHORTS),
        BOOL => Some(FLAGS),
        RECORD..=END_RECORD => Some(t - RECORD + RECORDS),
        WORDS..=END_LIST if t + STRIDE <= END_LIST => Some(t + STRIDE),
        _ => None,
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
            let n = self.typed(INT, next)?;
            self.end_args()?;
            return Some((n, RANGE));
        }
        (op == Repeat).then_some(())?;
        let (v, t) = self.expr(next)?;
        self.eat(Comma)?;
        let n = self.typed(INT, next)?;
        self.end_args()?;
        let ty = self.types.root(t);
        let out = list_of(ty)?;
        let list = self.ssa.host(Host::RepeatWord, &[v, n], out);
        self.bounds.insert(list, Local(n));
        Some((list, out))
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
                || matches!(op, Append | Map | KeepIf | KeepWhile | Sum))
        {
            return self.sequence_call(v, op, next);
        }
        let def = self.library_def(entry)?;
        self.call(def, Some(v), next)
    }

    pub(super) fn sequence_call(&mut self, (v, t): Value, mut op: Op, next: u16) -> Option<Value> {
        let (v, t) = match op {
            Sort | SortOn => self.materialize((v, t)),
            _ => (v, t),
        };
        let t = self.types.root(t);
        let ty = if t == EMPTY { INT } else { item(t)? };
        if op == Flatten && matches!(ty, WORDS..=END_LIST) {
            self.end_args()?;
            return Some((self.ssa.host(Host::Flatten, &[v], ty), ty));
        }
        if op == Append && matches!(t, EMPTY | WORDS..=END_LIST) {
            let (x, u) = self.expr(next)?;
            self.end_args()?;
            let list = if t == EMPTY {
                list_of(self.types.root(u))?
            } else {
                (list_of(self.types.common(ty, u)?)? == t).then_some(())?;
                t
            };
            let copy = self.copy_list(v, list);
            return Some((self.ssa.host(Host::Append, &[copy, x], list), list));
        }
        if matches!(op, Keep | Drop | Slice | SplitAt | Concat) {
            let (v, mut t) = self.materialize((v, t));
            let out = if op == Concat {
                let other = self.expr(next)?;
                let (other, u) = self.materialize(other);
                t = self.types.common(t, u)?;
                self.concat(v, other, t)
            } else {
                let n = self.typed(INT, next)?;
                let (from, count) = match op {
                    Keep | SplitAt => (self.ssa.int(0), n),
                    Drop => (n, self.bound(v)),
                    _ => {
                        self.eat(Comma)?;
                        (n, self.typed(INT, next)?)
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
            return Some((out, t));
        }
        if op == Swap && matches!(t, WORDS..=END_LIST) {
            let i = self.typed(INT, next)?;
            self.eat(Comma)?;
            let j = self.typed(INT, next)?;
            self.end_args()?;
            let list = self.copy_list(v, t);
            return Some((self.ssa.host(Host::Swap, &[list, i, j], t), t));
        }
        if matches!(op, Set | Update | Replace) && matches!(t, WORDS..=ROWS) {
            let i = self.typed(INT, next)?;
            self.eat(Comma)?;
            let (x, u) = if op == Update {
                let length = self.bound(v);
                let test = self.ssa.binary(Bin::Ult, i, length, BOOL);
                let yes = self.ssa.start();
                let old = self.ssa.read(v, i, ty);
                let (x, u) = self.apply(&[(old, ty)], next)?;
                let ty = self.types.common(ty, u)?;
                self.ssa.refine(old, ty);
                let no = self.ssa.start();
                // The update ignores a missing element. Keep both arms in the same register class.
                let missing = if ty == F64 {
                    self.ssa.bind(Inst::Num(0), F64)
                } else {
                    i
                };
                (self.ssa.join(test, (yes, [x]), (no, [missing]), [ty]), u)
            } else {
                self.expr(next)?
            };
            self.end_args()?;
            let result = list_of(self.types.common(ty, u)?)?;
            let t = self.types.common(t, result)?;
            let found = (op == Replace).then(|| {
                let n = self.bound(v);
                let test = self.ssa.binary(Bin::Ult, i, n, BOOL);
                self.ssa
                    .branch(test, u, |s, yes| if yes { s.read(v, i, u) } else { x })
            });
            let list = self.copy_list(v, t);
            let new = (self.ssa.host(Host::SetWord, &[list, i, x], t), t);
            return found.map_or(Some(new), |old| self.pair((old, u), new));
        }
        let mut bound = match t {
            EMPTY => self.ssa.int(0),
            RANGE | INT | NAT => v,
            _ => self.bound(v),
        };

        if op == StepBy {
            let step = self.typed(INT, next)?;
            self.end_args()?;
            let zero = self.ssa.int(0);
            let one = self.ssa.int(1);
            let empty = self.ssa.binary(Bin::Eq, bound, zero, BOOL);
            let n = self.ssa.branch(empty, NAT, |s, empty| {
                if empty {
                    return zero;
                }
                let last = s.binary(Bin::Sub, bound, one, INT);
                let n = s.binary(Bin::UDiv, last, step, INT);
                s.binary(Bin::Add, n, one, NAT)
            });
            let list = list_of(ty)?;
            let dst = self.ssa.host(Host::Array, &[zero, n], list);
            let (header, i) = self.ssa.loop_start(n, zero, []);
            let at = self.ssa.binary(Bin::Mul, i, step, NAT);
            let x = self.element(v, t, at, ty);
            self.ssa.store(dst, i, x);
            self.ssa.loop_end(header, i, []);
            return Some((dst, list));
        }
        let indexed = op == WithIndex;
        if indexed {
            self.eat(RParen)?;
            op = self.method(ty::LIST)?;
        }
        let times = op == Times;
        if times != matches!(t, INT | NAT)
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
        if matches!(op, Min | Max) {
            self.end_args()?;
            self.expect_method(ty::RESULT, OkOr)?;
            let (fallback, u) = self.expr(next)?;
            self.types.argument(u, ty)?;
            self.end_args()?;
            let cmp = if op == Min { Bin::Lt } else { Bin::Gt };
            let (cmp, _) = self.types.binary(cmp, ty, ty)?;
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
                    self.ssa.binary(Bin::Sub, bound, one, INT)
                }
                _ => self.typed(INT, next)?,
            };
            self.end_args()?;
            if matches!(self.kind(), EqEq | Ne) && matches!(t, WORDS | FLAGS) {
                let equal = self.kind() == EqEq;
                self.frame.at += 1;
                (self.take(TypeIdent)? == ty::OK).then_some(())?;
                self.eat(CallParen)?;
                let wanted = self.typed(ty, next)?;
                self.end_args()?;
                // The comparison consumed here also counts for the chain limit.
                (!matches!(self.kind(), EqEq | Ne | Lt | Le | Gt | Ge)).then_some(())?;
                let test = self.ssa.binary(Bin::Ult, at, bound, BOOL);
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
            (list_of(self.types.common(ty, u)?)? == list_of(ty)?).then_some(())?;
            self.end_args()?;
            let test = self.ssa.binary(Bin::Uge, at, bound, BOOL);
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
            return Some((val, ty));
        }
        let zero = self.ssa.int(0);
        let mut other = None;
        let mut zipped = None;
        let mut block_width = None;
        while matches!(op, Zip | Map2) {
            let (p, u) = self.expr(next)?;
            let u = self.types.root(u);
            matches!(u, WORDS..=END_LIST).then_some(())?;
            other = Some((p, item(u)?));
            let n = self.bound(p);
            let test = self.ssa.binary(Bin::Lt, n, bound, BOOL);
            bound = self.ssa.select(test, n, bound, INT);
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
            matches!(t, WORDS..=END_LIST).then_some(())?;
            let width = self.typed(INT, next)?;
            self.end_args()?;
            self.eat(Dot)?;
            (self.take(Ident)? == "complete").then_some(())?;
            op = self.method(ty::LIST)?;
            matches!(op, Fold | Map | FlatMap).then_some(())?;
            bound = self.ssa.binary(Bin::UDiv, bound, width, INT);
            block_width = Some(width);
        }
        let mut wanted = None;
        let init = match op {
            FindIndex => (
                self.ssa.bind(Inst::Num(-1), crate::check::TRY_NAT),
                crate::check::TRY_NAT,
            ),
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
                match (op, self.types.root(t)) {
                    (TryFold, EMPTY) => (v, WORDS),
                    (TryFold, INT) => (v, NAT),
                    _ => (v, t),
                }
            }
            Reverse | Sort | SortOn | Map2 | Count | TryEach | Map | FlatMap | KeepIf
            | KeepWhile => (zero, INT),
            Sum => (zero, ty),
            All | Any => (self.ssa.bind(Inst::Num(i64::from(op == All)), BOOL), BOOL),
            _ => return None,
        };
        let output = op.length().map(|length| {
            let dst = self.ssa.host(Host::Array, &[zero, bound], WORDS);
            if op != Map && matches!(length, Length::Input | Length::Minimum) {
                self.bounds.insert(dst, Local(bound));
            }
            dst
        });
        let folding = matches!(op, Fold | FoldRight | Times);
        let mut fields = match init.1 {
            crate::check::TUPLE if folding && self.kind() == Bar => Some(self.tuple_values(init)?),
            crate::check::TUPLE | crate::check::TRY_PAIR => return None,
            PAIR if matches!(op, RunningFold | MapWithState) => return None,
            _ => None,
        };

        let (a, b) = self.split(init).map_or((init, None), |(a, b)| (a, Some(b)));
        let array = |t| matches!(t, WORDS..=ROWS | EMPTY | RECORD..=END_RECORD);
        let checkpoint = (fields.is_some()
            || op == TryEach
            || array(self.types.root(a.1))
            || b.is_some_and(|b| array(self.types.root(b.1))))
        .then(|| self.ssa.host(Host::Checkpoint, &[], U64));
        let rows = match (a, b) {
            ((_, ROWS), None) => Some((a.0, 1)),
            ((_, ROWS), Some((_, t))) if scalar(t) => Some((a.0, 1)),
            ((_, t), Some((v, ROWS))) if scalar(t) => Some((v, 2)),
            _ => None,
        }
        .filter(|&(v, _)| folding && empty_rows(self.ssa.ssa(), v));
        // Each loop slot starts with its own copy, even in a fold over (xs, xs).
        let mut initial = |(v, t): Value| {
            if matches!(self.types.root(t), WORDS..=FLAGS) || t == ROWS && rows.is_some() {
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
            self.ssa.select(singleton, zero, bound, INT)
        } else {
            bound
        };
        let (header, i) = match (second, &fields) {
            (Some(second), _) => self.ssa.loop_start(trips, zero, [first, second]),
            (_, Some((xs, _))) => self.ssa.loop_start(trips, zero, xs),
            _ => self.ssa.loop_start(trips, zero, [first]),
        };
        let rows = rows.map(|(_, slot)| (slot, self.ssa.host(Host::Checkpoint, &[], U64)));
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
        if self.frame.narrow == Some(init.0) && matches!(init.1, RECORD..=END_RECORD) {
            self.frame.narrow = Some(acc.0);
        }
        let at = if matches!(op, FoldRight | Reverse) {
            let one = self.ssa.int(1);
            let end = self.ssa.binary(Bin::Sub, bound, one, INT);
            self.ssa.binary(Bin::Sub, end, i, INT)
        } else {
            i
        };
        let mut x = if let Some(width) = block_width {
            let offset = self.ssa.binary(Bin::Mul, i, width, INT);
            (self.ssa.host(Host::Sublist, &[v, offset, width], t), t)
        } else if matches!(t, RANGE | INT | NAT | EMPTY) {
            (at, NAT)
        } else {
            (self.ssa.read(v, at, ty), ty)
        };
        if let Some((p, u)) = zipped {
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
            if op == Sum && self.types.root(x.1) > crate::check::LAST {
                self.types.unify(x.1, INT)?;
            }
            let ty = self.types.root(x.1);
            let list = list_of(ty)?;
            let filtered = !filters.is_empty();
            let mut step = if op == Sum {
                self.types.scalar(ty)?;
                self.end_args()?;
                if let Some(dst) = output {
                    // Drop the tentative array allocation just before the loop.
                    self.ssa.remove_last(header, dst);
                }
                self.ssa.refine(acc.0, ty);
                let add = if ty == F64 { Bin::FAdd } else { Bin::Add };
                let sum = self.ssa.binary(add, acc.0, x.0, ty);
                if matches!(ty, U16 | crate::check::U32) {
                    self.wrap((sum, ty), ty)?.0
                } else {
                    sum
                }
            } else if filtered {
                self.ssa.store(output?, acc.0, x.0);
                let one = self.ssa.int(1);
                self.ssa.binary(Bin::Add, acc.0, one, INT)
            } else {
                self.bounds.insert(output?, Local(bound));
                self.ssa.store(output?, i, x.0);
                acc.0
            };
            for (test, yes) in filters.into_iter().rev() {
                let no = self.ssa.start();
                let ty = if op == Sum { ty } else { INT };
                step = self.ssa.join(test, (yes, [step]), (no, [acc.0]), [ty]);
            }
            self.ssa.loop_end(header, i, [step]);
            if op == Sum {
                return Some((acc.0, ty));
            }
            self.ssa.refine(output?, list);
            if filtered {
                let length = self.ssa.int(-1);
                self.ssa.store(output?, length, acc.0);
            }
            return Some((output?, list));
        }
        if matches!(op, Count | Any | All | FindIndex | KeepWhile) {
            let test = if let Some(y) = wanted {
                let (eq, _) = self.types.binary(Bin::Eq, ty, ty)?;
                self.ssa.binary(eq, x.0, y, BOOL)
            } else {
                let (test, ty) = self.apply(&[x], next)?;
                self.types.unify(ty, BOOL)?;
                test
            };
            self.end_args()?;
            if op == Count {
                let n = self.ssa.binary(Bin::Add, acc.0, test, INT);
                self.ssa.loop_end(header, i, [n]);
                return Some(acc);
            }
            // A short-circuit stops the loop by setting the index to its bound.
            let one = self.ssa.int(1);
            let advance = self.ssa.binary(Bin::Add, i, one, INT);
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
            let step = self.ssa.join(test, (yes, a), (no, b), [INT, init.1]);
            self.ssa.loop_jump(header, step, [step + 1]);
            if op == KeepWhile {
                let length = self.ssa.int(-1);
                self.ssa.store(output?, length, acc.0);
                let list = list_of(ty)?;
                self.ssa.refine(output?, list);
                return Some((output?, list));
            }
            return Some(acc);
        }
        let result = match op {
            Times => self.apply(&[acc], next)?,
            FoldRight => self.apply(&[x, acc], next)?,
            Sort | Reverse => x,
            SortOn | TryEach | FlatMap => self.apply(&[x], next)?,
            Map2 => {
                let (p, u) = other?;
                let y = self.ssa.read(p, i, u);
                self.apply(&[x, (y, u)], next)?
            }
            _ => self.apply(&[acc, x], next)?,
        };
        self.end_args()?;
        if op == TryFold {
            let ty = crate::check::result(self.types.root(init.1))?;
            self.types.unify(result.1, ty)?;
            let missing = self.ssa.int(-1);
            let failed = self.ssa.binary(Bin::Eq, result.0, missing, BOOL);
            let one = self.ssa.int(1);
            let advanced = self.ssa.binary(Bin::Add, i, one, INT);
            let step = self.ssa.select(failed, bound, advanced, INT);
            if let Some(mark) = checkpoint {
                self.restore(mark, result, (zero, INT));
            }
            self.ssa.loop_jump(header, step, [result.0]);
            return Some((acc.0, ty));
        }
        if let Some(dst) = output {
            if matches!(op, Sort | SortOn) {
                let key = match self.types.root(result.1) {
                    INT => {
                        let sign = self.ssa.int(i64::MIN);
                        self.ssa.binary(Bin::Xor, result.0, sign, U64)
                    }
                    NAT | U16 | crate::check::U32 | U64 => result.0,
                    _ => return None,
                };
                self.ssa.store(dst, i, key);
                self.ssa.loop_end(header, i, [i + 1]);
                let sorted = self.ssa.host(Host::Sort, &[v, dst], t);
                self.bounds.insert(sorted, Local(bound));
                return Some((sorted, t));
            }
            if op == MapWithState {
                let (state, value) = self.split(result)?;
                let ty = self.types.common(init.1, state.1)?;
                let list = list_of(self.types.root(value.1))?;
                self.ssa.refine(i + 1, ty);
                self.ssa.refine(dst, list);
                self.ssa.store(dst, i, value.0);
                if let Some(mark) = checkpoint
                    && !matches!(list, RECORDS..=END_LIST | TEXTS)
                {
                    self.restore(mark, (state.0, ty), (zero, INT));
                }
                self.ssa.loop_end(header, i, [state.0]);
                return self.pair((i + 1, ty), (dst, list));
            }
            let ty = self.types.root(result.1);
            self.ssa.store(dst, i, result.0);
            if op == RunningFold {
                self.ssa.refine(i + 1, self.types.common(ty, init.1)?);
                self.ssa.loop_end(header, i, [result.0]);
            } else {
                self.ssa.loop_end(header, i, [i + 1]);
            }
            if op == FlatMap {
                matches!(ty, WORDS..=END_LIST).then_some(())?;
                return Some((self.ssa.host(Host::Flatten, &[dst], ty), ty));
            }
            let list = list_of(ty)?;
            self.ssa.refine(dst, list);
            return Some((dst, list));
        }
        if let Some((mut xs, groups)) = fields {
            let (ys, other) = self.tuple_values(result)?;
            (xs.len() == ys.len() && groups == other).then_some(())?;
            for (x, y) in xs.iter_mut().zip(&ys) {
                x.1 = self.types.common(x.1, y.1)?;
                self.ssa.refine(x.0, x.1);
            }
            // A tuple carries only scalars. All temporaries die on this edge.
            self.restore(checkpoint?, (zero, INT), (zero, INT));
            self.ssa.loop_end(header, i, ys.iter().map(|x| x.0));
            return self.tuple(&xs, &groups);
        }
        let (x, y) = self
            .split(result)
            .map_or((result, None), |(x, y)| (x, Some(y)));
        let t = self.types.common(a.1, x.1)?;
        self.ssa.refine(i + 1, t);
        let value = match (b, y) {
            (Some(b), Some(y)) => {
                let u = self.types.common(b.1, y.1)?;
                self.ssa.refine(i + 2, u);
                self.pair((i + 1, t), (i + 2, u))?
            }
            (None, None) => (i + 1, t),
            _ => return None,
        };
        if let Some(mark) = checkpoint {
            let y = y.unwrap_or((zero, INT));
            if let Some((slot, step)) = rows
                && let (table, other) = if slot == 1 { (x, y) } else { (y, x) }
                && scalar(other.1)
                && matches!(item(table.1), Some(WORDS..=FLAGS))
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

    fn restore(&mut self, mark: Val, x: Value, y: Value) {
        for (v, t) in [x, y] {
            let shape = super::records::shape(self.types.root(t));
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
                if matches!(self.types.root(v.1), WORDS..=END_LIST | RANGE | EMPTY) {
                    return self.list_method(*v, next);
                }
                let t = self.types.root(v.1);
                if matches!(t, RECORD..=END_RECORD) {
                    return self.project(v.0, t, next);
                }
                return self.numeric_method(*v, next);
            }
            if let Some(tag @ (ty::U8 | ty::U16 | ty::U32 | ty::STR)) = self.take(TypeIdent) {
                if tag == ty::STR {
                    self.types.unify(v.1, crate::check::TEXT)?;
                    return (self.reference(tag)? == ToUtf8).then_some((v.0, WORDS));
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
        let types = args.map(|v| self.pass(v, true));
        let (id, t) = self.instance(def, &types)?;
        if let Some(v) = self.frame.narrow
            && let Some(i) = args
                .iter()
                .position(|a| a.0 == v && matches!(a.1, RECORD..=END_RECORD))
        {
            let (file, d) = self.definition(def);
            if matches!(file.signature(d)?.args[i], super::Type::Data(_)) {
                self.frame.narrow = None;
            }
        }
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
        (arms == [i + 1, i + 2, i + 3] && target == other && no.code.is_empty()).then_some(())?;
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
            (cond, Inst::Binary(Bin::Ult, index, n)),
        ] = f.code.get(from..before.range().end)?
        else {
            return None;
        };
        ((*base, *cond, *index, *n) == (table, test, at, *len)
            && f.args(skip) == [at]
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
