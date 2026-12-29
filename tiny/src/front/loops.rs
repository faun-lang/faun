//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Length::Local, Value, pairs::Member};
use crate::check::{
    BOOL, EMPTY, END_LIST, END_RECORD, END_RECORDS, F64, FAILED, FLAGS, INT, INTS, LAST, NAT, NUM,
    NUMS, PAIR, RANGE, RECORD, RECORDS, ROWS, STRIDE, TEXT, TEXTS, TRY_NAT, TRY_PAIR, TUPLE, Ty,
    Types, U8, U16, U32, U64, inner, integer, leaf, numerals, payload, variable,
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
        RANGE => NAT,
        TEXTS => TEXT,
        INTS..=END_LIST => t - STRIDE,
        _ => return None,
    })
}
pub(crate) const fn list_of(t: Ty) -> Option<Ty> {
    Some(match t {
        EMPTY => ROWS,
        TEXT => TEXTS,
        INT..=END_LIST if t + STRIDE <= END_LIST => t + STRIDE,
        _ => return None,
    })
}

impl Front<'_, '_> {
    pub(super) fn numeral_item(&mut self, v: Val) -> Ty {
        let leaf = &mut self.lists.entry(v).or_default().item;
        *leaf.get_or_insert_with(|| self.types.numeral())
    }

    /// The type of the items that a list has from now on.
    pub(super) fn item(&mut self, v: Val, t: Ty) -> Option<Ty> {
        if matches!(t, RECORDS..=END_RECORDS)
            && let link = self.types.root(self.link(v))
            && self.types.decides(link)
        {
            return Some(link);
        }
        if t == EMPTY || numerals(t) {
            let link = self.numeral_item(v);
            if matches!(t, NUMS | EMPTY) {
                return Some(link);
            }
        }
        item(t)
    }

    pub(super) fn read(&mut self, (v, t): Value, at: Val) -> Option<Value> {
        if t == RANGE {
            return Some((at, NAT));
        }
        let ty = self.item(v, t)?;
        let x = self.ssa.read(v, at, ty);
        let x = self.with_items(x, ty, self.link(v));
        self.loaded(x)
    }

    fn index(&mut self, next: u16) -> Option<Val> {
        let mark = self.ssa.mark();
        let at = self.typed(NAT, next)?;
        self.ssa.index(mark, at);
        Some(at)
    }

    /// Leaf constraint, or NUM until a use supplies one.
    pub(super) fn link(&self, v: Val) -> Ty {
        self.lists.get(&v).and_then(|f| f.item).unwrap_or(NUM)
    }

    pub(super) fn list_type(&mut self, item: Ty) -> Option<Ty> {
        let t = self.types.layout(item);
        list_of(if self.types.undecided(t) { NUM } else { t })
    }

    pub(super) fn with_items(&mut self, v: Val, t: Ty, link: Ty) -> Value {
        if link != NUM && (numerals(t) || self.decides_items(link)) {
            self.lists.entry(v).or_default().item = Some(link);
        }
        (v, t)
    }

    /// A list of integers or records takes its constraint from the element
    /// itself. Deeper lists carry the element's existing constraint.
    pub(super) fn list_layout(&mut self, item: Ty, link: Ty) -> Option<(Ty, Ty)> {
        let list = self.list_type(item)?;
        let direct = matches!(list, NUMS | RECORDS..=END_RECORDS);
        Some((list, if direct { item } else { link }))
    }

    fn list_with(&mut self, v: Val, (x, t): Value) -> Option<Value> {
        let (list, link) = self.list_layout(t, self.link(x))?;
        self.ssa.refine(v, list);
        Some(self.with_items(v, list, link))
    }

    /// Resolve a record or the leaf type of a nested list at a call boundary.
    pub(super) fn settle(&mut self, (v, t): Value, expected: Ty) -> Option<Ty> {
        let t = self.types.root(t);
        if self.types.has_arguments(t) {
            if !matches!(expected, NUM) {
                self.types.unify(t, expected)?;
            }
            return self.types.fix(t);
        }
        let link = if Types::is_open(t) {
            t
        } else if inner(t).is_some() {
            self.types.root(self.link(v))
        } else {
            return Some(t);
        };
        if link != t && self.types.has_arguments(link) {
            return self.settle_items(t, link, expected);
        }
        if Types::is_open(link) {
            if Types::is_open(t)
                && (matches!(expected, RECORD..=END_RECORD) || Types::is_open(expected))
            {
                self.types.unify(t, expected)?;
            } else if t == expected {
                self.types.unify(link, leaf(t))?;
            } else {
                self.types.declared(link);
            }
            return Some(self.types.layout(t));
        }
        if link != NUM && numerals(t) {
            let target = leaf(expected);
            if expected != target && integer(target) {
                self.types.unify(link, target)?;
            } else if self.types.undecided(link) {
                self.types.unify(link, NAT)?;
            }
            return Some(t - NUMS + list_of(self.types.root(link))?);
        }
        Some(t)
    }

    /// Resolve a list whose items have a type with arguments.
    fn settle_items(&mut self, t: Ty, link: Ty, expected: Ty) -> Option<Ty> {
        let layers = inner(t)?.1;
        if inner(expected).is_some() && !numerals(expected) {
            self.types.unify(link, leaf(expected))?;
        }
        let item = self.types.fix(link)?;
        let item = self.types.layout(item);
        Some(list_of(item)? + layers * STRIDE)
    }

    /// A list contributes either its open leaf or the type in its layout.
    /// Empty lists and lists of empty rows contribute no constraint.
    pub(super) fn lists(&mut self, (value, u): Value, t: Ty, other: Ty) -> Option<(Ty, Ty)> {
        let u = self.types.root(u);
        let ty = self.types.common(t, u)?;
        let Some((_, layers)) = inner(ty) else {
            for link in [self.link(value), other] {
                if ty == TEXTS && !matches!(self.types.root(link), NUM | TEXTS) {
                    self.types.unify(link, TEXT)?;
                }
            }
            return Some((ty, ty));
        };
        let known = |list, link| match list {
            INTS..=END_LIST if link == NUM => leaf(list),
            // What was read from a list that starts empty also decides its items.
            INTS..=END_LIST | EMPTY => link,
            _ => NUM,
        };
        let link = match (known(u, self.link(value)), known(t, other)) {
            (NUM, x) | (x, NUM) => x,
            (a, b) => self.types.common(a, b)?,
        };
        Some((self.list_type(link)? + layers * STRIDE, link))
    }

    fn decides_items(&mut self, link: Ty) -> bool {
        let link = self.types.root(link);
        self.types.decides(link)
    }

    /// Whether something can still decide the type of the numerals in a value.
    pub(super) fn open(&mut self, v: Val, t: Ty) -> bool {
        Types::is_open(t) || numerals(t) || inner(t).is_some() && self.decides_items(self.link(v))
    }

    pub(super) fn either(&mut self, a: Value, b: Value) -> Option<(Ty, Ty)> {
        let t = self.types.root(b.1);
        self.lists(a, t, self.link(b.0))
    }

    /// The element type after including x, and its leaf constraint.
    fn with(&mut self, (v, t): Value, x: Value) -> Option<(Ty, Ty)> {
        if t == EMPTY {
            let link = self.link(x.0);
            let leaf = if inner(x.1).is_some() { link } else { x.1 };
            let leaf = self.types.open(leaf);
            // A later item has to have the same type.
            let first = *self.lists.entry(v).or_default().item.get_or_insert(leaf);
            self.types.unify(first, leaf)?;
            return Some((x.1, link));
        }
        let ty = self.item(v, t)?;
        self.lists(x, ty, self.link(v))
    }

    pub(super) fn list(&mut self, op: Op, next: u16) -> Option<Value> {
        if op == Range {
            let n = self.typed(NAT, next)?;
            self.end_args()?;
            return Some((n, RANGE));
        }
        (op == Repeat).then_some(())?;
        let v = self.expr(next)?;
        let (v, t) = self.stored(v)?;
        self.eat(Comma)?;
        let n = self.typed(NAT, next)?;
        self.end_args()?;
        let list = self.ssa.host(Host::RepeatWord, &[v, n], NUMS);
        self.set_length(list, Local(n));
        self.list_with(list, (v, t))
    }

    pub(super) fn list_method(&mut self, v: Value, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let name = self
            .take(Ident)
            .or_else(|| self.take(faun_syntax::lex::Kind::EffectIdent))?;
        self.eat(CallParen)?;
        let entry = crate::standard::lookup(ty::LIST, name)?;
        if entry.op == Some(Each) {
            return self.each(v, next);
        }
        if let Some(op) = entry.op
            && (self.types.root(v.1) != EMPTY
                || matches!(
                    op,
                    Append | Concat | Map | KeepIf | KeepWhile | Sum | Fold | Get | First | Last
                ))
        {
            return self.sequence_call(v, op, next);
        }
        let def = self.library_def(entry)?;
        self.call(def, Some(v), next)
    }

    pub(super) fn sequence_call(&mut self, (v, t): Value, op: Op, next: u16) -> Option<Value> {
        let (v, t) = match op {
            Sort | SortOn | Blocks => self.materialize((v, t)),
            _ => (v, t),
        };
        let t = self.types.root(t);
        let xs = (v, t);
        let ty = match op {
            Times => NAT, // The receiver counts the steps.
            Append if t == EMPTY => return self.extend_or_swap(xs, op, next),
            Get | First | Last if t == EMPTY => NUM, // The fallback decides it.
            Keep | Drop | Slice | SplitAt | Concat => return self.sublist(xs, op, next),
            _ => self.item(v, t)?,
        };
        if op == Flatten && matches!(ty, INTS..=END_LIST) {
            self.end_args()?;
            let list = self.ssa.host(Host::Flatten, &[v], ty);
            return Some(self.with_items(list, ty, self.link(v)));
        }
        if op == Join {
            return self.join_lists(xs, ty, next);
        }
        match op {
            Swap | Append if matches!(t, INTS..=END_LIST | TEXTS) => {
                self.extend_or_swap(xs, op, next)
            }
            Set | Update | Replace if matches!(t, INTS..=ROWS | TEXTS) => {
                self.change_item(xs, op, next)
            }
            KeepWhile => self.keep_while(xs, ty, next),
            _ => self.traverse(xs, ty, op, next),
        }
    }

    /// Count the items to keep before copying them.
    fn keep_while(&mut self, (v, t): Value, ty: Ty, next: u16) -> Option<Value> {
        let (n, _) = self.traverse((v, t), ty, KeepWhile, next)?;
        if t == RANGE {
            return Some((n, RANGE));
        }
        let zero = self.ssa.int(0);
        let list = self.ssa.host(Host::Sublist, &[v, zero, n], t);
        self.list_with(list, (v, ty))
    }

    /// Flatten a list that has the separator between every two pieces.
    fn join_lists(&mut self, (v, t): Value, ty: Ty, next: u16) -> Option<Value> {
        let separator = self.expr(next)?;
        let separator = self.materialize(separator);
        self.end_args()?;
        let (ty, link) = self.lists(separator, ty, self.link(v))?;
        matches!(ty, INTS..=END_LIST | TEXT).then_some(())?;
        let count = self.bound(v);
        let [zero, one, two] = [0, 1, 2].map(|n| self.ssa.int(n));
        let size = self.ssa.binary(Bin::Mul, count, two, U64);
        let all = self.ssa.host(Host::Array, &[zero, size], t);
        let (header, i) = self.ssa.loop_start(count, zero, []);
        let (piece, _) = self.read((v, t), i)?;
        let at = self.ssa.binary(Bin::Mul, i, two, U64);
        self.ssa.store(all, at, piece);
        let after = self.ssa.binary(Bin::Add, at, one, U64);
        self.ssa.store(all, after, separator.0);
        self.ssa.loop_end(header, i, []);
        let last = self.ssa.binary(Bin::Ne, count, zero, BOOL);
        let size = self.ssa.binary(Bin::Sub, size, last, U64);
        let end = self.ssa.int(-1);
        self.ssa.store(all, end, size);
        let joined = self.ssa.host(Host::Flatten, &[all], ty);
        Some(self.with_items(joined, ty, link))
    }

    fn sublist(&mut self, xs: Value, op: Op, next: u16) -> Option<Value> {
        let (v, t) = self.materialize(xs);
        if op == Concat {
            let other = self.expr(next)?;
            let other = self.materialize(other);
            let list = self.concat((v, t), other)?;
            self.end_args()?;
            return Some(list);
        }
        let n = self.typed(NAT, next)?;
        let (from, count) = match op {
            Keep | SplitAt => (self.ssa.int(0), n),
            Drop => {
                self.end_args()?;
                return Some(self.without((v, t), n));
            }
            _ => {
                self.eat(Comma)?;
                (n, self.typed(NAT, next)?)
            }
        };
        self.end_args()?;
        let front = self.ssa.host(Host::Sublist, &[v, from, count], t);
        if op == SplitAt {
            let rest = self.without((v, t), n);
            return self.pair((front, t), rest);
        }
        Some(self.with_items(front, t, self.link(v)))
    }

    /// A list without its first `n` items, or an empty list if it has fewer.
    fn without(&mut self, (v, t): Value, n: Val) -> Value {
        let size = self.bound(v);
        let test = self.ssa.binary(Bin::Lt, n, size, BOOL);
        let start = self.ssa.select(test, n, size, NAT);
        let rest = self.ssa.suffix(v, start, t);
        self.with_items(rest, t, self.link(v))
    }

    fn extend_or_swap(&mut self, (v, t): Value, op: Op, next: u16) -> Option<Value> {
        if op == Swap {
            let i = self.typed(NAT, next)?;
            self.eat(Comma)?;
            let j = self.typed(NAT, next)?;
            self.end_args()?;
            let list = self.ssa.host(Host::CopyList, &[v], t);
            let update = self.ssa.host(Host::Swap, &[list, i, j], t);
            return Some(self.with_items(update, t, self.link(v)));
        }
        let x = self.item_value((v, t), next)?;
        self.end_args()?;
        self.append((v, t), x)
    }

    fn append(&mut self, (v, t): Value, x: Value) -> Option<Value> {
        let (item, link) = self.with((v, t), x)?;
        let (t, link) = self.list_layout(item, link)?;
        let list = self.ssa.host(Host::CopyList, &[v], t);
        let update = self.ssa.host(Host::Append, &[list, x.0], t);
        Some(self.with_items(update, t, link))
    }

    /// An expression for an item of a list.
    fn item_value(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        let mut x = self.expr(next)?;
        if x.1 == FAILED && t != EMPTY {
            let ty = self.item(v, t)?;
            x = self.like(x, ty)?;
        }
        self.stored(x)
    }

    fn change_item(&mut self, (v, t): Value, op: Op, next: u16) -> Option<Value> {
        let at = self.index(next)?;
        self.eat(Comma)?;
        let (x, item, link) = if op == Update {
            let length = self.bound(v);
            let test = self.ssa.binary(Bin::Lt, at, length, BOOL);
            let yes = self.ssa.start();
            let old = self.read((v, t), at)?;
            let new = self.apply(&[old], next)?;
            let new = self.like(new, old.1)?;
            let new = self.boxed(new)?;
            let (ty, link) = self.with((v, t), new)?;
            self.ssa.refine(old.0, ty);
            let no = self.ssa.start();
            if self.ssa.loops > 0 && yes.index() + 1 == no.index() && matches!(ty, INTS..=FLAGS) {
                self.ssa.row_updates += 1;
            }
            // The update ignores a missing element. Keep both arms in the same register class.
            let missing = self
                .ssa
                .bind(Inst::Num(0), if ty == F64 { F64 } else { NUM });
            let x = self.ssa.join(test, (yes, [new.0]), (no, [missing]), [ty]);
            (x, ty, link)
        } else {
            let x = self.item_value((v, t), next)?;
            let (item, link) = self.with((v, t), x)?;
            (x.0, item, link)
        };
        self.end_args()?;
        let found = (op == Replace).then(|| self.replaced(v, at, item, link, x));
        let t = self.list_type(item)?;
        let list = self.ssa.host(Host::CopyList, &[v], t);
        let new = self.ssa.host(Host::SetWord, &[list, at, x], t);
        let new = self.with_items(new, t, link);
        found.map_or(Some(new), |old| self.pair(old, new))
    }

    fn replaced(&mut self, v: Val, at: Val, item: Ty, link: Ty, fallback: Val) -> Value {
        let n = self.bound(v);
        let test = self.ssa.binary(Bin::Lt, at, n, BOOL);
        let old = self.ssa.branch(
            test,
            item,
            |s, yes| if yes { s.read(v, at, item) } else { fallback },
        );
        self.with_items(old, item, link)
    }

    fn traverse(&mut self, (v, t): Value, ty: Ty, mut op: Op, next: u16) -> Option<Value> {
        let bound = match t {
            RANGE | NAT => v,
            _ => self.bound(v),
        };
        let indexed = op == WithIndex;
        let mut collect = false;
        if indexed {
            (op, collect) = self.with_index()?;
        }
        if (op == Times) != (t == NAT) {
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
        match op {
            StepBy => self.stride((v, t), bound, next),
            Min | Max => self.extreme((v, t), ty, bound, op, next),
            Get | First | Last => self.get_item((v, t), ty, bound, op, next),
            _ => {
                let input = Input {
                    list: (v, t),
                    bound,
                    indexed,
                    collect,
                    ..Input::default()
                };
                if op == Blocks {
                    return self.blocks(input, ty, next);
                }
                self.pipeline(input, ty, op, next)
            }
        }
    }

    /// The operation after `with_index()`, and whether there is none that can
    /// use the indexes, so that the pairs have to be collected.
    fn with_index(&mut self) -> Option<(Op, bool)> {
        self.eat(RParen)?;
        match self.peek_method(ty::LIST) {
            Some(Map | Map2 | Fold | TryFold | FlatMap | KeepIf) => {
                Some((self.method(ty::LIST)?, false))
            }
            _ => Some((Map, true)),
        }
    }

    fn stride(&mut self, (v, t): Value, bound: Val, next: u16) -> Option<Value> {
        let step = self.typed(NAT, next)?;
        self.end_args()?;
        let zero = self.ssa.int(0);
        let one = self.ssa.int(1);
        let empty = self.ssa.binary(Bin::Eq, bound, zero, BOOL);
        let count = self.ssa.branch(empty, NAT, |s, empty| {
            if empty {
                return zero;
            }
            let last = s.binary(Bin::Sub, bound, one, NAT);
            let count = s.binary(Bin::Div, last, step, NAT);
            s.binary(Bin::Add, count, one, NAT)
        });
        let dst = self.ssa.host(Host::Array, &[zero, count], NUMS);
        let (header, i) = self.ssa.loop_start(count, zero, []);
        let at = self.ssa.binary(Bin::Mul, i, step, NAT);
        let x = self.read((v, t), at)?;
        self.ssa.store(dst, i, x.0);
        self.ssa.loop_end(header, i, []);
        self.list_with(dst, x)
    }

    fn extreme(&mut self, (v, t): Value, ty: Ty, bound: Val, op: Op, next: u16) -> Option<Value> {
        self.end_args()?;
        self.expect_method(ty::RESULT, OkOr)?;
        let fallback = self.typed(ty, next)?;
        self.end_args()?;
        let cmp = if op == Min { Bin::Lt } else { Bin::Gt };
        self.types.binary(cmp, ty, ty)?;
        let zero = self.ssa.int(0);
        let (header, i) = self.ssa.loop_start(bound, zero, [(fallback, ty)]);
        let x = self.read((v, t), i)?.0;
        let first = self.ssa.binary(Bin::Eq, i, zero, BOOL);
        let better = self.ssa.binary(cmp, x, i + 1, BOOL);
        let take = self.ssa.binary(Bin::Or, first, better, BOOL);
        let value = self.ssa.select(take, x, i + 1, ty);
        self.ssa.loop_end(header, i, [value]);
        Some((i + 1, ty))
    }

    fn get_item(&mut self, (v, t): Value, ty: Ty, bound: Val, op: Op, next: u16) -> Option<Value> {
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
        let tag = &self.frame.tokens[self.frame.at + 1];
        if matches!(self.kind(), EqEq | Ne)
            && tag.text(self.frame.file.source) == ty::OK
            && matches!(t, INTS..=NUMS | FLAGS)
        {
            return self.compare_item(v, ty, at, bound, next);
        }
        if self.peek_method(ty::RESULT) != Some(OkOr) {
            return self.found_item((v, t), at, bound);
        }
        self.expect_method(ty::RESULT, OkOr)?;
        let start = self.ssa.ssa().repr.len();
        let (fallback, u) = self.item_value((v, t), next)?;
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
        let value = self.with_items(val, ty, link);
        self.loaded(value)
    }

    /// The item at an index as a result.
    fn found_item(&mut self, list: Value, at: Val, bound: Val) -> Option<Value> {
        // Only a fallback says what an empty list would hold.
        (list.1 != EMPTY).then_some(())?;
        let test = self.ssa.binary(Bin::Lt, at, bound, BOOL);
        let yes = self.ssa.start();
        let item = self.read(list, at)?;
        let found = self.succeed(item, FAILED)?;
        let no = self.ssa.start();
        let missing = self.missing();
        self.join(test, (yes, found), (no, missing))
    }

    fn compare_item(&mut self, v: Val, ty: Ty, at: Val, bound: Val, next: u16) -> Option<Value> {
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
        Some((result, BOOL))
    }
}

// A traversal can combine a list with its indices, another list or whole blocks.
#[derive(Clone, Copy, Default)]
struct Input {
    list: Value,
    bound: Val,
    indexed: bool,
    zipped: Option<Value>,
    other: Option<Value>,
    block_width: Option<Val>,
    /// The items go to a list, because no operation follows that can take them.
    collect: bool,
}

// The values that cross a loop edge, plus storage to reclaim at the end of a step.
struct Loop {
    header: BlockId,
    i: Val,
    bound: Val,
    zero: Val,
    acc: Value,
    record: Option<Ty>,
    output: Option<Val>,
    checkpoint: Option<Val>,
    rows: Option<(usize, Val, usize)>,
    /// The buffer of standard input and the line that this step reads.
    input: Option<(Val, Val)>,
}

impl Front<'_, '_> {
    fn pipeline(&mut self, mut input: Input, ty: Ty, op: Op, next: u16) -> Option<Value> {
        let zero = self.ssa.int(0);
        let op = self.inputs_for_loop(&mut input, op, next)?;
        let (op, init, wanted) = self.loop_seed(op, ty, zero, next)?;
        let output = op.length().map(|length| {
            let dst = self.ssa.host(Host::Array, &[zero, input.bound], NUMS);
            if op != Map && matches!(length, Length::Input | Length::Minimum) {
                self.set_length(dst, Local(input.bound));
            }
            dst
        });

        let body = self.begin_loop(init, op, input.bound, zero, output, None)?;
        let acc = self.loop_value(&body);
        let x = self.loop_item(input, op, body.i)?;
        if input.collect {
            let x = self.stored(x)?;
            return self.finish_fusion(&body, x, Map, vec![]);
        }
        match op {
            Map | KeepIf | Sum => return self.fuse(&body, x, op, next),
            Count | Any | All | FindIndex | KeepWhile => {
                return self.search(&body, x, op, wanted, init, next);
            }
            _ => (),
        }
        let result = match op {
            Sort | Reverse => x,
            Map2 => {
                let y = self.read(input.other?, body.i)?;
                self.apply(&[x, y], next)?
            }
            _ => self.step_result(op, acc, x, next)?,
        };
        self.end_args()?;

        match (op, output) {
            (TryFold, _) => self.try_fold(&body, result),
            (Attempt, Some(dst)) => self.try_map(&body, dst, result),
            (Sort | SortOn, Some(dst)) => self.sort(&body, input.list, dst, result),
            (_, Some(dst)) => self.collect_loop(&body, op, dst, result),
            _ => self.finish_fold(&body, result),
        }
    }

    fn step_result(&mut self, op: Op, acc: Value, x: Value, next: u16) -> Option<Value> {
        match op {
            Times => self.apply(&[acc], next),
            FoldRight => self.apply(&[x, acc], next),
            SortOn | TryEach | FlatMap | Attempt => self.apply(&[x], next),
            _ => self.apply(&[acc, x], next),
        }
    }

    fn blocks(&mut self, mut input: Input, ty: Ty, next: u16) -> Option<Value> {
        matches!(input.list.1, INTS..=END_LIST | TEXTS).then_some(())?;
        let width = self.typed(NAT, next)?;
        self.end_args()?;
        let Some(op) = self.each_block() else {
            let def = self.library_def(crate::standard::lookup(ty::LIST, "blocks")?)?;
            return self.invoke_values(def, &[input.list, (width, NAT)]);
        };
        input.bound = self.ssa.binary(Bin::Div, input.bound, width, NAT);
        input.block_width = Some(width);
        self.pipeline(input, ty, op, next)
    }

    /// The operation on the whole blocks, as in `.complete.map(`.
    fn each_block(&mut self) -> Option<Op> {
        let start = self.frame.at;
        let op = self.eat(Dot).and_then(|()| {
            (self.take(Ident)? == "complete").then_some(())?;
            self.method(ty::LIST)
        });
        if !matches!(op, Some(Fold | Map | FlatMap)) {
            self.frame.at = start;
            return None;
        }
        op
    }

    fn inputs_for_loop(&mut self, input: &mut Input, mut op: Op, next: u16) -> Option<Op> {
        while matches!(op, Zip | Map2) {
            let other = self.expr(next)?;
            let (p, u) = self.materialize(other);
            let u = self.types.root(u);
            matches!(u, INTS..=END_LIST | TEXTS).then_some(())?;
            let n = self.bound(p);
            let bound = input.bound;
            let test = self.ssa.binary(Bin::Lt, n, bound, BOOL);
            input.bound = self.ssa.select(test, n, bound, NAT);
            if op == Zip {
                self.end_args()?;
                input.zipped = Some((p, u));
                let next = self.peek_method(ty::LIST);
                input.collect = !matches!(next, Some(Fold | Map | Map2 | FlatMap));
                if input.collect {
                    return Some(Map);
                }
                op = self.method(ty::LIST)?;
            } else {
                self.eat(Comma)?;
                input.other = Some((p, u));
                break;
            }
        }
        Some(op)
    }

    fn loop_seed(
        &mut self,
        mut op: Op,
        ty: Ty,
        zero: Val,
        next: u16,
    ) -> Option<(Op, Value, Option<Val>)> {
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
                match t {
                    // Give the loop a result whose payload the step can determine.
                    FAILED => self.boxed(x)?,
                    // Only a fold keeps a state in several words.
                    PAIR | TUPLE if matches!(op, TryFold | RunningFold | MapWithState) => {
                        self.boxed(x)?
                    }
                    // A step must return a result, so its list can't stay open.
                    _ if op == TryFold && self.types.root(t) == EMPTY => (v, NUMS),
                    _ => (v, t),
                }
            }
            Reverse | Sort | SortOn | Map2 | Count | TryEach | Attempt | Map | FlatMap | KeepIf
            | KeepWhile => (zero, U64),
            Sum => (zero, ty),
            All | Any => (self.ssa.bind(Inst::Num(i64::from(op == All)), BOOL), BOOL),
            _ => return None,
        };
        Some((op, init, wanted))
    }

    fn begin_loop(
        &mut self,
        init: Value,
        op: Op,
        bound: Val,
        zero: Val,
        output: Option<Val>,
        stream: Option<Val>,
    ) -> Option<Loop> {
        let folding = matches!(op, Fold | FoldRight | Times);
        let base = self.members.len();
        let record = self.record_seed(init, op);
        match init.1 {
            _ if record.is_some() => {
                self.record_members(init.0, init.1)?;
            }
            PAIR | TUPLE | TRY_PAIR if !folding || init.1 == TRY_PAIR => return None,
            TUPLE if self.kind() != Bar => return None,
            PAIR | TUPLE => self.members.extend_from_within(self.components(init.0)),
            _ => self.members.push(Member {
                value: init,
                width: 1,
            }),
        }
        let dynamic = init.1 == TUPLE || op == TryEach || record.is_some() || stream.is_some();
        let checkpoint = self.restores(base, dynamic).then(|| self.ssa.checkpoint());
        let rows = self.row_slot(&self.members[base..]).filter(|_| folding);
        let (header, i) = self.loop_header(base, (bound, zero, stream), rows.is_some(), init);
        let line = i + 1 + (self.members.len() - base);
        let rows = rows.map(|slot| (slot, self.ssa.checkpoint(), self.ssa.row_updates));
        let acc = if record.is_some() {
            (Val::new(base), TUPLE)
        } else if self.members.len() == base + 1 {
            self.members.pop()?.value
        } else {
            (Val::new(base), init.1)
        };
        Some(Loop {
            header,
            i,
            bound,
            zero,
            acc,
            record,
            output,
            checkpoint,
            rows,
            input: stream.map(|s| (s, line)),
        })
    }

    // Splitting an existing pointer can force us to rebuild it on every call.
    // Keep the fields if the seed is local or the lambda unpacks its state.
    fn record_seed(&self, (v, t): Value, op: Op) -> Option<Ty> {
        matches!(op, Fold | FoldRight | Times).then_some(())?;
        self.flat_record(t)?;
        (self.kind() == Bar).then_some(())?;
        let first = self.frame.tokens.get(self.frame.at + 1)?;
        let unpacked = op != FoldRight && first.kind == faun_syntax::lex::Kind::LBrace;
        (unpacked || self.ssa.fields(v).is_some()).then_some(t)
    }

    // A lambda sees a record. The loop carries its scalar fields like a tuple.
    fn record_members(&mut self, v: Val, t: Ty) -> Option<Value> {
        let start = self.members.len();
        let fields = self.fields(t)?;
        for (i, &(_, ty)) in fields.iter().enumerate() {
            let value = (self.ssa.field(v, i, ty), ty);
            self.members.push(Member { value, width: 0 });
        }
        self.members[start].width = crate::ssa::narrow(fields.len());
        Some((Val::new(start), TUPLE))
    }

    fn loop_value(&mut self, body: &Loop) -> Value {
        let Some(t) = body.record else {
            return body.acc;
        };
        let slots = &self.members[self.components(body.acc.0)];
        (self.ssa.record(slots.iter().map(|m| m.value.0), 0, t), t)
    }

    /// Whether each step can free what it allocated. Only the collector can
    /// free values that link to others of their type.
    fn restores(&mut self, base: usize, mut dynamic: bool) -> bool {
        let mut linked = false;
        for i in base..self.members.len() {
            let t = self.types.open(self.members[i].value.1);
            self.members[i].value.1 = t;
            let layout = self.types.layout(t);
            dynamic |= matches!(layout, RECORD..=ROWS | EMPTY);
            linked |= self.is_linked(layout);
        }
        dynamic && !linked
    }

    fn row_slot(&self, slots: &[Member]) -> Option<usize> {
        let (v, slot) = match slots {
            [x] if x.value.1 == ROWS => (x.value.0, 1),
            [x, y] if x.value.1 == ROWS && self.scalar(y.value.1) => (x.value.0, 1),
            [x, y] if y.value.1 == ROWS && self.scalar(x.value.1) => (y.value.0, 2),
            _ => return None,
        };
        empty_rows(self.ssa.ssa(), v).then_some(slot)
    }

    fn loop_header(
        &mut self,
        base: usize,
        (bound, zero, stream): (Val, Val, Option<Val>),
        rows: bool,
        init: Value,
    ) -> (BlockId, Val) {
        let slots = base..self.members.len();
        if rows {
            for k in slots.clone() {
                let (v, t) = self.members[k].value;
                if t == ROWS {
                    self.members[k].value.0 = self.ssa.host(Host::CopyList, &[v], t);
                }
            }
        }
        let line = stream.map(|s| self.next_line(s));
        let start = line.map_or(zero, |l| l.1);
        let carried = self.members[base..].iter().map(|m| m.value);
        let carried = carried.chain(line.map(|l| (l.0, TEXT)));
        let (header, i) = self.ssa.loop_start(bound, start, carried);
        for (n, k) in slots.enumerate() {
            let slot = i + 1 + n;
            let t = self.types.root(self.members[k].value.1);
            let source = if init.1 == PAIR {
                self.members[init.0.index() + n].value.0
            } else {
                init.0
            };
            if init.1 != TUPLE && self.open(source, t) {
                self.item(source, t);
                self.with_items(slot, t, self.link(source));
            }
            self.members[k].value.0 = slot;
        }
        (header, i)
    }

    fn loop_item(&mut self, input: Input, op: Op, i: Val) -> Option<Value> {
        let (v, t) = input.list;
        let at = if matches!(op, FoldRight | Reverse) {
            let one = self.ssa.int(1);
            let end = self.ssa.binary(Bin::Sub, input.bound, one, U64);
            self.ssa.binary(Bin::Sub, end, i, U64)
        } else {
            i
        };
        let mut x = if let Some(width) = input.block_width {
            let offset = self.ssa.binary(Bin::Mul, i, width, U64);
            let block = self.ssa.host(Host::Sublist, &[v, offset, width], t);
            self.with_items(block, t, self.link(v))
        } else if t == NAT {
            (at, NAT)
        } else {
            self.read((v, t), at)?
        };
        if let Some(list) = input.zipped {
            let second = self.read(list, i)?;
            x = self.pair(x, second)?;
        }
        if input.indexed {
            x = self.pair((i, NAT), x)?;
        }
        Some(x)
    }

    fn fuse(&mut self, body: &Loop, mut x: Value, mut op: Op, mut next: u16) -> Option<Value> {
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
            self.list_type(ty)?;
        }
        let x = if op == Sum {
            (x.0, ty)
        } else {
            self.stored((x.0, ty))?
        };
        self.finish_fusion(body, x, op, filters)
    }

    fn finish_fusion(
        &mut self,
        body: &Loop,
        (x, ty): Value,
        op: Op,
        filters: Vec<(Val, BlockId)>,
    ) -> Option<Value> {
        let filtered = !filters.is_empty();
        let mut step = if op == Sum {
            self.types.scalar(ty)?;
            self.end_args()?;
            if let Some(dst) = body.output {
                // Drop the tentative array allocation just before the loop.
                self.ssa.remove_last(body.header, dst);
            }
            self.ssa.refine(body.acc.0, ty);
            self.ssa.binary(Bin::Add, body.acc.0, x, ty)
        } else if filtered {
            self.ssa.store(body.output?, body.acc.0, x);
            let one = self.ssa.int(1);
            self.ssa.binary(Bin::Add, body.acc.0, one, U64)
        } else {
            self.set_length(body.output?, Local(body.bound));
            self.ssa.store(body.output?, body.i, x);
            body.acc.0
        };
        for (test, yes) in filters.into_iter().rev() {
            let no = self.ssa.start();
            let ty = if op == Sum { ty } else { U64 };
            step = self.ssa.join(test, (yes, [step]), (no, [body.acc.0]), [ty]);
        }
        self.ssa.loop_end(body.header, body.i, [step]);
        if op == Sum {
            return Some((body.acc.0, ty));
        }
        if filtered {
            let length = self.ssa.int(-1);
            self.ssa.store(body.output?, length, body.acc.0);
        }
        self.list_with(body.output?, (x, ty))
    }

    fn search(
        &mut self,
        body: &Loop,
        x: Value,
        op: Op,
        wanted: Option<Val>,
        init: Value,
        next: u16,
    ) -> Option<Value> {
        let test = if let Some(y) = wanted {
            self.ssa.binary(Bin::Eq, x.0, y, BOOL)
        } else {
            let (test, ty) = self.apply(&[x], next)?;
            self.types.unify(ty, BOOL)?;
            test
        };
        self.end_args()?;
        if op == Count {
            let n = self.ssa.binary(Bin::Add, body.acc.0, test, U64);
            self.ssa.loop_end(body.header, body.i, [n]);
            return Some((body.acc.0, NAT));
        }
        // A short-circuit stops the loop by setting the index to its bound.
        let one = self.ssa.int(1);
        let advance = self.ssa.binary(Bin::Add, body.i, one, U64);
        let yes = self.ssa.start();
        let (a, b) = match op {
            KeepWhile => ([advance, advance], [body.bound, body.i]),
            FindIndex => ([body.bound, body.i], [advance, init.0]),
            Any => ([body.bound, test], [advance, test]),
            _ => ([advance, test], [body.bound, test]),
        };
        let no = self.ssa.start();
        let step = self.ssa.join(test, (yes, a), (no, b), [U64, init.1]);
        self.ssa.loop_jump(body.header, step, [step + 1]);
        Some(body.acc)
    }

    fn try_fold(&mut self, body: &Loop, result: Value) -> Option<Value> {
        let ty = self.types.root(result.1);
        let state = self.state(body.acc, (result.0, payload(ty)?))?;
        (crate::check::result(self.types.root(state))? == ty).then_some(())?;
        let failed = self.succeeds(result.0, false);
        let one = self.ssa.int(1);
        let advanced = self.ssa.binary(Bin::Add, body.i, one, U64);
        let step = self.ssa.select(failed, body.bound, advanced, U64);
        if let Some(mark) = body.checkpoint {
            self.restore(mark, result, (body.zero, U64));
        }
        self.ssa.loop_jump(body.header, step, [result.0]);
        Some((body.acc.0, ty))
    }

    /// Collect the values until a result is an error.
    fn try_map(&mut self, body: &Loop, dst: Val, result: Value) -> Option<Value> {
        let (v, t) = self.boxed(result)?;
        self.payload(t)?;
        let one = self.ssa.int(1);
        let advanced = self.ssa.binary(Bin::Add, body.i, one, U64);
        let test = self.succeeds(v, true);
        let yes = self.ssa.start();
        let value = self.success((v, t))?;
        let value = self.stored(value)?;
        self.ssa.store(dst, body.i, value.0);
        let no = self.ssa.start();
        let length = self.ssa.int(-1);
        self.ssa.store(dst, length, body.i);
        let next = ((yes, [advanced, body.zero]), (no, [body.bound, one]));
        let step = self.ssa.join(test, next.0, next.1, [U64, U64]);
        self.ssa.loop_jump(body.header, step, [step + 1]);

        let test = self.ssa.binary(Bin::Eq, body.acc.0, body.zero, BOOL);
        let yes = self.ssa.start();
        let list = self.list_with(dst, value)?;
        let list = self.succeed(list, FAILED)?;
        let no = self.ssa.start();
        let missing = self.missing();
        self.join(test, (yes, list), (no, missing))
    }

    fn sort(&mut self, body: &Loop, (v, t): Value, dst: Val, result: Value) -> Option<Value> {
        let key = self.types.root(result.1);
        if !integer(key) && !variable(key) {
            self.types.fix(key)?;
            let keys = self.collect_loop(body, Map, dst, result)?;
            let def = self.library_def(crate::standard::lookup("list", "sort_by_keys")?)?;
            return self.invoke_values(def, &[(v, t), keys]);
        }
        let sort = if matches!(key, U8 | U16 | U32 | U64) {
            Host::Sort
        } else {
            if key != INT {
                self.types.unify(key, NAT)?;
            }
            Host::SortNumbers
        };
        self.ssa.store(dst, body.i, result.0);
        self.ssa.loop_end(body.header, body.i, [body.i + 1]);
        let sorted = self.ssa.host(sort, &[v, dst], t);
        self.set_length(sorted, Local(body.bound));
        Some(self.with_items(sorted, t, self.link(v)))
    }

    fn collect_loop(&mut self, body: &Loop, op: Op, dst: Val, result: Value) -> Option<Value> {
        if op == MapWithState {
            (result.1 == PAIR).then_some(())?;
            let (state, value) = self.parts(result.0);
            let value = self.stored(value)?;
            let ty = self.state(body.acc, state)?;
            self.ssa.store(dst, body.i, value.0);
            let (_, list) = self.list_with(dst, value)?;
            if let Some(mark) = body.checkpoint
                && !matches!(list, RECORDS..=END_LIST | TEXTS)
            {
                self.restore(mark, (state.0, ty), (body.zero, U64));
            }
            self.ssa.loop_end(body.header, body.i, [state.0]);
            return self.pair((body.i + 1, ty), (dst, list));
        }
        let result = if op == RunningFold {
            self.boxed(result)? // It's also the next state.
        } else {
            self.stored(result)?
        };
        let mut ty = self.types.root(result.1);
        self.ssa.store(dst, body.i, result.0);
        if op == RunningFold {
            ty = self.state(body.acc, result)?;
            self.ssa.loop_end(body.header, body.i, [result.0]);
        } else {
            self.ssa.loop_end(body.header, body.i, [body.i + 1]);
        }
        if op == FlatMap {
            matches!(ty, INTS..=END_LIST | TEXTS).then_some(())?;
            let list = self.ssa.host(Host::Flatten, &[dst], ty);
            return Some(self.with_items(list, ty, self.link(result.0)));
        }
        self.list_with(dst, (result.0, ty))
    }

    fn finish_fold(&mut self, body: &Loop, mut result: Value) -> Option<Value> {
        if let Some(t) = body.record {
            self.types.unify(t, result.1)?;
            result = self.record_members(result.0, t)?;
        }
        let result = self.agree(body.acc, result)?;
        if matches!(body.acc.1, PAIR | TUPLE) {
            (result.1 == body.acc.1).then_some(())?;
            let next = self.components(result.0);
            let current = self.components(body.acc.0);
            (current.len() == next.len()).then_some(())?;
            for (x, y) in current.zip(next.clone()) {
                let (start, end) = (self.members[x], self.members[y]);
                (start.width == end.width).then_some(())?;
                self.members[x].value.1 = self.state(start.value, end.value)?;
            }
            if let Some(mark) = body.checkpoint {
                let zero = (body.zero, U64);
                let (x, y) = if result.1 == PAIR {
                    self.parts(result.0)
                } else {
                    (zero, zero)
                };
                self.restore_fold(body, mark, x, y);
            }
            let args = self.members[next].iter().map(|m| m.value.0).collect();
            self.step(body, args);
            return Some(self.loop_value(body));
        }
        (!matches!(result.1, PAIR | TRY_PAIR | TUPLE)).then_some(())?;
        let ty = self.state(body.acc, result)?;
        if let Some(mark) = body.checkpoint {
            self.restore_fold(body, mark, result, (body.zero, U64));
        }
        self.step(body, vec![result.0]);
        Some((body.acc.0, ty))
    }

    /// End a step of a fold with the next state.
    fn step(&mut self, body: &Loop, mut state: Vec<Val>) {
        let Some((stream, _)) = body.input else {
            return self.ssa.loop_end(body.header, body.i, state);
        };
        let (line, done) = self.next_line(stream);
        state.push(line);
        self.ssa.loop_jump(body.header, done, state);
    }

    /// Fold over the lines of standard input, or collect them in a list.
    /// Return the state and what `next_line` returned after the last line.
    pub(super) fn fold_lines(&mut self, stream: Val, op: Op, next: u16) -> Option<(Value, Val)> {
        let zero = self.ssa.int(0);
        let one = self.ssa.int(1);
        let init = if op == ReadLines {
            (self.ssa.literal([], TEXTS), TEXTS)
        } else {
            self.loop_seed(Fold, NAT, zero, next)?.1
        };
        // The index is whether there are no more lines.
        let body = self.begin_loop(init, Fold, one, zero, None, Some(stream))?;
        let line = (body.input?.1, TEXT);
        let state = self.loop_value(&body);
        let result = if op == ReadLines {
            self.append(state, line)?
        } else {
            self.apply(&[state, line], next)?
        };
        self.eat(Comma);
        Some((self.finish_fold(&body, result)?, line.0))
    }

    fn restore_fold(&mut self, body: &Loop, mark: Val, x: Value, y: Value) {
        let Loop {
            header, i, rows, ..
        } = *body;
        if let Some((slot, step, before)) = rows
            && let (table, other) = if slot == 1 { (x, y) } else { (y, x) }
            && self.scalar(other.1)
            && matches!(item(self.types.layout(table.1)), Some(INTS..=FLAGS))
            && let updates = self.ssa.row_updates - before
            && updates > 0
            && self.ssa.ssa().blocks.len() == header.index() + 2 + 3 * updates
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

    // The type of a loop's state after a step.
    fn state(&mut self, (slot, start): Value, next: Value) -> Option<Ty> {
        let (t, link) = self.either((slot, start), next)?;
        self.ssa.refine(slot, t);
        self.with_items(slot, t, link);
        Some(t)
    }

    /// Whether a value contains a list whose items are pointers.
    fn nested(&self, t: Ty) -> bool {
        let fields = self.fields(t).filter(|_| t <= END_RECORD);
        t == TEXTS
            || inner(t).is_some_and(|(list, layers)| layers > 0 || list > FLAGS)
            || fields.is_some_and(|fs| fs.iter().any(|f| self.nested(f.1)))
    }

    fn restore(&mut self, mark: Val, x: Value, y: Value) {
        // A list that starts empty can end up with values for the collector.
        let layouts = [x, y].map(|v| self.types.layout(v.1));
        if layouts.iter().any(|&t| self.is_linked(t)) {
            return self.ssa.start_with(mark, Host::Collects);
        }
        // Tracing a list that a step updates in place can take longer than
        // the step.
        if layouts.iter().any(|&t| self.nested(t)) {
            self.ssa.start_with(mark, Host::Mark);
            let shapes = layouts.map(|t| self.ssa.int(super::records::shape(t)));
            let args = [mark, x.0, y.0, shapes[0], shapes[1]];
            self.ssa.host(Host::Reclaim, &args, U64);
            return;
        }
        for (v, t) in [x, y] {
            let t = self.types.layout(t);
            let shape = super::records::shape(t);
            if shape > 1 {
                let kind = self.ssa.int(shape);
                self.ssa.host(Host::Keep, &[v, kind], U64);
            }
        }
        self.ssa.host(Host::Restore, &[mark, x.0, y.0], U64);
    }

    pub(super) fn apply<const N: usize>(&mut self, args: &[Value; N], next: u16) -> Option<Value> {
        let outer = std::mem::take(&mut self.attempts);
        // What a step reads doesn't hold after the loop.
        let known = self.known.len();
        self.frame.inline += 1;
        let value = self.applied(args, next)?;
        self.frame.inline -= 1;
        self.known.truncate(known);
        self.attempted(value, outer)
    }

    fn applied<const N: usize>(&mut self, args: &[Value; N], next: u16) -> Option<Value> {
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
                return self.methods(*v, next);
            }
            if let Some(c) = self.constructor() {
                return self.construct_from(c, args);
            }
        }
        if self.kind() == TypeIdent {
            return self.referenced(args, next);
        }
        let name = self.take(Ident)?;
        let (Arg::Callback(def), _) = self.argument_named(name)? else {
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
        let (id, t) = self.instance(def, &mut types)?;
        self.invoke(id, t, base)
    }
}

// A shallow copy owns every nonempty row when all the rows start empty.
fn empty_rows(f: &Ssa, v: Val) -> bool {
    let def = |v| f.code.iter().rev().find(|x| x.0 == v).map(|x| x.1);
    matches!(def(v), Some(Inst::Host(Host::RepeatWord, a))
        if matches!(def(f.args(a)[0]), Some(Inst::Literal(i, j)) if i == j))
}

// Every straight-line update adds three blocks. If those account for
// the entire body, each read and write uses the same checked index.
// Prove that the updates form one chain and no old row or table escapes.
fn append_rows(f: &mut Ssa, header: BlockId, mut table: Val, out: Val, one: Val) -> Option<()> {
    let start = header.index() + 1;
    let mut from = f.blocks[start].range().start;
    let mut edits = Vec::new();
    for arm in (start + 1..f.blocks.len()).step_by(3) {
        let yes = &f.blocks[arm];
        let (
            End::Jump(_, pass),
            [
                (row, Inst::Read(source, _)),
                middle @ ..,
                (copy, Inst::Host(Host::CopyList, args)),
                (new, Inst::Host(Host::Append, append)),
            ],
        ) = (yes.end, &f.code[yes.range()])
        else {
            return None;
        };
        (*source == table
            && f.args(*args) == [*row]
            && f.args(*append)[0] == *copy
            && f.args(pass) == [*new])
        .then_some(())?;
        let prefix = &f.code[from..yes.range().start];
        let unique = |code| unshared(f, code, *row, table);
        (unique(prefix) && unique(middle) && f.repr[table.index()] == f.repr[out.index()])
            .then_some(())?;
        from = f.blocks[arm + 2].range().start + 2;
        let (next, Inst::Host(Host::SetWord, set)) = f.code[from - 1] else {
            return None;
        };
        edits.push((table, *append, pass, set));
        table = next;
    }
    (out == table && from == f.code.len()).then_some(())?;
    apply_row_edits(f, start, edits, one);
    Some(())
}

fn unshared(f: &Ssa, code: &[(Val, Inst)], row: Val, table: Val) -> bool {
    let layout = f.repr[table.index()];
    code.iter().all(|&(_, op)| {
        let mut shared = false;
        if !matches!(op, Inst::Length(_)) {
            op.inputs(&f.operands, |v| {
                shared |= v == row || f.repr.get(v.index()) == Some(&layout);
            });
        }
        !shared
    })
}

fn apply_row_edits(f: &mut Ssa, start: usize, edits: Vec<(Val, Args, Args, Args)>, one: Val) {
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
        let args = f.arguments([row, one]);
        f.code[k + 1].1 = Inst::Host(Host::Keep, args);
        f.repr[f.code[k + 1].0.index()] = Repr::of(U64);
        f.blocks[yes + 2].code.start += 1;
        f.operands[set.range().start] = old;
    }
}
