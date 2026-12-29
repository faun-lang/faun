//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Front, Length::Local, Value, pairs::Member};
use crate::check::{
    BOOL, EMPTY, END_LIST, END_RECORD, END_RECORDS, F64, FAILED, FLAGS, INT, INTS, LAST, LONGS,
    NAT, NATS, NUM, NUMS, PAIR, RANGE, RECORD, RECORDS, ROWS, STRIDE, TEXT, TEXTS, TRY_NAT,
    TRY_PAIR, TUPLE, Ty, Types, U8, U16, U32, U64, inner, integer, leaf, numerals, payload,
    variable,
};
use crate::ssa::{Bin, Block, BlockId, End, Host, Inst, Repr, Val};
#[allow(clippy::enum_glob_use, reason = "one arm for each operation")]
use crate::standard::Op::*;
use crate::standard::{Length, Op, ty};
use faun_syntax::ast::Arrow;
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
    // On an unknown parameter each member has one signature. Only repeated
    // members need the equalities left by arithmetic in the body.
    pub(super) fn check_bounds(&mut self) -> Option<()> {
        let bounds = &self.ssa.bounds;
        let mut roots = None;
        for (i, &(a, op, state)) in bounds.iter().enumerate() {
            for &(b, method, other) in &bounds[..i] {
                if op == method && state != other {
                    let links = roots.get_or_insert_with(|| self.receivers());
                    let key = source(links, a);
                    if key.index() < self.frame.arity && source(links, b) == key {
                        self.types.operand(state, other)?;
                        break;
                    }
                }
            }
        }
        Some(())
    }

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
        let x = self.read_item(v, at, ty)?;
        let x = self.with_items(x, ty, self.link(v));
        self.share_errors(v, x.0);
        self.loaded(x)
    }

    /// How many words an item takes in a list, unless it takes a pointer or less.
    fn packed(&mut self, t: Ty) -> Option<u8> {
        let t = self.types.layout(t);
        self.types.width(t)
    }

    /// The types of a record's fields.
    fn field_types(&mut self, t: Ty) -> Option<Vec<Ty>> {
        let layout = self.types.layout(t);
        let fields = self.fields(layout)?.iter().enumerate();
        Some(fields.map(|(i, f)| self.field_type(t, i, f.1).0).collect())
    }

    /// Read an item of a known type.
    pub(super) fn read_item(&mut self, list: Val, at: Val, ty: Ty) -> Option<Val> {
        let Some(n) = self.packed(ty) else {
            return Some(self.ssa.read(list, at, ty));
        };
        let first = self.ssa.first_word(at, n);
        let start = self.inputs.len();
        for (i, t) in (0..).zip(self.field_types(ty)?) {
            let x = self.ssa.read_field(list, first, i, t);
            self.inputs.push(x);
        }
        Some(self.ssa.record(self.inputs.drain(start..), ty))
    }

    /// Write an item to a private list, at an index that is in range.
    pub(super) fn store(&mut self, list: Val, at: Val, x: Value) -> Option<()> {
        self.store_changes(list, at, x, None)
    }

    /// Write the fields that differ from those of `old`, which was there.
    fn store_changes(&mut self, list: Val, at: Val, (x, t): Value, old: Option<Val>) -> Option<()> {
        let Some(n) = self.packed(t) else {
            self.ssa.store(list, at, x);
            return Some(());
        };
        let first = self.ssa.first_word(at, n);
        for (i, ty) in self.field_types(t)?.into_iter().enumerate() {
            let field = self.ssa.field(x, i, ty);
            if old.is_none_or(|old| self.ssa.field(old, i, ty) != field) {
                self.ssa.store_field(list, first, i.try_into().ok()?, field);
            }
        }
        Some(())
    }

    /// Put an item before a list.
    pub(super) fn cons(&mut self, (x, item): Value, list: Val, t: Ty) -> Option<Val> {
        if self.packed(item).is_none() {
            return Some(self.ssa.host(Host::Cons, &[x, list], t));
        }
        let base = self.inputs.len();
        self.inputs.push(x);
        let one = self.array(base, t)?;
        Some(self.ssa.host(Host::Concat, &[one, list], t))
    }

    /// The item of a list, or `fallback` if a test is true. Only that arm needs
    /// what comes after `start`.
    fn read_unless(
        &mut self,
        missing: Val,
        ((list, t), at): (Value, Val),
        (fallback, ty): Value,
        start: usize,
    ) -> Option<Val> {
        if t == RANGE || self.packed(ty).is_none() {
            return Some(self.ssa.branch(missing, ty, |s, missing| {
                if missing {
                    if matches!(ty, RECORD..=END_RECORD) && fallback.index() >= start {
                        s.sink_record(fallback);
                    }
                    fallback
                } else if t == RANGE {
                    at
                } else {
                    s.read(list, at, ty)
                }
            }));
        }
        let types = self.field_types(ty)?;
        let yes = self.ssa.start();
        let other = self.fields_of((fallback, ty))?;
        let yes = (yes, self.ssa.fields(other)?);
        let no = self.ssa.start();
        let x = self.read_item(list, at, ty)?;
        let no = (no, self.ssa.fields(x)?);
        Some(self.ssa.join_record(missing, yes, no, types, ty))
    }

    fn index(&mut self, list: Val, next: u16) -> Option<Val> {
        let mark = self.ssa.mark();
        let at = self.expect_value(NAT, next)?;
        // Only specialization knows the index type of an inferred member.
        if list.index() >= self.frame.arity {
            self.ssa.fixed(at);
        }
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
        let link = if direct { item } else { link };
        // A use can decide the size of the items after the list is made.
        let link = if numerals(list) {
            self.types.open(link)
        } else {
            link
        };
        Some((list, link))
    }

    fn list_with(&mut self, v: Val, (x, t): Value) -> Option<Value> {
        let (list, link) = self.list_layout(t, self.link(x))?;
        self.ssa.refine(v, list);
        self.share_errors(x, v);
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
        // Without a signature, a record keeps its inferred field types.
        let link = if expected != NUM && Types::is_open(t) {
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
        let list = if self.packed(t).is_some() {
            self.repeat_record((v, t), n)?
        } else {
            self.ssa.host(Host::RepeatWord, &[v, n], NUMS)
        };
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
        if name == "prepend" && self.types.root(v.1) == EMPTY {
            // The new item decides the type of the list.
            let x = self.item_value(v, next)?;
            self.end_args()?;
            let (item, link) = self.with(v, x)?;
            let (t, link) = self.list_layout(item, link)?;
            let list = self.cons(x, v.0, t)?;
            return Some(self.with_items(list, t, link));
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
        let last = self.ssa.binary(Bin::Ne, count, zero, BOOL);
        let size = self.ssa.binary(Bin::Sub, size, last, U64);
        let all = self.ssa.host(Host::Array, &[zero, size], t);
        self.with_items(all, t, link);
        let (header, i) = self.ssa.loop_start(count, zero, []);
        let (piece, _) = self.read((v, t), i)?;
        let at = self.ssa.binary(Bin::Mul, i, two, U64);
        self.ssa.store(all, at, piece);
        let after = self.ssa.binary(Bin::Add, at, one, U64);
        let more = self.ssa.binary(Bin::Lt, after, size, BOOL);
        let yes = self.ssa.start();
        self.ssa.store(all, after, separator.0);
        let no = self.ssa.start();
        self.ssa.join(more, (yes, []), (no, []), []);
        self.ssa.loop_end(header, i, []);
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
            let copy = self.ssa.int(1);
            let update = self.ssa.host(Host::Swap, &[v, i, j, copy], t);
            return Some(self.with_items(update, t, self.link(v)));
        }
        let x = self.item_value((v, t), next)?;
        self.end_args()?;
        self.append((v, t), x)
    }

    fn append(&mut self, (v, t): Value, x: Value) -> Option<Value> {
        let (item, link) = self.with((v, t), x)?;
        let (t, link) = self.list_layout(item, link)?;
        let copy = self.ssa.int(1);
        if self.packed(x.1).is_some() {
            // Make room for the record, then write its fields there.
            let end = self.bound(v);
            let update = self.ssa.host(Host::Append, &[v, copy, copy], t);
            self.store(update, end, x)?;
            self.ssa.taken = Some((v, self.ssa.block(), end));
            return Some(self.with_items(update, t, link));
        }
        let update = self.ssa.host(Host::Append, &[v, x.0, copy], t);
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
        let at = self.index(v, next)?;
        self.eat(Comma)?;
        if matches!(t, RECORDS..=END_RECORDS)
            && let Some(item) = self.item(v, t)
            && self.packed(item).is_some()
        {
            return self.change_record((v, t), at, item, op, next);
        }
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
        let found = if op == Replace {
            Some(self.replaced((v, t), at, (x, item), link)?)
        } else {
            None
        };
        let t = self.list_type(item)?;
        let copy = self.ssa.int(1);
        let new = self.ssa.host(Host::SetWord, &[v, at, x, copy], t);
        let new = self.with_items(new, t, link);
        found.map_or(Some(new), |old| self.pair(old, new))
    }

    fn change_record(
        &mut self,
        (v, t): Value,
        at: Val,
        item: Ty,
        op: Op,
        next: u16,
    ) -> Option<Value> {
        let x = if op == Update {
            None
        } else {
            let x = self.item_value((v, t), next)?;
            self.with((v, t), x)?;
            self.end_args()?;
            Some(self.fields_of((x.0, item))?)
        };
        let found = match x {
            Some(x) if op == Replace => Some(self.replaced((v, t), at, (x, item), NUM)?),
            _ => None,
        };
        let length = self.bound(v);
        let test = self.ssa.binary(Bin::Lt, at, length, BOOL);
        let yes = self.ssa.start();
        let (new, old) = if let Some(x) = x {
            (x, None)
        } else {
            let old = self.read((v, t), at)?;
            let new = self.apply(&[old], next)?;
            let new = self.like(new, old.1)?;
            self.with((v, t), new)?;
            self.end_args()?;
            (new.0, Some(old.0))
        };
        let list = self.ssa.host(Host::Private, &[v], t);
        self.store_changes(list, at, (new, item), old)?;
        let no = self.ssa.start();
        let list = self.ssa.join(test, (yes, [list]), (no, [v]), [t]);
        self.ssa.taken = Some((v, self.ssa.block(), length));
        found.map_or(Some((list, t)), |old| self.pair(old, (list, t)))
    }

    fn repeat_record(&mut self, (v, t): Value, count: Val) -> Option<Val> {
        let x = self.fields_of((v, t))?;
        let zero = self.ssa.int(0);
        let list = self.ssa.host(Host::Array, &[zero, count], NUMS);
        let (header, i) = self.ssa.loop_start(count, zero, []);
        self.store(list, i, (x, t))?;
        self.ssa.loop_end(header, i, []);
        Some(list)
    }

    /// Read every field of a flat record now.
    fn fields_of(&mut self, (v, t): Value) -> Option<Val> {
        if self.ssa.fields(v).is_some() {
            return Some(v);
        }
        let fields = self.field_types(t)?.into_iter().enumerate();
        let values: Vec<_> = fields.map(|(i, t)| self.ssa.field(v, i, t)).collect();
        Some(self.ssa.record(values, t))
    }

    fn replaced(&mut self, list: Value, at: Val, (x, item): Value, link: Ty) -> Option<Value> {
        let n = self.bound(list.0);
        let test = self.ssa.binary(Bin::Ge, at, n, BOOL);
        let old = self.read_unless(test, (list, at), (x, item), usize::MAX)?;
        Some(self.with_items(old, item, link))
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
        self.store(dst, i, x)?;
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
            _ => self.index(v, next)?,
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
            return self.found_item((v, t), at, bound, op);
        }
        self.expect_method(ty::RESULT, OkOr)?;
        let start = self.ssa.ssa().repr.len();
        let (fallback, u) = self.item_value((v, t), next)?;
        let (ty, link) = self.with((v, t), (fallback, u))?;
        self.end_args()?;
        let test = self.ssa.binary(Bin::Ge, at, bound, BOOL);
        let val = self.read_unless(test, ((v, t), at), (fallback, ty), start)?;
        let value = self.with_items(val, ty, link);
        self.loaded(value)
    }

    /// The item at an index as a result.
    fn found_item(&mut self, list: Value, at: Val, bound: Val, op: Op) -> Option<Value> {
        // Only a fallback says what an empty list would hold.
        (list.1 != EMPTY).then_some(())?;
        let test = self.ssa.binary(Bin::Lt, at, bound, BOOL);
        let yes = self.ssa.start();
        let item = self.read(list, at)?;
        let found = self.succeed(item, FAILED)?;
        let no = self.ssa.start();
        let error = self.known_error(if op == Get { "OutOfBounds" } else { "Empty" });
        self.join(test, (yes, found), (no, error))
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

// The values that cross a loop edge.
struct Loop {
    header: BlockId,
    i: Val,
    bound: Val,
    zero: Val,
    acc: Value,
    record: Option<Ty>,
    output: Option<Val>,
    /// The buffer of standard input and the line that this step reads.
    input: Option<(Val, Val)>,
    /// The error of a fold that can fail, if errors have values.
    error: Option<Value>,
}

impl Front<'_, '_> {
    fn pipeline(&mut self, mut input: Input, ty: Ty, op: Op, next: u16) -> Option<Value> {
        let zero = self.ssa.int(0);
        let op = self.inputs_for_loop(&mut input, op, next)?;
        let (op, init, wanted) = self.loop_seed(op, (input.list.0, ty), zero, next)?;
        let output = op.length().map(|length| {
            let dst = self.ssa.host(Host::Array, &[zero, input.bound], LONGS);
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
            TryEach => self.apply_as(&[x], next, Arrow::Effect),
            SortOn | FlatMap | Attempt => self.apply(&[x], next),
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
        (receiver, ty): Value,
        zero: Val,
        next: u16,
    ) -> Option<(Op, Value, Option<Val>)> {
        let mut wanted = None;
        let init = match op {
            FindIndex => (self.known_error("Missing").0, TRY_NAT),
            Contains => {
                wanted = Some(self.typed(ty, next)?);
                op = Any;
                (zero, BOOL)
            }
            TryFold | Fold | FoldRight | Times | RunningFold | MapWithState => {
                let method = self.frame.tokens[self.frame.at - 1].kind == CallParen;
                let x = self.expr(next)?;
                if method && self.ssa.inferred {
                    self.ssa.bounds.push((receiver, op, x.1));
                }
                self.eat(Comma)?;
                let (v, t) = self.materialize(x);
                match t {
                    // Give the loop a result whose payload the step can determine.
                    FAILED => self.boxed(x)?,
                    // Only a fold keeps a state in several words.
                    PAIR | TUPLE if matches!(op, TryFold | RunningFold | MapWithState) => {
                        self.boxed(x)?
                    }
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

    /// Whether a loop needs a place for the error that stops it. Add the place.
    fn keeps_error(&mut self, op: Op) -> Option<bool> {
        let keeps = self.valued && op == TryFold || op == Attempt;
        if keeps {
            let value = self.missing();
            let value = self.boxed(value)?;
            self.members.push(Member { value, width: 1 });
        }
        Some(keeps)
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
        let error = self.keeps_error(op)?;
        for m in &mut self.members[base..] {
            m.value.1 = self.types.open(m.value.1);
        }
        let (header, i) = self.loop_header(base, (bound, zero, stream), init);
        let line = i + 1 + (self.members.len() - base);
        let error = error.then(|| self.members.pop()).flatten().map(|m| m.value);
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
            input: stream.map(|s| (s, line)),
            error,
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
        (self.ssa.record(slots.iter().map(|m| m.value.0), t), t)
    }

    fn loop_header(
        &mut self,
        base: usize,
        (bound, zero, stream): (Val, Val, Option<Val>),
        init: Value,
    ) -> (BlockId, Val) {
        let slots = base..self.members.len();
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
            if self.is_result(t) {
                self.members[k].value.0 = slot;
                continue;
            }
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
            self.store(body.output?, body.acc.0, (x, ty))?;
            let one = self.ssa.int(1);
            self.ssa.binary(Bin::Add, body.acc.0, one, U64)
        } else {
            self.set_length(body.output?, Local(body.bound));
            self.store(body.output?, body.i, (x, ty))?;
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
            self.equal(x, (y, x.1))?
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
        self.set_errors(body.acc.0, self.errors_of(init.0));
        Some(body.acc)
    }

    fn try_fold(&mut self, body: &Loop, result: Value) -> Option<Value> {
        let (result, error) = self.halves(result)?;
        let ty = self.types.root(result.1);
        let state = self.state(body.acc, (result.0, payload(ty)?))?;
        (crate::check::result(self.types.root(state))? == ty).then_some(())?;
        let failed = self.succeeds(result.0, false);
        let one = self.ssa.int(1);
        let advanced = self.ssa.binary(Bin::Add, body.i, one, U64);
        let step = self.ssa.select(failed, body.bound, advanced, U64);
        let done = (body.acc.0, ty);
        self.set_errors(done.0, self.errors_of(result.0));
        let Some(slot) = body.error else {
            self.ssa.loop_jump(body.header, step, [result.0]);
            return Some(done);
        };
        let carried = error.unwrap_or(slot);
        self.ssa.loop_jump(body.header, step, [result.0, carried.0]);
        if error.is_none() {
            self.ssa.refine(slot.0, FAILED);
            return Some(done);
        }
        let ty = self.state(slot, carried)?;
        self.tuple(&[done, (slot.0, ty)])
    }

    /// Collect the values until a result is an error.
    fn try_map(&mut self, body: &Loop, dst: Val, result: Value) -> Option<Value> {
        let (result, error) = self.halves(result)?;
        let (v, t) = self.boxed(result)?;
        self.payload(t)?;
        let one = self.ssa.int(1);
        let advanced = self.ssa.binary(Bin::Add, body.i, one, U64);
        let test = self.succeeds(v, true);
        let yes = self.ssa.start();
        let value = self.success((v, t))?;
        let value = self.stored(value)?;
        self.store(dst, body.i, value)?;
        let no = self.ssa.start();
        let length = self.ssa.int(-1);
        self.ssa.store(dst, length, body.i);
        let next = error.unwrap_or_else(|| self.failure(v));
        let kept = body.error.map(|e| [e.0, next.0]);
        let yes = (
            yes,
            [advanced, body.zero].into_iter().chain(kept.map(|e| e[0])),
        );
        let no = (no, [body.bound, one].into_iter().chain(kept.map(|e| e[1])));
        let types = [U64, U64].into_iter().chain(kept.map(|_| next.1));
        let step = self.ssa.join(test, yes, no, types);
        let state = std::iter::once(step + 1).chain(kept.map(|_| step + 2));
        self.ssa.loop_jump(body.header, step, state);
        self.collected(body, (dst, value), next, error.is_some())
    }

    /// The list, or the error that stopped the loop.
    fn collected(
        &mut self,
        body: &Loop,
        (dst, value): (Val, Value),
        next: Value,
        valued: bool,
    ) -> Option<Value> {
        let test = self.ssa.binary(Bin::Eq, body.acc.0, body.zero, BOOL);
        let yes = self.ssa.start();
        let list = self.list_with(dst, value)?;
        let mut list = self.succeed(list, FAILED)?;
        if valued {
            list = self.half(list, true)?;
        }
        let no = self.ssa.start();
        let failed = match body.error {
            Some(slot) if valued => {
                let ty = self.state(slot, next)?;
                self.half((slot.0, ty), false)?
            }
            Some(slot) => {
                self.ssa.refine(slot.0, FAILED);
                self.set_errors(slot.0, self.errors_of(next.0));
                (slot.0, FAILED)
            }
            None => self.missing(),
        };
        self.join(test, (yes, list), (no, failed))
    }

    fn sort(&mut self, body: &Loop, (v, t): Value, dst: Val, result: Value) -> Option<Value> {
        let key = self.types.root(result.1);
        let sort = match key {
            BOOL | U8 | U16 | U32 | U64 => Host::Sort,
            _ if integer(key) || variable(key) => {
                if key != INT {
                    self.types.unify(key, NAT)?;
                }
                self.ssa.refine(dst, NATS);
                Host::SortNumbers
            }
            _ => {
                self.types.fix(key)?;
                let keys = self.collect_loop(body, Map, dst, result)?;
                let def = self.library_def(crate::standard::lookup("list", "sort_by_keys")?)?;
                return self.invoke_values(def, &[(v, t), keys]);
            }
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
            self.store(dst, body.i, value)?;
            let (_, list) = self.list_with(dst, value)?;
            self.ssa.loop_end(body.header, body.i, [state.0]);
            return self.pair((body.i + 1, ty), (dst, list));
        }
        let result = if op == RunningFold {
            self.boxed(result)? // It's also the next state.
        } else {
            self.stored(result)?
        };
        let mut ty = self.types.root(result.1);
        self.store(dst, body.i, (result.0, ty))?;
        if op == RunningFold {
            ty = self.state(body.acc, result)?;
            self.ssa.loop_end(body.header, body.i, [result.0]);
        } else {
            self.ssa.loop_end(body.header, body.i, [body.i + 1]);
        }
        if op == FlatMap {
            matches!(ty, INTS..=END_LIST | TEXTS).then_some(())?;
            self.ssa.refine(dst, ROWS);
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
            let args = self.members[next].iter().map(|m| m.value.0).collect();
            self.step(body, args);
            return Some(self.loop_value(body));
        }
        (!matches!(result.1, PAIR | TRY_PAIR | TUPLE)).then_some(())?;
        let ty = self.state(body.acc, result)?;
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
            self.loop_seed(Fold, (stream, NAT), zero, next)?.1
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

    // The type of a loop's state after a step.
    fn state(&mut self, (slot, start): Value, next: Value) -> Option<Ty> {
        let (t, link) = self.either((slot, start), next)?;
        self.ssa.refine(slot, t);
        self.with_items(slot, t, link);
        Some(t)
    }

    pub(super) fn apply<const N: usize>(&mut self, args: &[Value; N], next: u16) -> Option<Value> {
        self.apply_as(args, next, Arrow::Pure)
    }

    pub(super) fn apply_as<const N: usize>(
        &mut self,
        args: &[Value; N],
        next: u16,
        arrow: Arrow,
    ) -> Option<Value> {
        if arrow == Arrow::Effect {
            self.allow_effect()?;
        }
        let outer = std::mem::take(&mut self.attempts);
        // What a step reads doesn't hold after the loop.
        let known = self.known.len();
        let previous = self.frame.inline.replace(arrow);
        let value = self.applied(args, next)?;
        self.frame.inline = previous;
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
            if let Some(def) = self.maker() {
                return self.invoke_values(def, args);
            }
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

fn source(links: &[Val], mut v: Val) -> Val {
    while v != Val::NONE && links[v.index()] != v {
        v = links[v.index()];
    }
    v
}

impl Front<'_, '_> {
    // A numeral can take the type of a parameter. A concrete operand
    // fixes that type, so calls on it can use separate instantiations.
    fn receivers(&self) -> Vec<Val> {
        let ssa = self.ssa.ssa();
        let mut links = vec![Val::NONE; ssa.repr.len()];
        for v in ssa.blocks.iter().flat_map(Block::params) {
            links[v.index()] = v;
        }
        for &(v, inst) in &ssa.code {
            match inst {
                Inst::Num(_) | Inst::Numeral(..) | Inst::Read(..)
                    if matches!(ssa.repr[v.index()], Repr::NUMERAL | Repr::PENDING) =>
                {
                    links[v.index()] = v;
                }
                Inst::Length(list) if list.index() < self.frame.arity => links[v.index()] = v,
                Inst::Binary(Bin::To | Bin::Shl | Bin::Shr | Bin::Sqrt, _, _) => (),
                // The loop counter is a machine word even for n.times.
                Inst::Binary(Bin::Lt, i, _) if ssa.repr[i.index()] == Repr::WORD => (),
                // Counting adds a predicate to a word without equating them.
                Inst::Binary(Bin::Add, x, y) if ssa.repr[y.index()] == Repr::BOOL => {
                    links[v.index()] = x;
                }
                Inst::Binary(op, x, y) => {
                    let root = connect(&mut links, x, y);
                    if !op.compares() {
                        links[v.index()] = root;
                    }
                }
                _ => (),
            }
        }
        for block in &ssa.blocks {
            if let End::Jump(to, args) = block.end {
                for (param, &arg) in ssa.blocks[to.index()].params().zip(ssa.args(args)) {
                    connect(&mut links, param, arg);
                }
            }
        }
        for &(x, y) in &self.ssa.equal {
            connect(&mut links, x, y);
        }
        links
    }
}

fn connect(links: &mut [Val], x: Val, y: Val) -> Val {
    let x = source(links, x);
    let y = source(links, y);
    let root = if x.max(y) == Val::NONE {
        Val::NONE
    } else {
        x.min(y)
    };
    if x != Val::NONE {
        links[x.index()] = root;
    }
    if y != Val::NONE {
        links[y.index()] = root;
    }
    root
}
