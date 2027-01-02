//! A range travels as its length. A materialized list starts with its length.
use super::{Arg, Derived, Front, Length::Local, Value, boxed::untyped};
use crate::builder::Item;
use crate::check::{
    BOOL, END_RECORD, F64, FAILED, INT, INTS, LAST, LONGS, NAT, NATS, NUM, NUMS, RANGE, RECORD,
    RECORDS, RESULT, ROWS, TEXT, TEXTS, TRY, TRY_NAT, Ty, Types, U8, U16, U32, U64, integer,
    payload, scalar, variable,
};
use crate::ssa::{Bin, BlockId, Host, Inst, Val};
#[allow(clippy::enum_glob_use, reason = "one arm for each operation")]
use crate::standard::Op::*;
use crate::standard::{Length, Op, ty};
use faun_syntax::ast::Arrow;
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, EffectIdent, EqEq, Ge, Gt, Ident, KwIs, LBrace, LBracket, LParen,
    Le, Lt, Ne, RBracket, RParen, TypeIdent,
};

impl Front<'_, '_> {
    /// The type of the items that a list has from now on. Those of a list that
    /// starts empty are numbers unless something else decided it.
    pub(super) fn item(&mut self, t: Ty) -> Option<Ty> {
        let item = self.types.item(t)?;
        if self.types.empty(t) {
            self.types.unify(item, NUM)?;
        }
        Some(item)
    }

    pub(super) fn read(&mut self, (v, t): Value, at: Val) -> Option<Value> {
        if t == RANGE {
            return Some((at, NAT));
        }
        let ty = self.item(t)?;
        let x = self.read_item(v, at, ty)?;
        self.share_errors(v, x);
        self.loaded((x, ty))
    }

    /// How many words an item takes in a list, unless it takes a pointer or less.
    fn packed(&mut self, t: Ty) -> Option<u8> {
        let t = self.types.layout(t);
        self.types.width(t)
    }

    /// Read an item of a known type.
    pub(super) fn read_item(&mut self, list: Val, at: Val, ty: Ty) -> Option<Val> {
        let Some(n) = self.packed(ty) else {
            return Some(self.ssa.read(list, at, ty));
        };
        let t = self.types.list(ty)?;
        let first = self.ssa.first_word(at, n, t);
        let start = self.inputs.len();
        let (mut mixed, mut varied) = (0, false);
        for (i, word) in (0..).zip(&*self.item_words(ty)?) {
            let x = self.ssa.read_field(list, first, i, word.ty);
            if word.optional {
                self.ssa.may_miss(x);
            }
            varied |= word.optional || word.mixed;
            mixed |= u8::from(word.mixed) << i;
            self.inputs.push(x);
        }
        let item = Item {
            list,
            first,
            varied,
            mixed,
        };
        let words = &self.inputs[start..];
        let record = self.ssa.item(words, ty, item);
        self.inputs.truncate(start);
        Some(record)
    }

    /// Write an item to a private list, at an index that is in range.
    pub(super) fn store(&mut self, list: Val, at: Val, x: Value) -> Option<()> {
        let Some(n) = self.packed(x.1) else {
            self.ssa.store(list, at, x.0);
            return Some(());
        };
        let t = self.types.list(x.1)?;
        let x = self.fields_of(x)?;
        let first = self.ssa.first_word(at, n, t);
        for i in 0..n {
            let field = self.ssa.word_of(x, i.into());
            self.ssa.store_field(list, first, i, field);
        }
        Some(())
    }

    /// Write over an item, or only over the fields that differ from those of
    /// `old`, which was there.
    fn replace(&mut self, list: Val, at: Val, (x, t): Value, old: Option<Val>) -> Option<()> {
        let Some(n) = self.packed(t) else {
            let ty = self.types.layout(t);
            let ty = self.types.stored(ty);
            self.ssa.replace_field((list, at, 0), x, ty);
            return Some(());
        };
        let x = self.fields_of((x, t))?;
        let item = old.and_then(|old| self.ssa.item_of(old));
        let first = if let Some(item) = item {
            item.first
        } else {
            let t = self.types.list(t)?;
            self.ssa.first_word(at, n, t)
        };
        for (i, word) in (0..).zip(&*self.item_words(t)?) {
            let field = self.ssa.word_of(x, i.into());
            if old.is_none_or(|old| !self.ssa.same_word(field, old, i.into())) {
                let ty = self.types.layout(word.ty);
                let ty = self.types.stored(ty);
                self.ssa.replace_field((list, first, i), field, ty);
            }
        }
        Some(())
    }

    /// Put an item before a list.
    pub(super) fn cons(&mut self, x: Value, list: Val, t: Ty) -> Option<Val> {
        let update = self.ssa.host(Host::Cons, &[list], t);
        let start = self.ssa.int(0);
        self.store(update, start, x)?;
        Some(update)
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
        let yes = self.ssa.start();
        let other = self.fields_of((fallback, ty))?;
        let no = self.ssa.start();
        let x = self.read_item(list, at, ty)?;
        Some(self.ssa.join(missing, (yes, [other]), (no, [x]), [ty]))
    }

    fn index(&mut self, next: u16) -> Option<Val> {
        let mark = self.ssa.mark();
        let at = self.expect_value(NAT, next)?;
        self.ssa.index(mark, at);
        Some(at)
    }

    pub(super) fn list_with(&mut self, v: Val, (x, t): Value) -> Option<Value> {
        let list = self.types.list(t)?;
        self.ssa.refine(v, list);
        self.share_errors(x, v);
        Some((v, list))
    }

    /// Give a value the type that a function takes, or decide it if the function
    /// takes any.
    pub(super) fn settle(&mut self, t: Ty, expected: Ty) -> Option<Ty> {
        if expected != NUM && Types::is_open(self.types.root(t)) {
            self.types.unify(t, expected)?;
        }
        self.types.fix(t)
    }

    /// The type of the items after including `x`.
    fn with(&mut self, t: Ty, x: Value) -> Option<Ty> {
        let item = self.types.item(t)?;
        self.types.common(item, x.1)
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
        let name = self.take(Ident).or_else(|| self.take(EffectIdent))?;
        self.eat(CallParen)?;
        let entry = crate::standard::lookup(ty::LIST, name)?;
        if entry.op == Some(Each) {
            return self.each(v, next);
        }
        if let Some(op) = entry.op
            && (!matches!(op, Min | Max) || self.defaults_number(v.1))
            && (!self.types.empty(v.1)
                || matches!(
                    op,
                    Append
                        | Concat
                        | Map
                        | KeepIf
                        | KeepWhile
                        | Sum
                        | Min
                        | Max
                        | Sort
                        | SortOn
                        | Fold
                        | Get
                        | First
                        | Last
                ))
        {
            return self.sequence_call(v, op, next);
        }
        self.other_list_method(v, name, entry, next)
    }

    /// Whether the call in `numbers.min().ok_or(0)` is next. It needs no result.
    fn defaults_number(&mut self, list: Ty) -> bool {
        if self.types.empty(list) {
            return true; // Something has to give the items a type.
        }
        let item = self.types.item(list);
        let tokens = &self.frame.tokens[self.frame.at..];
        item.is_none_or(|t| scalar(t) || variable(t))
            && matches!(tokens, [close, dot, name, ..] if close.kind == RParen
                && dot.kind == Dot && name.text(self.frame.file.source) == "ok_or")
    }

    fn other_list_method(
        &mut self,
        v: Value,
        name: &str,
        entry: &'static crate::standard::Entry,
        next: u16,
    ) -> Option<Value> {
        if name == "prepend" && self.types.empty(v.1) {
            // The new item decides the type of the list.
            let x = self.item_value(v.1, next)?;
            self.end_args()?;
            let item = self.with(v.1, x)?;
            let t = self.types.list(item)?;
            let list = self.cons(x, v.0, t)?;
            return Some((list, t));
        }
        let def = self.library_def(entry)?;
        let result = self.call(def, Some(v), next)?;
        if name == "find" {
            self.share_errors(v.0, result.0);
        }
        Some(result)
    }

    pub(super) fn sequence_call(&mut self, (v, t): Value, op: Op, next: u16) -> Option<Value> {
        let (v, t) = match op {
            Sort | SortOn | Append | Swap | Set | Update | Replace => self.materialize((v, t)),
            _ => (v, t),
        };
        let t = self.types.root(t);
        let xs = (v, t);
        if matches!(op, Sort | Min | Max | Sum) && self.types.empty(t) {
            let item = self.types.item(t)?;
            self.require_owner(item, if op == Sum { "add" } else { "compare" })?;
        }
        let ty = match op {
            Times => NAT, // The receiver counts the steps.
            Append if self.types.empty(t) => return self.extend_or_swap(xs, op, next),
            // The fallback can decide it.
            Get | First | Last | SortOn => self.types.item(t)?,
            Keep | Drop | Slice | SplitAt | Concat => return self.sublist(xs, op, next),
            _ => self.item(t)?,
        };
        if op == Flatten && self.types.item(ty).is_some() {
            self.end_args()?;
            return Some(self.flattened(v, ty));
        }
        if op == Join {
            return self.join_lists(xs, ty, next);
        }
        match op {
            Reverse if t != RANGE => self.reverse(xs, ty, next),
            Swap | Append if t != RANGE => self.extend_or_swap(xs, op, next),
            Set | Update | Replace if t != RANGE => self.change_item(xs, op, next),
            KeepWhile => self.keep_while(xs, ty, next),
            _ => self.traverse(xs, ty, op, next, false),
        }
    }

    fn reverse(&mut self, (v, t): Value, item: Ty, next: u16) -> Option<Value> {
        self.end_args()?;
        if matches!(
            self.peek_method(ty::LIST),
            Some(Fold | FoldRight | Map | KeepIf | Sum | Any | All | Count | FindIndex)
        ) {
            let op = self.method(ty::LIST)?;
            return self.traverse((v, t), item, op, next, true);
        }
        let n = self.bound(v);
        let list = self.ssa.host(Host::Reverse, &[v, n], t);
        self.set_length(list, Local(n));
        self.share_errors(v, list);
        Some((list, t))
    }

    /// Count the items to keep before copying them.
    fn keep_while(&mut self, (v, t): Value, ty: Ty, next: u16) -> Option<Value> {
        let (n, _) = self.traverse((v, t), ty, KeepWhile, next, false)?;
        if t == RANGE {
            return Some((n, RANGE));
        }
        let zero = self.ssa.int(0);
        let list = self.ssa.host(Host::Sublist, &[v, zero, n], t);
        self.list_with(list, (v, ty))
    }

    fn join_lists(&mut self, lists: Value, ty: Ty, next: u16) -> Option<Value> {
        let separator = self.expr(next)?;
        let separator = self.materialize(separator);
        self.end_args()?;
        let ty = self.types.common(ty, separator.1)?;
        (ty == TEXT || self.types.item(ty).is_some()).then_some(())?;
        let joined = self.ssa.host(Host::Flatten, &[lists.0, separator.0], ty);
        Some((joined, ty))
    }

    /// Join lists with nothing between them.
    fn flattened(&mut self, lists: Val, ty: Ty) -> Value {
        let nothing = self.ssa.literal([], ty);
        (self.ssa.host(Host::Flatten, &[lists, nothing], ty), ty)
    }

    fn sublist(&mut self, xs: Value, op: Op, next: u16) -> Option<Value> {
        let (v, t) = self.materialize(xs);
        if op == Concat {
            if self.only_items() {
                self.eat(LBracket)?;
                let expected = self.item_of(t);
                let list = self.list_items(Some((v, t)), expected, next)?;
                self.eat(RBracket)?;
                self.end_args()?;
                return Some(list);
            }
            let start = self.ssa.ssa().code.len();
            let other = self.written(Some(t), next)?;
            let list = self.concat((v, t), other, start)?;
            self.end_args()?;
            return Some(list);
        }
        let n = self.typed(NAT, next)?;
        let (from, count) = match op {
            Keep => (self.ssa.int(0), n),
            SplitAt => {
                self.end_args()?;
                let size = self.bound(v);
                let count = self.ssa.least(n, size);
                let front = self.ssa.host(Host::Prefix, &[v, count, size], t);
                let rest = self.ssa.suffix(v, count, t);
                self.set_length(front, Local(count));
                return self.tuple(&[(front, t), (rest, t)]);
            }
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
        Some((front, t))
    }

    /// Whether the argument is just a list of items.
    fn only_items(&self) -> bool {
        let tokens = &self.frame.tokens[self.frame.at..];
        tokens[0].kind == LBracket
            && super::pairs::closing(tokens).is_some_and(|end| tokens[end + 1].kind == RParen)
    }

    /// A list without its first `n` items, or an empty list if it has fewer.
    fn without(&mut self, (v, t): Value, n: Val) -> Value {
        let size = self.bound(v);
        let start = self.ssa.least(n, size);
        let rest = self.ssa.suffix(v, start, t);
        (rest, t)
    }

    fn extend_or_swap(&mut self, (v, t): Value, op: Op, next: u16) -> Option<Value> {
        if op == Swap {
            let i = self.typed(NAT, next)?;
            self.eat(Comma)?;
            let j = self.typed(NAT, next)?;
            self.end_args()?;
            let update = self.ssa.host(Host::Swap, &[v, i, j], t);
            return Some((update, t));
        }
        let x = self.item_value(t, next)?;
        self.end_args()?;
        self.append((v, t), x)
    }

    pub(super) fn append(&mut self, (v, t): Value, x: Value) -> Option<Value> {
        let item = self.with(t, x)?;
        let t = self.types.list(item)?;
        let end = self.bound(v);
        let update = self.ssa.host(Host::Append, &[v, end], t);
        self.store(update, end, x)?;
        self.ssa.taken = Some((v, self.ssa.block(), end));
        Some((update, t))
    }

    /// An expression for an item of a list.
    fn item_value(&mut self, t: Ty, next: u16) -> Option<Value> {
        let expected = self.item_of(t);
        let mut x = self.written(expected, next)?;
        if x.1 == FAILED && !self.types.empty(t) {
            let ty = self.item(t)?;
            x = self.like(x, ty)?;
        }
        self.stored(x)
    }

    fn replacement(&mut self, t: Ty, next: u16) -> Option<Value> {
        let x = self.item_value(t, next)?;
        let ty = self.with(t, x)?;
        self.end_args()?;
        Some((x.0, ty))
    }

    fn change_item(&mut self, (v, t): Value, op: Op, next: u16) -> Option<Value> {
        let at = self.index(next)?;
        self.eat(Comma)?;
        let stored = self.types.layout(t);
        let x = if op == Update {
            None
        } else {
            Some(self.replacement(t, next)?)
        };
        let found = match x {
            Some(x) if op == Replace => Some(self.replaced((v, t), at, x)?),
            _ => None,
        };
        let item = self.item(t)?;
        let packed = self.packed(item).is_some();
        if let Some((x, ty)) = x
            && !packed
            && (!matches!(stored, INTS..RECORDS) || stored == NUMS)
        {
            let t = self.types.list(ty)?;
            let new = (self.ssa.host(Host::SetWord, &[v, at, x], t), t);
            return found.map_or(Some(new), |old| self.tuple(&[old, new]));
        }
        if op == Set && self.peek_method(ty::LIST) == Some(Set) {
            return self.chained((v, t), at, x?, next);
        }
        let length = self.bound(v);
        let test = self.ssa.binary(Bin::Lt, at, length, BOOL);
        let yes = self.ssa.start();
        let list = self.ssa.host(Host::Private, &[v], t);
        if let Some((x, _)) = x {
            self.replace(list, at, (x, item), None)?;
        } else {
            self.update_slot((v, t), (list, item), at, next)?;
        }
        let no = self.ssa.start();
        let list = self.ssa.join(test, (yes, [list]), (no, [v]), [t]);
        self.ssa.taken = Some((v, self.ssa.block(), length));
        found.map_or(Some((list, t)), |old| self.tuple(&[old, (list, t)]))
    }

    /// In xs.set(i, a).set(j, b), both writes can use the same private list.
    /// Stop at the first index in range. If all miss, keep the original.
    fn chained(&mut self, (v, t): Value, at: Val, x: Value, next: u16) -> Option<Value> {
        let length = self.bound(v);
        let mut writes = vec![(at, x)];
        while self.peek_method(ty::LIST) == Some(Set) {
            self.expect_method(ty::LIST, Set)?;
            let at = self.index(next)?;
            self.eat(Comma)?;
            writes.push((at, self.replacement(t, next)?));
        }
        let start = self.ssa.block().index();
        for &(at, _) in &writes {
            let miss = self.ssa.binary(Bin::Ge, at, length, BOOL);
            self.ssa.check(miss);
        }
        let no = self.ssa.block();
        let yes = self.ssa.otherwise((start..no.index()).map(BlockId::new));
        let list = self.ssa.host(Host::Private, &[v], t);
        for (at, x) in writes {
            let valid = self.ssa.binary(Bin::Lt, at, length, BOOL);
            let yes = self.ssa.start();
            self.replace(list, at, x, None)?;
            let no = self.ssa.start();
            self.ssa.join(valid, (yes, []), (no, []), []);
        }
        let list = self.ssa.join(Val::NONE, (no, [v]), (yes, [list]), [t]);
        self.ssa.taken = Some((v, self.ssa.block(), length));
        Some((list, t))
    }

    /// The callback can only see the original list through its captures.
    /// Move the slot's reference out and refill it before the list escapes.
    fn update_slot(
        &mut self,
        (v, t): Value,
        (list, item): Value,
        at: Val,
        next: u16,
    ) -> Option<()> {
        let packed = self.packed(item).is_some();
        let old = if packed {
            self.read((list, t), at)?
        } else {
            let x = self.ssa.bind(Inst::MoveItem(list, at), item);
            self.share_errors(v, x);
            self.loaded((x, item))?
        };
        let new = self.apply(&[old], next)?;
        let new = self.like(new, old.1)?;
        if packed {
            self.with(t, new)?;
            self.replace(list, at, (new.0, item), Some(old.0))?;
        } else {
            let new = self.stored(new)?;
            self.with(t, new)?;
            self.ssa.store(list, at, new.0);
        }
        self.end_args()
    }

    fn repeat_record(&mut self, (v, t): Value, count: Val) -> Option<Val> {
        let x = self.fields_of((v, t))?;
        let zero = self.ssa.int(0);
        let list = self.ssa.host(Host::Array, &[count], NUMS);
        let (header, i) = self.ssa.loop_start(count, zero, []);
        self.store(list, i, (x, t))?;
        self.ssa.loop_end(header, i, []);
        Some(list)
    }

    /// Read every word of a flat record now.
    fn fields_of(&mut self, (v, t): Value) -> Option<Val> {
        if self.ssa.fields(v).is_some() {
            return Some(v);
        }
        let start = self.inputs.len();
        for (i, word) in self.item_words(t)?.iter().enumerate() {
            let x = self.ssa.field(v, i, word.ty);
            if word.optional {
                self.ssa.may_miss(x);
            }
            self.inputs.push(x);
        }
        Some(self.ssa.record(self.inputs.drain(start..), t))
    }

    fn replaced(&mut self, list: Value, at: Val, (x, item): Value) -> Option<Value> {
        let n = self.bound(list.0);
        let test = self.ssa.binary(Bin::Ge, at, n, BOOL);
        let old = self.read_unless(test, (list, at), (x, item), usize::MAX)?;
        self.share_errors(list.0, old);
        self.loaded((old, item))
    }

    fn traverse(
        &mut self,
        (v, t): Value,
        ty: Ty,
        mut op: Op,
        next: u16,
        reversed: bool,
    ) -> Option<Value> {
        let (list, start, bound) = self.walked((v, t), op);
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
            StepBy => self.stride(list, bound, next),
            Min | Max => self.extreme(list, ty, bound, op, next),
            Get | First | Last => self.get_item(list, ty, bound, op, next),
            _ => {
                let input = Input {
                    list,
                    start,
                    bound,
                    indexed,
                    reversed,
                    collect,
                    ..Input::default()
                };
                self.pipeline(input, ty, op, next)
            }
        }
    }

    /// The list that a traversal reads, where it starts there, and how many items it
    /// has. A traversal can use the original list.
    fn walked(&mut self, (v, t): Value, op: Op) -> (Value, Option<Val>, Val) {
        if matches!(t, RANGE | NAT) {
            return ((v, t), None, v);
        }
        let whole = matches!(
            op,
            Sort | SortOn | StepBy | Min | Max | Get | First | Last | KeepWhile
        );
        // A named part can escape. Reading its length costs less than clipping it again.
        // A stateful map can also reuse its storage for the output list.
        let named = self.has_name(v);
        if !(whole || named && matches!(op, Size | IsEmpty | MapWithState))
            && let Some((list, start, bound)) = self.ssa.part(v, named)
        {
            return ((list, t), Some(start), bound);
        }
        ((v, t), None, self.bound(v))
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
        let dst = self.ssa.host(Host::Array, &[count], NUMS);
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
            _ => self.index(next)?,
        };
        self.end_args()?;
        if matches!(self.kind(), EqEq | Ne)
            && self.frame.tokens[self.frame.at + 1].text(self.frame.file.source) == ty::OK
            && (scalar(ty) && ty != F64 || variable(ty))
        {
            return self.compare_item(v, ty, at, bound, next);
        }
        if self.peek_method(ty::RESULT) != Some(OkOr) {
            return self.found_item((v, t), at, bound, op);
        }
        self.expect_method(ty::RESULT, OkOr)?;
        if self.initializing() {
            return self.guarded_item((v, t), at, bound, next);
        }
        let start = self.ssa.ssa().repr.len();
        let (fallback, u) = self.item_value(t, next)?;
        let ty = self.with(t, (fallback, u))?;
        self.end_args()?;
        let test = self.ssa.binary(Bin::Ge, at, bound, BOOL);
        let val = self.read_unless(test, ((v, t), at), (fallback, ty), start)?;
        self.loaded_or((val, ty), v, fallback)
    }

    /// An item selected by a lookup can have the errors of either source.
    fn loaded_or(&mut self, value: Value, list: Val, fallback: Val) -> Option<Value> {
        if self.width(value.1) == Some(1) {
            let errors = |v| self.lists.get(&v)?.inner.get();
            let both = errors(list).zip(errors(fallback)).map(|(a, b)| a | b);
            self.set_inner(value.0, both);
        }
        self.loaded(value)
    }

    /// A fallback that reads a constant under construction must run only on a miss.
    fn guarded_item(&mut self, (v, t): Value, at: Val, bound: Val, next: u16) -> Option<Value> {
        let missing = self.ssa.binary(Bin::Ge, at, bound, BOOL);
        let yes = self.ssa.start();
        let known = self.known.len();
        let (alt, ty) = self.conditional(|f| f.replacement(t, next))?;
        self.known.truncate(known);
        let no = self.ssa.start();
        let item = if t == RANGE {
            at
        } else {
            self.read_item(v, at, ty)?
        };
        let value = self.ssa.join(missing, (yes, [alt]), (no, [item]), [ty]);
        self.loaded_or((value, ty), v, alt)
    }

    /// The item at an index as a result.
    fn found_item(&mut self, list: Value, at: Val, bound: Val, op: Op) -> Option<Value> {
        // Only a fallback says what an empty list would hold.
        (!self.types.empty(list.1)).then_some(())?;
        let test = self.ssa.binary(Bin::Lt, at, bound, BOOL);
        // In a pattern the bounds test is already the check for Ok. Keep
        // the load in the successful arm, where a later set can take it.
        if self.kind() == KwIs
            && self.frame.tokens[self.frame.at + 1].text(self.frame.file.source) == ty::OK
            && self.frame.tokens.get(self.frame.at + 3)?.kind == Ident
        {
            let block = self.ssa.check(test);
            let item = self.read(list, at)?;
            let found = self.succeed(item, FAILED)?;
            self.ssa.found = Some((found.0, block));
            return Some(found);
        }
        let yes = self.ssa.start();
        let item = self.read(list, at)?;
        let found = self.succeed(item, FAILED)?;
        let no = self.ssa.start();
        let error = self.known_error(if op == Get { "OutOfBounds" } else { "Empty" });
        let result = self.join(test, (yes, found), (no, error))?;
        self.share_errors(list.0, result.0);
        Some(result)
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

// A traversal can combine a list with its indices or another list.
#[derive(Clone, Copy, Default)]
struct Input {
    list: Value,
    /// Where the traversal starts in the list, unless it's the first item.
    start: Option<Val>,
    bound: Val,
    indexed: bool,
    reversed: bool,
    zipped: Option<(Value, Option<Val>)>,
    other: Option<(Value, Option<Val>)>,
    /// The items go to a list, because no operation follows that can take them.
    collect: bool,
}

/// What follows in a chain of operations that one loop can run.
struct Chain {
    /// The operation that takes the items, and where its arguments start. It's the first
    /// one itself if they have to go to a list.
    last: Op,
    at: usize,
    /// Whether a `with_index` comes after a filter.
    counted: bool,
    /// Whether the loop runs more than the first operation.
    chained: bool,
}

impl Chain {
    const fn new(op: Op, at: usize) -> Self {
        Self {
            last: op,
            at,
            counted: false,
            chained: false,
        }
    }
}

/// Each test that an item has to pass, and the block where it holds.
type Filters = Vec<(Val, BlockId)>;

/// How to carry the initial value around a loop.
#[derive(Clone, Copy)]
enum Seed {
    Single(Value),
    Fields(Value),
}

/// What else a loop needs, besides the state of its operation.
#[derive(Clone, Copy, Default)]
struct More {
    output: Option<Val>,
    stream: Option<Val>,
    /// Whether a `with_index` comes after a filter.
    counted: bool,
    running: Option<Value>,
}

impl From<Option<Val>> for More {
    fn from(output: Option<Val>) -> Self {
        Self {
            output,
            ..Self::default()
        }
    }
}

// The values that cross a loop edge.
struct Loop {
    header: BlockId,
    i: Val,
    bound: Val,
    zero: Val,
    /// The words of the state, which can be the fields of a record or a tuple.
    slots: Vec<Value>,
    /// The first of those records or tuples.
    whole: Option<Value>,
    output: Option<Val>,
    /// The buffer of standard input and the line that this step reads.
    input: Option<(Val, Val)>,
    /// The error of a fold that can fail, if errors have values.
    error: Option<Value>,
    /// How many items passed the filters before a `with_index`.
    count: Option<Count>,
    /// The last item of the `running_fold` that starts a chain, and this step's.
    running: Option<(Value, Val)>,
}

/// The state that gives `xs.keep_if(f).with_index()` its indexes.
#[derive(Clone, Copy)]
struct Count {
    slot: Val,
    /// The filters before it, and the count after an item that passes those.
    filters: usize,
    next: Val,
}

/// What a step gives for an item that a filter skips.
#[derive(Clone, Copy)]
enum Skipped<'a> {
    Same(&'a [Value]),
    Test(bool),
}

impl Front<'_, '_> {
    fn pipeline(&mut self, mut input: Input, ty: Ty, op: Op, next: u16) -> Option<Value> {
        let op = self.inputs_for_loop(&mut input, op, next)?;
        if op.joins() || op == RunningFold && self.chain_end(op).chained {
            return self.fuse(input, ty, op, next);
        }
        let zero = self.ssa.int(0);
        let (op, init, _) = self.loop_seed(op, ty, [zero, input.bound], next)?;
        if op == Times && self.maps_records(init.1) {
            return self.repeat_map(init, input.bound, zero, next);
        }
        let output = self.loop_output(op, input.bound);
        let seed = self.split_seed(init, op)?;
        let mut body = self.begin_loop(seed, op, input.bound, zero, output.into())?;
        let acc = self.loop_value(&body)?;
        let read @ (x, _) = (self.loop_item(input, op, body.i)?, self.ssa.mark());
        let result = match op {
            Sort | Reverse => x,
            _ => self.step_result(op, acc, x, next)?,
        };
        self.end_args()?;

        match (op, output) {
            (TryFold | TryEach, _) => self.try_fold(&body, result),
            (Attempt, Some(dst)) => self.try_map(&body, dst, result),
            (Sort | SortOn, Some(dst)) => self.sort(&body, input.list, dst, result),
            (MapWithState, _) => self.map_with_state(&body, input, read, result),
            (_, Some(dst)) => self.collect_loop(&body, op, dst, result),
            _ => self.finish_fold(&mut body, result, vec![], op == Times),
        }
    }

    fn loop_output(&mut self, op: Op, bound: Val) -> Option<Val> {
        if op == FlatMap {
            self.ssa.flat_capacity();
        }
        op.length().map(|length| {
            let dst = self.ssa.host(Host::Array, &[bound], LONGS);
            if op != Map && matches!(length, Length::Input) {
                self.set_length(dst, Local(bound));
            }
            dst
        })
    }

    /// The whole callback must be one map. A later operation could
    /// change the order of items or use another result of the step.
    fn maps_records(&mut self, list: Ty) -> bool {
        if self.peek_method(ty::LIST) == Some(Map)
            && let Some(item) = self.types.item(list)
            && self.flat_record(item).is_some()
            && self.packed(item).is_some()
            && let Some(rest) = self.frame.tokens.get(self.frame.at + 2..)
            && let Some(end) = super::pairs::closing(rest)
        {
            return rest
                .get(end + 1)
                .is_some_and(|t| matches!(t.kind, RParen | Comma));
        }
        false
    }

    /// For `n.times(xs, .map(step))`, carry one item's fields through
    /// all the rounds before moving on to the next item.
    fn repeat_map(&mut self, list: Value, n: Val, zero: Val, next: u16) -> Option<Value> {
        self.method(ty::LIST)?;
        let bound = self.bound(list.0);
        let output = self.loop_output(Map, bound);
        let outer = self.begin_loop(Seed::Single((zero, U64)), Map, bound, zero, output.into())?;
        let old = self.read(list, outer.i)?;
        let end = self.ssa.mark();
        let mut inner = self.begin_loop(Seed::Fields(old), Times, n, zero, More::default())?;
        let item = self.loop_value(&inner)?;
        let result = self.apply(&[item], next)?;
        self.end_args()?;
        self.end_args()?;
        let final_item = self.finish_fold(&mut inner, result, vec![], true)?;
        let input = Input {
            list,
            bound,
            ..Input::default()
        };
        self.finish_fusion(&outer, (input, old, end), final_item, vec![])
    }

    fn step_result(&mut self, op: Op, acc: Value, x: Value, next: u16) -> Option<Value> {
        match op {
            Times => self.apply(&[acc], next),
            FoldRight => self.apply(&[x, acc], next),
            TryEach => {
                let result = self.apply_as(&[x], next, Arrow::Effect)?;
                if self.types.root(result.1) != U64 {
                    return Some(result);
                }
                // A program ends if it can't write to standard output.
                let nothing = self.tuple(&[])?;
                self.succeed(nothing, FAILED)
            }
            SortOn | FlatMap | Attempt => self.apply(&[x], next),
            _ => self.apply(&[acc, x], next),
        }
    }

    fn inputs_for_loop(&mut self, input: &mut Input, mut op: Op, next: u16) -> Option<Op> {
        while matches!(op, Zip | Map2) {
            let other = self.expr(next)?;
            let (p, u) = self.materialize(other);
            let u = self.types.root(u);
            (u != RANGE && self.types.item(u).is_some()).then_some(())?;
            let (list, start, n) = self.walked((p, u), op);
            input.bound = self.ssa.least(input.bound, n);
            if op == Zip {
                self.end_args()?;
                input.zipped = Some((list, start));
                let next = self.peek_method(ty::LIST);
                input.collect = !matches!(next, Some(Fold | Map | Map2 | FlatMap));
                if input.collect {
                    return Some(Map);
                }
                op = self.method(ty::LIST)?;
            } else {
                self.eat(Comma)?;
                input.other = Some((list, start));
                break;
            }
        }
        Some(op)
    }

    fn loop_seed(
        &mut self,
        mut op: Op,
        ty: Ty,
        [zero, bound]: [Val; 2],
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
                let x = self.expr(next)?;
                self.eat(Comma)?;
                let (v, t) = self.materialize(x);
                match t {
                    // Give the loop a result whose payload the step can determine.
                    FAILED => self.boxed(x)?,
                    _ => (v, t),
                }
            }
            TryEach => self.tuple(&[])?,
            Size | Reverse | Sort | SortOn | Map2 | Count | Attempt | Map | FlatMap | KeepIf => {
                (zero, U64)
            }
            KeepWhile => (self.ssa.binary(Bin::To, bound, bound, U64), U64),
            Sum => (zero, ty),
            All | Any => (self.ssa.bind(Inst::Num(i64::from(op == All)), BOOL), BOOL),
            _ => return None,
        };
        Some((op, init, wanted))
    }

    fn begin_loop(
        &mut self,
        seed: Seed,
        op: Op,
        bound: Val,
        zero: Val,
        more: More,
    ) -> Option<Loop> {
        let count = more.counted.then_some((zero, U64));
        let (mut slots, whole) = match seed {
            Seed::Single(init) => (vec![self.boxed(init)?], None),
            Seed::Fields(value) => (self.state_fields(value, value)?, Some(value)),
        };
        // A loop that can fail needs a place for the error that stops it.
        let keeps = self.valued && matches!(op, TryFold | TryEach) || op == Attempt;
        if keeps {
            let error = self.missing();
            slots.push(self.boxed(error)?);
        }
        slots.extend(count.into_iter().chain(more.running));
        for slot in &mut slots {
            slot.1 = self.types.open(slot.1);
        }
        let (header, i) = self.loop_header(&mut slots, (bound, zero, more.stream));
        let line = i + 1 + slots.len();
        let running = more.running.and_then(|_| slots.pop()).map(|x| (x, x.0));
        let count = count.and_then(|_| slots.pop()).map(|(slot, _)| Count {
            slot,
            filters: 0,
            next: slot,
        });
        let error = if keeps { slots.pop() } else { None };
        Some(Loop {
            header,
            i,
            bound,
            zero,
            slots,
            whole,
            output: more.output,
            input: more.stream.map(|s| (s, line)),
            error,
            count,
            running,
        })
    }

    // Splitting an existing pointer can force us to rebuild it on every call.
    // Keep the fields if the seed is local or the lambda unpacks its state.
    fn split_seed(&mut self, init @ (v, t): Value, op: Op) -> Option<Seed> {
        let tuple = self.width(t).is_some();
        if !matches!(op, Fold | FoldRight | Times)
            || self.kind() != Bar && !untyped(t)
            || !tuple && self.flat_record(t).is_none()
        {
            return Some(Seed::Single(init));
        }
        let first = self.frame.tokens.get(self.frame.at + 1)?.kind;
        let unpacked = op != FoldRight && matches!(first, LBrace | LParen);
        if !unpacked && self.ssa.fields(v).is_none() {
            return Some(Seed::Single(init));
        }
        if tuple && !untyped(t) {
            let members = self.members_of((v, t))?;
            return self.regroup(t, &members).map(Seed::Fields);
        }
        Some(Seed::Fields(init))
    }

    /// The fields of a state that a loop keeps in several words, like `whole`.
    fn state_fields(&mut self, whole: Value, (v, t): Value) -> Option<Vec<Value>> {
        if untyped(whole.1) {
            let mut fields = Vec::new();
            self.leaves(whole, (v, t), &mut fields)?;
            return Some(fields);
        }
        self.types.unify(whole.1, t)?;
        let fields = self.flat_record(whole.1)?.into_iter().enumerate();
        let fields = fields.map(|(i, ty)| (self.ssa.field(v, i, ty), ty));
        Some(fields.collect())
    }

    fn loop_value(&mut self, body: &Loop) -> Option<Value> {
        let Some((v, t)) = body.whole else {
            return Some(body.slots[0]);
        };
        if untyped(t) {
            return self.regrouped((v, t), &mut body.slots.iter().copied());
        }
        Some((self.ssa.record(body.slots.iter().map(|s| s.0), t), t))
    }

    fn loop_header(
        &mut self,
        slots: &mut [Value],
        (bound, zero, stream): (Val, Val, Option<Val>),
    ) -> (BlockId, Val) {
        let line = stream.map(|s| self.next_line(s));
        let start = line.map_or(zero, |l| l.1);
        let carried = slots.iter().copied();
        let carried = carried.chain(line.map(|l| (l.0, TRY + TEXT)));
        let (header, i) = self.ssa.loop_start(bound, start, carried);
        for (n, slot) in slots.iter_mut().enumerate() {
            slot.0 = i + 1 + n;
        }
        (header, i)
    }

    fn read_at(&mut self, (list, start): (Value, Option<Val>), i: Val) -> Option<Value> {
        let at = match start {
            Some(start) => self.ssa.binary(Bin::Add, start, i, U64),
            None => i,
        };
        self.read(list, at)
    }

    fn loop_item(&mut self, input: Input, op: Op, i: Val) -> Option<Value> {
        let at = if input.reversed == matches!(op, FoldRight | Reverse) {
            i
        } else {
            let one = self.ssa.int(1);
            let end = self.ssa.binary(Bin::Sub, input.bound, one, U64);
            self.ssa.binary(Bin::Sub, end, i, U64)
        };
        let mut x = if input.list.1 == NAT {
            (at, NAT)
        } else if op == SortOn && self.types.empty(input.list.1) {
            // The key function can decide the item type.
            let t = self.types.item(input.list.1)?;
            (self.read_item(input.list.0, at, t)?, t)
        } else {
            self.read_at((input.list, input.start), at)?
        };
        if let Some(list) = input.zipped {
            let second = self.read_at(list, i)?;
            x = self.tuple(&[x, second])?;
        }
        if input.indexed {
            x = self.tuple(&[(i, NAT), x])?;
        }
        Some(x)
    }

    /// Look ahead in a chain that starts with `op`.
    fn chain_end(&self, op: Op) -> Chain {
        let start = self.frame.at;
        let mut chain = Chain::new(op, start);
        let (mut at, mut last, mut filtered) = (start, op, false);
        loop {
            match last {
                Map => (),
                // Only the first operation can have another list or a state.
                Map2 | RunningFold if at == start => (),
                KeepIf => filtered = true,
                WithIndex if !filtered => (),
                WithIndex if !chain.counted => chain.counted = true,
                // A filter changes the index, and nothing else changes the size.
                FindIndex if filtered => break,
                Size if !filtered => break,
                Sum | Fold | Count | Any | All | FindIndex | Size => {
                    (chain.last, chain.at) = (last, at);
                    chain.chained = at != start;
                    return chain;
                }
                _ => break,
            }
            chain.chained = at != start;
            let Some(end) = super::pairs::closed(&self.frame.tokens[at..], 1) else {
                break;
            };
            let Some(next) = self.method_at(at + end + 1, ty::LIST) else {
                break;
            };
            (last, at) = (next, at + end + 4);
        }
        chain
    }

    /// What `fuse` runs in one loop, and the first state of a `running_fold` that starts
    /// it. The next token is the first argument that a step reads.
    fn chain(&mut self, input: Input, ty: Ty, op: Op, next: u16) -> Option<(Chain, Option<Value>)> {
        let mut chain = if input.collect {
            Chain::new(op, self.frame.at)
        } else {
            self.chain_end(op)
        };
        if op != RunningFold {
            return Some((chain, None));
        }
        let (_, first, _) = self.loop_seed(op, ty, [Val::NONE; 2], next)?;
        if chain.last == op {
            (chain.last, chain.at) = (Map, self.frame.at);
        }
        Some((chain, Some(first)))
    }

    /// Run a chain such as `xs.map(f).keep_if(g).sum()` in one loop.
    fn fuse(&mut self, input: Input, ty: Ty, op: Op, next: u16) -> Option<Value> {
        let (chain, running) = self.chain(input, ty, op, next)?;
        let zero = self.ssa.int(0);
        // The first state of a fold comes before the loop.
        let start = std::mem::replace(&mut self.frame.at, chain.at);
        let (last, init, wanted) = self.loop_seed(chain.last, ty, [zero, input.bound], next)?;
        let output = last
            .length()
            .map(|_| self.ssa.host(Host::Array, &[input.bound], LONGS));
        let seed = self.split_seed(init, last)?;
        let more = More {
            output,
            stream: None,
            counted: chain.counted,
            running,
        };
        let mut body = self.begin_loop(seed, last, input.bound, zero, more)?;
        let after = std::mem::replace(&mut self.frame.at, start);
        let acc = self.loop_value(&body)?;
        let old = self.loop_item(input, op, body.i)?;
        let end = self.ssa.mark();
        let (x, filters) = self.through((input, old), &mut body, op, next)?;
        if output.is_some() {
            return self.finish_fusion(&body, (input, old, end), x, filters);
        }
        self.frame.at = after;
        if last == Sum {
            return self.finish_sum(&body, x, filters);
        }
        if last == Fold {
            let result = self.apply(&[acc, x], next)?;
            self.end_args()?;
            return self.finish_fold(&mut body, result, filters, false);
        }
        let test = match wanted {
            Some(y) => self.equal(x, (y, x.1))?,
            None if last == Size => self.ssa.bind(Inst::Num(1), BOOL),
            None => self.test(x, next)?,
        };
        self.end_args()?;
        Some(self.search(&body, test, last, init, filters))
    }

    /// An item after the operations of a chain that change or skip it, and the tests of
    /// those that skip it, each with the block where it holds.
    fn through(
        &mut self,
        (input, mut x): (Input, Value),
        body: &mut Loop,
        mut op: Op,
        next: u16,
    ) -> Option<(Value, Filters)> {
        let mut filters = Vec::new();
        while !input.collect && matches!(op, Map | Map2 | KeepIf | WithIndex | RunningFold) {
            let y = match (op, input.other) {
                (Map2, Some(other)) => {
                    let y = self.read_at(other, body.i)?;
                    self.apply(&[x, y], next)?
                }
                (WithIndex, _) => self.with_count(body, x, filters.len())?,
                (RunningFold, _) => self.next_running(body, x, next)?,
                _ => self.apply(&[x], next)?,
            };
            self.end_args()?;
            if op == KeepIf {
                self.types.unify(y.1, BOOL)?;
                filters.push((y.0, self.ssa.start()));
            } else {
                x = y;
            }
            let counts = filters.is_empty() || body.count.is_some_and(|c| c.filters == 0);
            match self.peek_method(ty::LIST) {
                Some(Map | KeepIf) => (),
                Some(WithIndex) if counts => (),
                _ => break,
            }
            op = self.method(ty::LIST)?;
            // A later operation can decide the type of a numeral for all of them.
            x.1 = self.types.open(x.1);
        }
        Some((x, filters))
    }

    /// An item and its index, which counts the items that passed the filters so far.
    fn with_count(&mut self, body: &mut Loop, x: Value, filters: usize) -> Option<Value> {
        let index = if filters > 0 {
            let count = body.count.as_mut()?;
            let one = self.ssa.int(1);
            count.next = self.ssa.binary(Bin::Add, count.slot, one, U64);
            count.filters = filters;
            count.slot
        } else {
            body.i
        };
        self.tuple(&[(index, NAT), x])
    }

    /// The next item of a `running_fold`, which is also its state.
    fn next_running(&mut self, body: &mut Loop, x: Value, next: u16) -> Option<Value> {
        let (slot, _) = body.running?;
        let result = self.apply(&[slot, x], next)?;
        let result = self.boxed(result)?;
        let ty = self.state(slot, result)?;
        body.running = Some(((slot.0, ty), result.0));
        Some((result.0, ty))
    }

    /// Let a loop over a whole list write its results to that list if the items
    /// keep their type. `end` is where the loop has read the item `x`. Return
    /// the old item if its fields are in the list.
    #[expect(clippy::option_option, reason = "reading a member can fail")]
    fn map_over(
        &mut self,
        body: &Loop,
        input: Input,
        x: Value,
        ty: Ty,
        end: usize,
    ) -> Option<Option<Val>> {
        let (source, t) = input.list;
        let part =
            input.reversed || input.start.is_some() || input.zipped.or(input.other).is_some();
        if part || t == RANGE || self.types.item(t) != Some(ty) {
            return Some(None);
        }
        let old = if self.packed(ty).is_none() {
            None
        } else if input.indexed {
            Some(self.members_of(x)?[1].0)
        } else {
            Some(x.0)
        };
        self.ssa.map_over(body.header, source, end, old);
        Some(old)
    }

    fn finish_sum(&mut self, body: &Loop, (x, t): Value, filters: Filters) -> Option<Value> {
        let mut ty = self.types.root(t);
        // A recursive sum can reach its own result before its input is known.
        if ty > LAST && !self.types.undecided(ty) {
            self.types.unify(ty, NAT)?;
            ty = NAT;
        }
        ty = self.types.open(ty);
        self.types.list(ty)?;
        self.types.number(ty)?;
        self.end_args()?;
        let sum = body.slots[0].0;
        self.ssa.refine(sum, ty);
        let step = self.ssa.binary(Bin::Add, sum, x, ty);
        let step = self.skip(body, filters, vec![step], Skipped::Same(&[(sum, ty)]));
        self.ssa.loop_end(body.header, body.i, step);
        Some((sum, ty))
    }

    /// What a step gives, or the same as before for an item that a filter skips. The
    /// states of the chain itself follow.
    fn skip(
        &mut self,
        body: &Loop,
        filters: Filters,
        mut next: Vec<Val>,
        skipped: Skipped<'_>,
    ) -> Vec<Val> {
        let mut types: Vec<_> = match skipped {
            Skipped::Same(state) => state.iter().map(|s| s.1).collect(),
            Skipped::Test(_) => vec![BOOL],
        };
        if let Some(count) = body.count {
            next.push(count.next);
            types.push(U64);
        }
        for (i, (test, yes)) in filters.into_iter().enumerate().rev() {
            let no = self.ssa.start();
            let mut same: Vec<_> = match skipped {
                Skipped::Same(state) => state.iter().map(|s| s.0).collect(),
                Skipped::Test(x) => vec![self.ssa.bind(Inst::Num(i64::from(x)), BOOL)],
            };
            if let Some(count) = body.count {
                same.push(if i < count.filters {
                    count.slot
                } else {
                    count.next
                });
            }
            let types = types.iter().copied();
            let first = self.ssa.join(test, (yes, next), (no, same), types.clone());
            next = (0..types.len()).map(|i| first + i).collect();
        }
        next.extend(body.running.map(|r| r.1));
        next
    }

    /// Put each item in the output. `end` is where the loop has read `old`.
    fn finish_fusion(
        &mut self,
        body: &Loop,
        (input, old, end): (Input, Value, usize),
        x: Value,
        filters: Filters,
    ) -> Option<Value> {
        let (x, ty) = self.stored(x)?;
        let (output, count) = (body.output?, body.slots[0].0);
        if filters.is_empty() {
            let reuse = self.map_over(body, input, old, ty, end)?;
            self.set_length(output, Local(body.bound));
            self.put(output, body.i, (x, ty), reuse)?;
            let states = self.skip(body, filters, vec![count], Skipped::Same(&[]));
            self.ssa.loop_end(body.header, body.i, states);
            self.ssa.mapped = Some(body.header);
        } else {
            self.store(output, count, (x, ty))?;
            let one = self.ssa.int(1);
            let step = self.ssa.binary(Bin::Add, count, one, U64);
            let step = self.skip(body, filters, vec![step], Skipped::Same(&[(count, U64)]));
            self.ssa.loop_end(body.header, body.i, step);
            let length = self.ssa.int(-1);
            self.ssa.store(output, length, count);
        }
        self.list_with(output, (x, ty))
    }

    /// Whether the argument holds for an item.
    fn test(&mut self, x: Value, next: u16) -> Option<Val> {
        let (test, ty) = self.apply(&[x], next)?;
        self.types.unify(ty, BOOL)?;
        Some(test)
    }

    fn search(&mut self, body: &Loop, test: Val, op: Op, init: Value, filters: Filters) -> Value {
        let mut states = self.skip(body, filters, vec![test], Skipped::Test(op == All));
        let test = states.remove(0);
        if matches!(op, Count | Size) {
            let n = self.ssa.binary(Bin::Add, body.slots[0].0, test, U64);
            states.insert(0, n);
            self.ssa.loop_end(body.header, body.i, states);
            return (body.slots[0].0, NAT);
        }
        // A short-circuit stops the loop by setting the index to its bound. Only
        // the other arm advances, so that the test stays next to its branch. The
        // result only changes when the loop stops.
        let one = self.ssa.int(1);
        let zero = self.ssa.int(0);
        let result = body.slots[0].0;
        let stops = matches!(op, FindIndex | Any);
        let mut advance = Val::NONE;
        let [yes, no] = [stops, !stops].map(|stop| {
            let arm = self.ssa.start();
            if !stop {
                advance = self.ssa.binary(Bin::Add, body.i, one, U64);
            }
            arm
        });
        let (a, b) = match op {
            KeepWhile => ([advance, result], [body.bound, body.i]),
            FindIndex => ([body.bound, body.i], [advance, init.0]),
            Any => ([body.bound, one], [advance, result]),
            _ => ([advance, result], [body.bound, zero]),
        };
        let step = self.ssa.join(test, (yes, a), (no, b), [U64, init.1]);
        states.insert(0, step + 1);
        self.ssa.loop_jump(body.header, step, states);
        self.set_errors(body.slots[0].0, self.errors_of(init.0));
        body.slots[0]
    }

    fn try_fold(&mut self, body: &Loop, result: Value) -> Option<Value> {
        let (result, error) = self.halves(result)?;
        let ty = self.types.root(result.1);
        let state = self.state(body.slots[0], (result.0, payload(ty)?))?;
        (crate::check::result(self.types.root(state))? == ty).then_some(())?;
        let failed = self.succeeds(result.0, false);
        let one = self.ssa.int(1);
        let advanced = self.ssa.binary(Bin::Add, body.i, one, U64);
        let step = self.ssa.select(failed, body.bound, advanced, U64);
        let done = (body.slots[0].0, ty);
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
        self.set_errors(slot.0, self.errors_of(carried.0));
        self.pair(done, (slot.0, ty))
    }

    /// Collect the values until a result is an error.
    fn try_map(&mut self, body: &Loop, dst: Val, result: Value) -> Option<Value> {
        if self.unknown(result.1) {
            self.returned_item(result.1)?;
        }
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

    /// Decide the type of a result that nothing has decided, such as `unwrap(x)`, if
    /// the function returns a list of what is in it.
    #[cold]
    fn returned_item(&mut self, t: Ty) -> Option<()> {
        let expected = self.expected_result();
        let halves = self.carried(expected);
        let list = self.payload(halves.map_or(expected, |h| h.0))?;
        let item = self.item_of(list)?;
        let item = self.types.apply(RESULT, vec![item])?;
        let result = match halves {
            Some((_, error)) => self.types.apply(crate::check::PAIR, vec![item, error])?,
            None => item,
        };
        self.types.unify(t, result)
    }

    /// The list, or the error that stopped the loop.
    fn collected(
        &mut self,
        body: &Loop,
        (dst, value): (Val, Value),
        next: Value,
        valued: bool,
    ) -> Option<Value> {
        let test = self.ssa.binary(Bin::Eq, body.slots[0].0, body.zero, BOOL);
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
                self.set_errors(slot.0, self.errors_of(next.0));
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
        self.require_owner(key, "compare")?;
        let sort = match key {
            BOOL | U8 | U16 | U32 | U64 => Host::Sort,
            _ if self.by_number(key, Derived::Compare) => Host::Sort,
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
        Some((sorted, t))
    }

    /// `end` is where a step has read its item `x`.
    fn map_with_state(
        &mut self,
        body: &Loop,
        input: Input,
        (x, end): (Value, usize),
        result: Value,
    ) -> Option<Value> {
        if !untyped(result.1) {
            self.types.expect(result.1, crate::check::tuple(2)?)?;
        }
        let &[state, item] = &self.members_of(result)?[..] else {
            return None;
        };
        let item = self.stored(item)?;
        let ty = self.state(body.slots[0], state)?;
        let old = self.map_over(body, input, x, item.1, end)?;
        self.put(body.output?, body.i, item, old)?;
        let list = self.list_with(body.output?, item)?;
        self.ssa.loop_end(body.header, body.i, [state.0]);
        self.tuple(&[(body.i + 1, ty), list])
    }

    /// Store an item, or what differs from the `old` one there.
    fn put(&mut self, list: Val, at: Val, x: Value, old: Option<Val>) -> Option<()> {
        if old.is_some() {
            self.replace(list, at, x, old)
        } else {
            self.store(list, at, x)
        }
    }

    fn collect_loop(&mut self, body: &Loop, op: Op, dst: Val, result: Value) -> Option<Value> {
        let result = if op == RunningFold {
            self.boxed(result)? // It's also the next state.
        } else {
            self.stored(result)?
        };
        let mut ty = self.types.root(result.1);
        if op == FlatMap {
            return self.flatten_row(body, dst, (result.0, ty));
        }
        self.store(dst, body.i, (result.0, ty))?;
        if op == RunningFold {
            ty = self.state(body.slots[0], result)?;
            self.ssa.loop_end(body.header, body.i, [result.0]);
        } else {
            self.ssa.loop_end(body.header, body.i, [body.i + 1]);
        }
        self.list_with(dst, (result.0, ty))
    }

    fn flatten_row(&mut self, body: &Loop, dst: Val, (row, ty): Value) -> Option<Value> {
        self.types.item(ty)?;
        let size = self.ssa.flat_row(body.header, body.i, row);
        if size.is_none() {
            self.store(dst, body.i, (row, ty))?;
        }
        self.ssa.loop_end(body.header, body.i, [body.i + 1]);
        if let Some(n) = size {
            self.ssa.refine(dst, ty);
            self.set_length(dst, Local(n));
            return Some((dst, ty));
        }
        self.ssa.refine(dst, ROWS);
        Some(self.flattened(dst, ty))
    }

    fn finish_fold(
        &mut self,
        body: &mut Loop,
        result: Value,
        filters: Filters,
        times: bool,
    ) -> Option<Value> {
        let next = if let Some(whole) = body.whole {
            self.state_fields(whole, result)?
        } else {
            let next = self.agree(body.slots[0], result)?;
            vec![self.typed_as(next, body.slots[0].1)?]
        };
        (body.slots.len() == next.len()).then_some(())?;
        for (slot, &next) in body.slots.iter_mut().zip(&next) {
            slot.1 = self.state(*slot, next)?;
        }
        if times
            && body.whole.is_none()
            && self.types.root(body.slots[0].1) == NAT
            && let Some(sum) =
                self.ssa
                    .repeat_sum(body.header, body.bound, body.slots[0].0, next[0].0)
        {
            return Some((sum, NAT));
        }
        let next = next.into_iter().map(|n| n.0).collect();
        let next = self.skip(body, filters, next, Skipped::Same(&body.slots));
        self.step(body, next);
        self.loop_value(body)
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
            self.loop_seed(Fold, NAT, [zero; 2], next)?.1
        };
        // The index is whether there are no more lines.
        let seed = self.split_seed(init, Fold)?;
        let more = More {
            stream: Some(stream),
            ..More::default()
        };
        let mut body = self.begin_loop(seed, Fold, one, zero, more)?;
        let line = (body.input?.1, TEXT);
        let state = self.loop_value(&body)?;
        let result = if op == ReadLines {
            self.append(state, line)?
        } else {
            self.apply(&[state, line], next)?
        };
        self.eat(Comma);
        Some((self.finish_fold(&mut body, result, vec![], false)?, line.0))
    }

    // The type of a loop's state after a step.
    fn state(&mut self, (slot, start): Value, next: Value) -> Option<Ty> {
        let next = self.typed_as(next, start)?;
        let t = self.types.common(next.1, start)?;
        self.ssa.refine(slot, t);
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
        let held = self.held.take();
        // What a step reads doesn't hold after the loop.
        let known = self.known.len();
        let previous = self.frame.inline.replace(arrow);
        let value = self.applied(args, next)?;
        self.frame.inline = previous;
        self.known.truncate(known);
        self.held = held;
        self.attempted(value, outer)
    }

    fn applied<const N: usize>(&mut self, args: &[Value; N], next: u16) -> Option<Value> {
        if self.eat(Bar).is_some() {
            let base = self.locals.len();
            let outer = self.frame.outer;
            for (i, &v) in args.iter().enumerate() {
                self.separator(i)?;
                self.frame.outer = self.locals.len();
                self.certainly(v, false)?;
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
        if self.kind() == EffectIdent {
            self.allow_effect()?;
        }
        let name = self.take_name()?;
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
        if self.unknown(t) && self.early(id) {
            self.force(id)?;
        }
        self.invoke(id, t, base)
    }
}
