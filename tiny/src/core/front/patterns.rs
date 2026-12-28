//! Ordinary calls to library definitions share the user's specialization queue.
use super::{Arg, DefId, EXPR_DEPTH, Front, Index, Length, Value};
#[allow(clippy::wildcard_imports, reason = "one name for each type")]
use crate::check::*;
use crate::{
    ssa::{Bin, BlockId, Host, Inst, Val},
    standard::{Entry, STANDARD, ty},
};
#[allow(clippy::enum_glob_use, reason = "a pattern can hold most tokens")]
use faun_syntax::lex::Kind::*;
use std::cell::OnceCell;

#[derive(Default)]
pub(super) struct Library(OnceCell<Vec<OnceCell<Box<Index<'static>>>>>);

/// Six values can each be empty or not. One bit stands for each of the 64
/// cases, and each mask has those in which one value isn't empty.
const MASKS: [u64; 6] = [
    0xaaaa_aaaa_aaaa_aaaa,
    0xcccc_cccc_cccc_cccc,
    0xf0f0_f0f0_f0f0_f0f0,
    0xff00_ff00_ff00_ff00,
    0xffff_0000_ffff_0000,
    0xffff_ffff_0000_0000,
];

#[derive(Clone, Copy)]
struct ListBinding<'a> {
    list: Value,
    head: &'a str,
    tail: &'a str,
    suffix: bool,
    size: Val,
}

impl Front<'_, '_> {
    pub(super) fn library_def(&mut self, entry: &'static Entry) -> Option<DefId> {
        (entry.pure && entry.arity > 0 && entry.clauses > 0).then_some(())?;
        if let Some((_, f)) = self.loaded.iter().find(|(e, _)| std::ptr::eq(*e, entry)) {
            return DefId::new(f.base);
        }
        let slots = self
            .library
            .0
            .get_or_init(|| (0..STANDARD.len()).map(|_| OnceCell::new()).collect());
        let base = self.heads.len();
        let file = Index::library(entry, base)?;
        self.heads.resize(base + file.defs.len(), 0);
        let f = slots[self.loaded.len()].get_or_init(|| Box::new(file));
        self.loaded.push((entry, f));
        DefId::new(base)
    }

    pub(super) fn concat(&mut self, a: Value, b: Value) -> Option<Value> {
        let (t, item) = self.either(a, b)?;
        let v = self.ssa.host(Host::Concat, &[a.0, b.0], t);
        Some(self.with_items(v, t, item))
    }

    pub(super) fn materialize(&mut self, v: Value) -> Value {
        if self.types.root(v.1) != RANGE {
            return v;
        }
        let z = self.ssa.int(0);
        let dst = self.ssa.host(Host::Array, &[z, v.0], NATS);
        let (header, i) = self.ssa.loop_start(v.0, z, [(z, NUM)]);
        self.ssa.store(dst, i, i);
        self.ssa.loop_end(header, i, [i + 1]);
        self.bounds.insert(dst, Length::Local(v.0));
        (dst, NATS)
    }

    pub(super) fn literal_list(&mut self, next: u16) -> Option<Value> {
        self.eat(LBracket)?;
        let list = self.list_items(next)?;
        self.eat(RBracket)?;
        Some(list)
    }

    fn list_items(&mut self, next: u16) -> Option<Value> {
        let mark = self.ssa.mark();
        let base = self.inputs.len();
        let mut t = EMPTY;
        let mut item = NUM;
        let mut link = NUM; // of the lists in it
        while self.kind() != RBracket && self.kind() != Star {
            let (x, u) = self.expr(next)?;
            let u = self.types.root(u);
            if t == EMPTY {
                item = u;
                link = self.link(x);
            } else if matches!(u, INTS..=ROWS | EMPTY) {
                (item, link) = self.lists((x, u), item, link)?;
            } else if u != NUM || item != NUM {
                item = self.types.common(item, u)?;
            }
            t = self.list_type(item)?;
            self.inputs.push(x);
            if self.eat(Comma).is_none() {
                break;
            }
        }
        if matches!(t, NUMS | RECORDS..=END_RECORDS) {
            link = item;
        }
        let tail = if self.eat(Star).is_some() {
            let v = self.expr(next)?;
            let mut tail = self.materialize(v);
            if self.eat(Comma).is_some() && self.kind() != RBracket {
                let rest = self.list_items(next.checked_sub(1)?)?;
                tail = self.concat(tail, rest)?;
            }
            (t, link) = self.lists(tail, t, link)?;
            Some(tail.0)
        } else {
            None
        };
        self.finish_list(mark, base, t, link, tail)
    }

    fn finish_list(
        &mut self,
        mark: usize,
        base: usize,
        t: Ty,
        link: Ty,
        tail: Option<Val>,
    ) -> Option<Value> {
        let values = &self.inputs[base..];
        let len = values.len();
        if let Some(tail) = tail
            && len <= 1
        {
            let head = values.first().copied();
            self.inputs.truncate(base);
            let list = head.map_or(tail, |x| self.ssa.host(Host::Cons, &[x, tail], t));
            return Some(self.with_items(list, t, link));
        }
        if tail.is_none()
            && let Some(dst) = self.ssa.pack(mark, values, t)
        {
            self.inputs.truncate(base);
            self.bounds.insert(dst, Length::Exact(len));
            return Some(self.with_items(dst, t, link));
        }
        let dst = self.array(base, t)?;
        let list = tail.map_or(dst, |v| self.ssa.host(Host::Concat, &[dst, v], t));
        Some(self.with_items(list, t, link))
    }

    pub(super) fn array(&mut self, base: usize, t: Ty) -> Option<Val> {
        let values = &self.inputs[base..];
        let len = values.len();
        let zero = self.ssa.int(0);
        let n = self.ssa.int(len.try_into().ok()?);
        let dst = self.ssa.host(Host::Array, &[zero, n], t);
        self.bounds.insert(dst, Length::Exact(len));
        for (i, &x) in values.iter().enumerate() {
            let at = self.ssa.int(i.try_into().ok()?);
            self.ssa.store(dst, at, x);
        }
        self.inputs.truncate(base);
        Some(dst)
    }
}

impl<'a> Front<'a, '_> {
    // An unannotated callee can determine the representation used by the caller.
    pub(super) fn force(&mut self, id: usize) -> Option<()> {
        use std::mem::take;
        (self.depth < 96).then_some(())?;
        let saved = (
            take(&mut self.ssa),
            take(&mut self.pairs),
            take(&mut self.bounds),
            take(&mut self.items),
        );
        self.depth += 1;
        self.function(id)?;
        self.depth -= 1;
        (self.ssa, self.pairs, self.bounds, self.items) = saved;
        Some(())
    }

    // Each bit represents a combination of empty/nonempty arguments.
    // A singleton test splits the nonempty cases with a spare argument bit.
    // Only project the head and tail after all tests for the clause pass.
    pub(super) fn matching(&mut self, end: usize, remaining: u64) -> Option<Value> {
        let id = self.frame.id;
        let (test, covered, literal, fields) = self.clause_tests(remaining)?;
        if covered == 0 {
            return self.types.fail("unreachable clause");
        }
        let yes = (literal || covered != remaining).then(|| self.ssa.start());
        for field in fields {
            self.bind_list(field)?;
        }
        let a = if self.eat(Arrow).is_some() {
            self.expr(EXPR_DEPTH)?
        } else {
            self.guards(EXPR_DEPTH, end, covered)?
        };
        self.hint(id, a)?;
        // Other clauses can return a list of one type instead.
        let t = self.types.root(a.1);
        if matches!(t, INTS..=END_LIST) && !numerals(t) {
            self.types.unify(self.instances[id].result, a.1)?;
        }
        if self.frame.at == end {
            if literal || covered != remaining {
                return self.types.fail("missing clause");
            }
            return Some(a);
        }
        let yes = yes?;
        self.expect([Ident, CallParen])?;
        self.locals.truncate(self.frame.base);
        let no = self.ssa.start();
        let b = if literal {
            self.params(0)?;
            self.body(end, EXPR_DEPTH)?
        } else {
            self.matching(end, remaining ^ covered)?
        };
        self.join(test?, (yes, a), (no, b))
    }

    fn clause_tests(
        &mut self,
        remaining: u64,
    ) -> Option<(Option<Val>, u64, bool, Vec<ListBinding<'a>>)> {
        let id = self.frame.id;
        let mut slot = Val::new(0);
        let mut test = None;
        let mut covered = remaining;
        let mut literal = false;
        let mut fields = vec![];
        for (i, p) in self.instances[id].args().enumerate() {
            let arg = self.args[p];
            let v = slot;
            slot = slot + self.slots(arg);
            let at = self.frame.at;
            self.separator(i)?;
            if matches!(self.kind(), Ident | Wild | LParen | LBrace) {
                self.frame.at = at;
                self.local(i, arg, v)?;
                if self.eat(KwIs).is_none() {
                    continue;
                }
            }
            let Arg::Data(t) = arg else { return None };
            let t = self.types.root(t);
            let mask = *MASKS.get(i)?;
            let (x, nonempty, single) = if self.eat(LBracket).is_some() {
                self.test_list((v, t), remaining == mask, &mut fields)?
            } else {
                self.test_scalar((v, t), &mut literal)?
            };
            covered &= if nonempty { mask } else { !mask };
            if single {
                (self.instances[id].args().len() + i < MASKS.len()).then_some(())?;
                covered &= MASKS[MASKS.len() - 1 - i];
            }
            let expected = self.ssa.int(i64::from(single));
            let positive = nonempty && !single;
            let cmp = if positive { Bin::Ne } else { Bin::Eq };
            let ok = self.ssa.binary(cmp, x, expected, BOOL);
            test = Some(test.map_or(ok, |a| self.ssa.binary(Bin::And, a, ok, BOOL)));
        }
        self.end_args()?;
        Some((test, covered, literal, fields))
    }

    fn test_list(
        &mut self,
        (v, t): Value,
        nonempty: bool,
        fields: &mut Vec<ListBinding<'a>>,
    ) -> Option<(Val, bool, bool)> {
        let mut single = false;
        let list = if t > LAST || t == EMPTY {
            self.types.common(t, NATS)?
        } else {
            t
        };
        if !matches!(list, INTS..=END_LIST) {
            return self.types.fail("expected a list");
        }
        self.item(v, list)?;
        let more = self.kind() != RBracket;
        let mut size = self.ssa.bind(Inst::Length(v), U64);
        if let Some(number) = self.take(Number) {
            // Only read a head after earlier clauses excluded empty.
            nonempty.then_some(())?;
            size = self.test_head_number((v, list), number)?;
            single = true;
        } else if more {
            let suffix = self.eat(Star).is_some();
            let (head, tail) = if suffix {
                let init = self.take(Ident).unwrap_or("_");
                self.eat(Comma)?;
                (self.take(Ident).or_else(|| self.take(Wild))?, init)
            } else {
                let head = self.take(Ident).or_else(|| self.take(Wild))?;
                single = self.eat(Comma).is_none() || self.eat(Star).is_none();
                let tail = (!single).then(|| self.take(Ident)).flatten();
                (head, tail.unwrap_or("_"))
            };
            fields.push(ListBinding {
                list: (v, list),
                head,
                tail,
                suffix,
                size,
            });
        }
        self.eat(RBracket)?;
        Some((size, more, single))
    }

    fn test_head_number(&mut self, list: Value, number: &str) -> Option<Val> {
        self.expect([Comma, Star])?;
        let zero = self.ssa.int(0);
        let (head, ty) = self.read(list, zero)?;
        if self.types.root(ty) != INT {
            self.types.unify(ty, NAT)?;
        }
        let n = number.parse::<i64>().ok().filter(|&n| n < SMALL)?;
        let word = self.ssa.int(n);
        Some(self.ssa.binary(Bin::Eq, head, word, BOOL))
    }

    fn test_scalar(&mut self, (v, t): Value, literal: &mut bool) -> Option<(Val, bool, bool)> {
        let (test, nonempty) = if let Some(value) = payload(t) {
            let tag = self.take(TypeIdent)?;
            self.eat(CallParen)?;
            match tag {
                ty::OK if matches!(self.kind(), Ident | Wild) => self.pattern((v, value))?,
                ty::ERROR
                    if self.eat(Wild).is_some()
                        || self.take(TypeIdent)? == self.frame.file.error_tag? => {}
                _ => return None,
            }
            self.end_args()?;
            (self.success(v), tag == ty::OK)
        } else if t == BOOL {
            let tag = self.take(TypeIdent)?;
            matches!(tag, ty::TRUE | ty::FALSE).then_some(())?;
            (v, tag == ty::TRUE)
        } else {
            if !integer(t) {
                self.types.unify(t, NAT)?;
            }
            if let Some(n) = self.take(Number) {
                let n = n.parse::<i64>().ok().filter(|&n| n < SMALL)?;
                if n == 0 {
                    (v, false)
                } else {
                    // A nonzero literal must be followed by an irrefutable clause.
                    *literal = true;
                    let word = self.ssa.int(n);
                    (self.ssa.binary(Bin::Eq, v, word, BOOL), true)
                }
            } else {
                (self.take(TypeIdent)? == ty::SUCC).then_some(())?;
                self.eat(CallParen)?;
                let one = self.ssa.int(1);
                let n = self.ssa.binary(Bin::Sub, v, one, NAT);
                self.pattern((n, NAT))?;
                self.end_args()?;
                (v, true)
            }
        };
        Some((test, nonempty, false))
    }

    fn bind_list(&mut self, field: ListBinding<'a>) -> Option<()> {
        let (v, list) = field.list;
        let at = if field.suffix {
            let one = self.ssa.int(1);
            self.ssa.binary(Bin::Sub, field.size, one, U64)
        } else {
            self.ssa.int(0)
        };
        if field.head != "_" {
            let (x, t) = self.read((v, list), at)?;
            self.available(field.head, self.locals.len())?;
            self.locals.push((field.head, Arg::Data(t), x));
        }
        if field.tail != "_" {
            let xs = if field.suffix {
                let zero = self.ssa.int(0);
                self.ssa.host(Host::Sublist, &[v, zero, at], list)
            } else {
                self.ssa.host(Host::Slice, &[v], list)
            };
            self.available(field.tail, self.locals.len())?;
            self.with_items(xs, list, self.link(v));
            self.locals.push((field.tail, Arg::Data(list), xs));
        }
        Some(())
    }

    fn success(&mut self, v: Val) -> Val {
        let missing = self.ssa.int(-1);
        self.ssa.binary(Bin::Ne, v, missing, BOOL)
    }

    pub(super) fn result_method(&mut self, v: Val, t: Ty, next: u16) -> Option<Value> {
        let test = self.success(v);
        let value = match self.method(ty::RESULT)? {
            crate::standard::Op::IsOk => (test, BOOL),
            crate::standard::Op::OkOr => {
                let payload = payload(t)?;
                let alt = self.typed(payload, next)?;
                (self.ssa.select(test, v, alt, payload), payload)
            }
            crate::standard::Op::OrElse => {
                self.expect([Bar, Wild, Bar])?;
                let yes = self.ssa.start();
                let no = self.ssa.start();
                let alt = self.typed(t, next)?;
                (self.ssa.join(test, (yes, [v]), (no, [alt]), [t]), t)
            }
            _ => return None,
        };
        self.end_args()?;
        Some(value)
    }

    fn sum_arm(&mut self, value: Value, tag: Val, next: u16, arms: bool) -> Option<Value> {
        let (test, fields) = if arms && self.eat(Wild).is_some() {
            if self.eat(KwIf).is_none() {
                self.eat(KwThen)?;
                return self.expr(next);
            }
            (self.typed(BOOL, next)?, &[][..])
        } else {
            let name = self.take(TypeIdent)?;
            let (index, ty, fields) = self.frame.file.constructor(name)?;
            self.types.unify(value.1, ty)?;
            let variant = self.ssa.int(index);
            (self.ssa.binary(Bin::Eq, tag, variant, BOOL), fields)
        };
        if !arms {
            return fields.is_empty().then_some((test, BOOL));
        }
        let yes = self.ssa.start();
        let base = self.locals.len();
        let outer = self.frame.outer;
        if !fields.is_empty() {
            self.eat(CallParen)?;
            for (i, &t) in fields.iter().enumerate() {
                self.separator(i)?;
                self.frame.outer = self.locals.len();
                let v = self.ssa.field(value.0, i + 1, t);
                self.pattern((v, t))?;
            }
            self.end_args()?;
        }
        self.eat(KwThen)?;
        let a = self.expr(next)?;
        self.locals.truncate(base);
        self.frame.outer = outer;
        let no = self.ssa.start();
        let b = self.sum_arm(value, tag, next.checked_sub(1)?, true)?;
        self.join(test, (yes, a), (no, b))
    }

    // A fixed list or successful result, with a fallback arm.
    pub(super) fn match_value(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        let t = self.types.root(t);
        self.eat(KwIs)?;
        let arms = self.eat(LParen).is_some();
        if self.frame.file.constructors.iter().any(|v| v.1 == t) {
            let tag = self.ssa.field(v, 0, U64);
            let result = self.sum_arm((v, t), tag, next, arms)?;
            if arms {
                self.eat(RParen)?;
            }
            return Some(result);
        }
        let (payload, code) = match t {
            TRY_PAIR => (Some((v, PAIR)), self.pairs[v.index()].0.0),
            _ => (payload(t).map(|t| (v, t)), v),
        };
        let base = self.locals.len();
        let outer = self.frame.outer;
        self.frame.outer = base;
        let (test, yes) = if let Some(value) = payload {
            (self.take(TypeIdent)? == ty::OK).then_some(())?;
            self.eat(CallParen)?;
            if !arms {
                return self.unwrap_or_return(value, code, next, outer);
            }
            let test = self.success(code);
            let yes = self.ssa.start();
            self.pattern(value)?;
            self.end_args()?;
            (test, yes)
        } else {
            (arms && matches!(t, RANGE | INTS..=END_LIST | TEXTS)).then_some(())?;
            self.list_arm((v, t))?
        };
        self.eat(KwThen)?;
        let a = self.expr(next)?;
        self.frame.outer = outer;
        self.locals.truncate(base);
        self.other_arm(test, (yes, a), next, payload.is_some())
    }

    fn other_arm(
        &mut self,
        test: Val,
        arm: (BlockId, Value),
        next: u16,
        result: bool,
    ) -> Option<Value> {
        if result && self.kind() == TypeIdent {
            (self.take(TypeIdent)? == ty::ERROR).then_some(())?;
            self.eat(CallParen)?;
            (self.eat(Wild).is_some() || self.take(TypeIdent)? == self.frame.file.error_tag?)
                .then_some(())?;
            self.end_args()?;
        } else {
            self.eat(Wild)?;
        }
        self.eat(KwThen)?;
        let no = self.ssa.start();
        let b = self.expr(next)?;
        self.eat(RParen)?;
        self.join(test, arm, (no, b))
    }

    fn list_arm(&mut self, (v, t): Value) -> Option<(Val, BlockId)> {
        let (v, t) = self.materialize((v, t));
        self.eat(LBracket)?;
        let size = self.bound(v);
        let n = self.ssa.int(0);
        let test = self.ssa.binary(Bin::Eq, size, n, BOOL);
        let yes = self.ssa.start();
        let mut len = 0;
        while self.kind() != RBracket {
            let at = self.ssa.int(len);
            let x = self.read((v, t), at)?;
            self.pattern(x)?;
            len += 1;
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.ssa.set_int(n, len);
        self.eat(RBracket)?;
        Some((test, yes))
    }

    fn unwrap_or_return(
        &mut self,
        value: Value,
        code: Val,
        next: u16,
        outer: usize,
    ) -> Option<Value> {
        let base = self.frame.outer;
        let sentinel = self.ssa.int(-1);
        let missing = self.ssa.binary(Bin::Eq, code, sentinel, BOOL);
        // Parse the early return first so only the success path
        // can see or project fields of the payload.
        let at = self.frame.at;
        self.frame.at += self.frame.file.tokens[at..]
            .iter()
            .position(|t| t.kind == KwElse)?;
        let end = self.frame.at;
        self.expect([KwElse, KwReturn])?;
        let no = self.ssa.start();
        let failed = self.expr(next)?;
        let rest = self.frame.at;
        let yes = self.ssa.start();
        self.frame.at = at;
        self.pattern(value)?;
        self.end_args()?;
        (self.frame.at == end).then_some(())?;
        self.frame.at = rest;
        self.bindings(next)?;
        let success = self.expr(next)?;
        self.frame.outer = outer;
        self.locals.truncate(base);
        self.join(missing, (no, failed), (yes, success))
    }
}
