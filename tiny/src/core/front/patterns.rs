//! Ordinary calls to library definitions share the user's specialization queue.
use super::{
    Arg, DefId, EXPR_DEPTH, Front, Index, Length, Value,
    loops::{item, list_of},
};
#[allow(clippy::wildcard_imports, reason = "one name for each type")]
use crate::check::*;
use crate::{
    ssa::{Bin, Host, Inst, Val},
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

    pub(super) fn concat(&mut self, a: Val, b: Val, ty: Ty) -> Val {
        self.ssa.host(Host::Concat, &[a, b], ty)
    }

    pub(super) fn materialize(&mut self, v: Value) -> Value {
        if self.types.root(v.1) != RANGE {
            return v;
        }
        let z = self.ssa.int(0);
        let dst = self.ssa.host(Host::Array, &[z, v.0], WORDS);
        let (header, i) = self.ssa.loop_start(v.0, z, [(z, INT)]);
        self.ssa.store(dst, i, i);
        self.ssa.loop_end(header, i, [i + 1]);
        self.bounds.insert(dst, Length::Local(v.0));
        (dst, WORDS)
    }

    // The declared list element type can constrain unadorned integer literals.
    pub(super) fn contextual_list(&mut self, (v, t): Value, expected: Ty) -> Option<Ty> {
        if t != WORDS {
            return Some(t);
        }
        let expected = self.types.root(expected);
        let max = match expected {
            SHORTS => i64::from(u16::MAX),
            DWORDS => i64::from(u32::MAX),
            LONGS => i64::MAX,
            _ => return Some(t),
        };
        let ssa = self.ssa.ssa();
        let value = |v| ssa.code.iter().rev().find(|i| i.0 == v).map(|i| i.1);
        let fits = |n| (0..=max).contains(&n);
        let ok = match value(v)? {
            Inst::Literal(i, j) => ssa.literals[crate::wide(i)..crate::wide(j)]
                .iter()
                .copied()
                .all(fits),
            Inst::Host(Host::RepeatWord, args) => {
                matches!(value(ssa.args(args)[0]), Some(Inst::Num(n)) if fits(n))
            }
            _ => false,
        };
        if !ok {
            return self.types.fail("expected unsigned list literals");
        }
        self.ssa.refine(v, expected);
        Some(expected)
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
        while self.kind() != RBracket && self.kind() != Star {
            let (x, u) = self.expr(next)?;
            let list = list_of(self.types.root(u))?;
            t = self.types.common(t, list)?;
            self.inputs.push(x);
            if self.eat(Comma).is_none() {
                break;
            }
        }
        let tail = if self.eat(Star).is_some() {
            let v = self.expr(next)?;
            let (v, u) = self.materialize(v);
            t = self.types.common(t, u)?;
            if self.eat(Comma).is_some() && self.kind() != RBracket {
                let (rest, ty) = self.list_items(next.checked_sub(1)?)?;
                t = self.types.common(t, ty)?;
                Some(self.concat(v, rest, t))
            } else {
                Some(v)
            }
        } else {
            None
        };
        let values = &self.inputs[base..];
        let len = values.len();
        if let Some(tail) = tail
            && len <= 1
        {
            let head = values.first().copied();
            self.inputs.truncate(base);
            return Some((
                head.map_or(tail, |x| self.ssa.host(Host::Cons, &[x, tail], t)),
                t,
            ));
        }
        if tail.is_none()
            && let Some(dst) = self.ssa.pack(mark, values, t)
        {
            self.inputs.truncate(base);
            self.bounds.insert(dst, Length::Exact(len));
            return Some((dst, t));
        }
        let dst = self.array(base, t)?;
        Some((tail.map_or(dst, |v| self.concat(dst, v, t)), t))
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

impl Front<'_, '_> {
    // An unannotated callee can determine the representation used by the caller.
    pub(super) fn force(&mut self, id: usize) -> Option<()> {
        use std::mem::take;
        (self.depth < 96).then_some(())?;
        let saved = (
            take(&mut self.ssa),
            take(&mut self.pairs),
            take(&mut self.bounds),
        );
        self.depth += 1;
        self.function(id)?;
        self.depth -= 1;
        (self.ssa, self.pairs, self.bounds) = saved;
        Some(())
    }

    // Each bit represents a combination of empty/nonempty arguments.
    // A singleton test splits the nonempty cases with a spare argument bit.
    // Only project the head and tail after all tests for the clause pass.
    pub(super) fn matching(&mut self, end: usize, remaining: u64) -> Option<Value> {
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
            let mut single = false;
            let (x, nonempty) = if self.eat(LBracket).is_some() {
                let list = if t > LAST || t == EMPTY {
                    self.types.common(t, WORDS)?
                } else {
                    t
                };
                if !matches!(list, WORDS..=END_LIST) {
                    return self.types.fail("expected a list");
                }
                let ty = item(list)?;
                let more = self.kind() != RBracket;
                let mut size = self.ssa.bind(Inst::Length(v), INT);
                if let Some(number) = self.take(Number) {
                    // Only read a head after earlier clauses excluded empty.
                    (ty == INT && remaining == *MASKS.get(i)?).then_some(())?;
                    self.expect([Comma, Star])?;
                    let zero = self.ssa.int(0);
                    let word = self.ssa.int(number.parse().ok()?);
                    let head = self.ssa.read(v, zero, ty);
                    size = self.ssa.binary(Bin::Eq, head, word, BOOL);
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
                    fields.push((v, ty, list, head, tail, suffix, size));
                }
                self.eat(RBracket)?;
                (size, more)
            } else if let Some(value) = payload(t) {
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
                self.types.unify(t, INT)?;
                if let Some(n) = self.take(Number) {
                    let n = n.parse::<i64>().ok()?;
                    if n == 0 {
                        (v, false)
                    } else {
                        // A nonzero literal must be followed by an irrefutable clause.
                        literal = true;
                        let word = self.ssa.int(n);
                        (self.ssa.binary(Bin::Eq, v, word, BOOL), true)
                    }
                } else {
                    (self.take(TypeIdent)? == ty::SUCC).then_some(())?;
                    self.eat(CallParen)?;
                    let one = self.ssa.int(1);
                    let n = self.ssa.binary(Bin::Sub, v, one, INT);
                    self.pattern((n, INT))?;
                    self.end_args()?;
                    (v, true)
                }
            };
            let mask = MASKS.get(i)?;
            covered &= if nonempty { *mask } else { !mask };
            if single {
                (self.instances[id].args().len() + i < MASKS.len()).then_some(())?;
                covered &= MASKS[MASKS.len() - 1 - i];
            }
            let expected = self.ssa.int(i64::from(single));
            let nonzero = nonempty && !single;
            let cmp = if nonzero { Bin::Ne } else { Bin::Eq };
            let ok = self.ssa.binary(cmp, x, expected, BOOL);
            test = Some(test.map_or(ok, |a| self.ssa.binary(Bin::And, a, ok, BOOL)));
        }
        self.end_args()?;
        if covered == 0 {
            return self.types.fail("unreachable clause");
        }
        let yes = (literal || covered != remaining).then(|| self.ssa.start());
        for (v, t, list, head, tail, suffix, size) in fields {
            let at = if suffix {
                let one = self.ssa.int(1);
                self.ssa.binary(Bin::Sub, size, one, INT)
            } else {
                self.ssa.int(0)
            };
            if head != "_" {
                let x = self.ssa.read(v, at, t);
                self.available(head, self.locals.len())?;
                self.locals.push((head, Arg::Data(t), x));
            }
            if tail != "_" {
                let xs = if suffix {
                    let zero = self.ssa.int(0);
                    self.ssa.host(Host::Sublist, &[v, zero, at], list)
                } else {
                    self.ssa.host(Host::Slice, &[v], list)
                };
                self.available(tail, self.locals.len())?;
                self.locals.push((tail, Arg::Data(list), xs));
            }
        }
        let a = if self.eat(Arrow).is_some() {
            self.expr(EXPR_DEPTH)?
        } else {
            self.guards(EXPR_DEPTH, end, covered)?
        };
        self.hint(id, a)?;
        if matches!(self.types.root(a.1), WORDS..=END_LIST) {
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

    fn success(&mut self, v: Val) -> Val {
        let missing = self.ssa.int(-1);
        self.ssa.binary(Bin::Ne, v, missing, BOOL)
    }

    pub(super) fn result_method(&mut self, v: Val, t: Ty, next: u16) -> Option<Value> {
        let test = self.success(v);
        let value = match self.method(ty::RESULT)? {
            crate::facts::Op::IsOk => (test, BOOL),
            crate::facts::Op::OkOr => {
                let payload = payload(t)?;
                let alt = self.typed(payload, next)?;
                (self.ssa.select(test, v, alt, payload), payload)
            }
            crate::facts::Op::OrElse => {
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
            let tag = self.ssa.field(v, 0, INT);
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
                return self.join(missing, (no, failed), (yes, success));
            }
            let test = self.success(code);
            let yes = self.ssa.start();
            self.pattern(value)?;
            self.end_args()?;
            (test, yes)
        } else {
            (arms && matches!(t, RANGE | WORDS..=END_LIST | TEXTS)).then_some(())?;
            let ty = item(t)?;
            let (v, _) = self.materialize((v, t));
            self.eat(LBracket)?;
            let size = self.bound(v);
            let n = self.ssa.int(0);
            let test = self.ssa.binary(Bin::Eq, size, n, BOOL);
            let yes = self.ssa.start();
            let mut len = 0;
            while self.kind() != RBracket {
                let at = self.ssa.int(len);
                let x = self.ssa.read(v, at, ty);
                self.pattern((x, ty))?;
                len += 1;
                if self.eat(Comma).is_none() {
                    break;
                }
            }
            self.ssa.set_int(n, len);
            self.eat(RBracket)?;
            (test, yes)
        };
        self.eat(KwThen)?;
        let a = self.expr(next)?;
        self.frame.outer = outer;
        self.locals.truncate(base);
        if payload.is_some() && self.kind() == TypeIdent {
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
        self.join(test, (yes, a), (no, b))
    }
}
