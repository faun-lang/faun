//! Ordinary calls to library definitions share the user's specialization queue.
use super::{
    Arg, DefId, EXPR_DEPTH, Front, Index, Length, Value,
    loops::{ARRAY, item, list_of},
};
use crate::{
    Bin, Inst,
    check::*,
    native::ARG_NAT,
    standard::{Entry, STANDARD, ty},
};
use faun_syntax::lex::Kind::*;
use std::cell::OnceCell;

#[derive(Default)]
pub(super) struct Library(OnceCell<Vec<OnceCell<Box<Index<'static>>>>>);

impl<'a> Front<'a, '_> {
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

    pub(super) fn cons(&mut self, x: usize, tail: usize, ty: Ty) -> usize {
        self.ssa.call(ARG_NAT + 18, &[x, tail], ty)
    }
    pub(super) fn concat(&mut self, a: usize, b: usize, ty: Ty) -> usize {
        self.ssa.call(ARG_NAT + 19, &[a, b], ty)
    }

    pub(super) fn materialize(&mut self, v: Value) -> Value {
        if self.types.root(v.1) != RANGE {
            return v;
        }
        let z = self.ssa.int(0);
        let dst = self.ssa.call(ARRAY, &[z, v.0], WORDS);
        let (header, i) = self.ssa.loop_start(v.0, z, (z, INT), None);
        self.ssa.store(dst, i, i);
        self.ssa.loop_end(header, i, i + 1, None);
        self.bounds.insert(dst, Length::Local(v.0));
        (dst, WORDS)
    }

    pub(super) fn literal_list(&mut self, next: u16) -> Option<Value> {
        self.take(LBracket)?;
        let list = self.list_items(next)?;
        self.take(RBracket)?;
        Some(list)
    }

    fn list_items(&mut self, next: u16) -> Option<Value> {
        let start = self.ssa.code.len();
        let base = self.inputs.len();
        let mut t = EMPTY;
        while self.kind() != RBracket && self.kind() != Star {
            let (x, u) = self.expr(next)?;
            let list = list_of(self.types.root(u))?;
            t = self.types.common(t, list)?;
            self.inputs.push(x);
            if self.take(Comma).is_none() {
                break;
            }
        }
        let tail = if self.take(Star).is_some() {
            let v = self.expr(next)?;
            let (v, u) = self.materialize(v);
            t = self.types.common(t, u)?;
            if self.take(Comma).is_some() && self.kind() != RBracket {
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
            return Some((head.map_or(tail, |x| self.cons(x, tail, t)), t));
        }
        let code = &self.ssa.code[start..];
        if tail.is_none()
            && code.len() == len
            && code
                .iter()
                .zip(values)
                .all(|((v, op), x)| v == x && matches!(op, Inst::Num(_)))
        {
            let words = code.iter().map(|(_, op)| match op {
                Inst::Num(n) => *n,
                _ => unreachable!(),
            });
            if self.ssa.constant
                && t == WORDS
                && self.types.root(self.instances[self.frame.id].result) == DWORDS
            {
                words
                    .clone()
                    .all(|n| u32::try_from(n).is_ok())
                    .then_some(())?;
                t = DWORDS;
            }
            let first = self.ssa.literals.len().try_into().ok()?;
            self.ssa.literals.extend(words);
            self.ssa.code.truncate(start);
            self.inputs.truncate(base);
            self.ssa.types.truncate(self.ssa.types.len() - len);
            let end = self.ssa.literals.len().try_into().ok()?;
            let dst = self.ssa.bind(Inst::Literal(first, end), t);
            self.bounds.insert(dst, Length::Exact(len));
            return Some((dst, t));
        }
        let zero = self.ssa.int(0);
        let n = self.ssa.int(len.try_into().ok()?);
        let dst = self.ssa.call(ARRAY, &[zero, n], t);
        self.bounds.insert(dst, Length::Exact(len));
        for (i, &x) in values.iter().enumerate() {
            let at = self.ssa.int(i.try_into().ok()?);
            self.ssa.store(dst, at, x);
        }
        self.inputs.truncate(base);
        Some((tail.map_or(dst, |v| self.concat(dst, v, t)), t))
    }
}

impl Front<'_, '_> {
    // An unannotated callee can determine the representation used by the caller.
    pub(super) fn force(&mut self, id: usize) -> Option<()> {
        use std::mem::take;
        if self.depth >= 96 {
            return None;
        }
        let saved = (
            take(&mut self.ssa),
            take(&mut self.pairs),
            take(&mut self.bounds),
            take(&mut self.flags),
        );
        self.depth += 1;
        self.function(id)?;
        self.depth -= 1;
        (self.ssa, self.pairs, self.bounds, self.flags) = saved;
        Some(())
    }

    // Each bit represents one combination of empty/nonempty arguments.
    // Only project the head and tail after all tests for the clause pass.
    pub(super) fn matching(&mut self, end: usize, remaining: u64) -> Option<Value> {
        let id = self.frame.id;
        let mut slot = 0;
        let mut test = None;
        let mut covered = remaining;
        let mut fields = vec![];
        for (i, p) in self.instances[id].args().enumerate() {
            let arg = self.args[p];
            let v = slot;
            slot += self.slots(arg);
            let at = self.frame.at;
            if i != 0 {
                self.take(Comma)?;
            }
            if matches!(self.kind(), Ident | Wild | LParen | LBrace) {
                self.frame.at = at;
                self.local(i, arg, v)?;
                if self.take(KwIs).is_none() {
                    continue;
                }
            }
            let Arg::Data(t) = arg else { return None };
            let t = self.types.root(t);
            let (x, nonempty) = if self.take(LBracket).is_some() {
                let list = if t > LAST || t == EMPTY {
                    self.types.common(t, WORDS)?
                } else {
                    t
                };
                if !matches!(list, WORDS..=RECORDS) {
                    return self.types.fail("expected a list");
                }
                let ty = item(list)?;
                let more = self.kind() != RBracket;
                if more {
                    let head = self.take(Ident).or_else(|| self.take(Wild))?;
                    self.take(Comma)?;
                    self.take(Star)?;
                    let tail = self.take(Ident).unwrap_or("_");
                    fields.push((v, ty, list, head, tail));
                }
                self.take(RBracket)?;
                (self.ssa.bind(Inst::Length(v), INT), more)
            } else if t == BOOL {
                let tag = self.take(TypeIdent)?;
                matches!(tag, ty::TRUE | ty::FALSE).then_some(())?;
                (v, tag == ty::TRUE)
            } else {
                self.types.unify(t, INT)?;
                if self.take(Number) == Some("0") {
                    (v, false)
                } else {
                    (self.take(TypeIdent)? == ty::SUCC).then_some(())?;
                    self.take(CallParen)?;
                    let one = self.ssa.int(1);
                    let n = self.ssa.binary(Bin::Sub, v, one, INT);
                    self.pattern((n, INT))?;
                    self.end_args()?;
                    (v, true)
                }
            };
            let mask = *[
                0xaaaa_aaaa_aaaa_aaaa,
                0xcccc_cccc_cccc_cccc,
                0xf0f0_f0f0_f0f0_f0f0,
                0xff00_ff00_ff00_ff00,
                0xffff_0000_ffff_0000,
                0xffff_ffff_0000_0000u64,
            ]
            .get(i)?;
            covered &= if nonempty { mask } else { !mask };
            let zero = self.ssa.int(0);
            let cmp = if nonempty { Bin::Ne } else { Bin::Eq };
            let ok = self.ssa.binary(cmp, x, zero, BOOL);
            test = Some(test.map_or(ok, |a| self.ssa.binary(Bin::And, a, ok, BOOL)));
        }
        self.end_args()?;
        if covered == 0 {
            return self.types.fail("unreachable clause");
        }
        let yes = if covered == remaining {
            0
        } else {
            self.ssa.start(None)
        };
        for (v, t, list, head, tail) in fields {
            if head != "_" {
                let zero = self.ssa.int(0);
                let x = self.ssa.read(v, zero, t);
                self.available(head, self.locals.len())?;
                self.locals.push((head, Arg::Data(t), x));
            }
            if tail != "_" {
                let xs = self.ssa.call(ARG_NAT + 20, &[v], list);
                self.available(tail, self.locals.len())?;
                self.locals.push((tail, Arg::Data(list), xs));
            }
        }
        let a = if self.take(Arrow).is_some() {
            self.expr(EXPR_DEPTH)?
        } else {
            self.guards(EXPR_DEPTH, end, covered)?
        };
        self.hint(id, a)?;
        if matches!(self.types.root(a.1), WORDS..=RECORDS) {
            self.types.unify(self.instances[id].result, a.1)?;
        }
        if self.frame.at == end {
            if covered != remaining {
                return self.types.fail("missing clause");
            }
            return Some(a);
        }
        if yes == 0 {
            return None;
        }
        self.take(Ident)?;
        self.take(CallParen)?;
        self.locals.truncate(self.frame.base);
        let no = self.ssa.start(None);
        let b = self.matching(end, remaining ^ covered)?;
        self.join(test?, yes, a, no, b)
    }

    fn success(&mut self, v: usize) -> usize {
        let missing = self.ssa.int(-1);
        self.ssa.binary(Bin::Ne, v, missing, BOOL)
    }

    pub(super) fn result_method(&mut self, v: usize, t: Ty, next: u16) -> Option<Value> {
        let test = self.success(v);
        let value = match self.method(ty::RESULT)? {
            crate::facts::Op::IsOk => (test, BOOL),
            crate::facts::Op::OkOr => {
                let payload = if t == TRY_NAT { NAT } else { WORDS };
                let alt = self.typed(payload, next)?;
                (
                    self.ssa
                        .branch(test, payload, |_, ok| if ok { v } else { alt }),
                    payload,
                )
            }
            crate::facts::Op::OrElse => {
                self.take(Bar)?;
                self.take(Wild)?;
                self.take(Bar)?;
                let yes = self.ssa.start(None);
                let no = self.ssa.start(None);
                let alt = self.typed(t, next)?;
                (self.ssa.join(test, yes, v, no, alt, t), t)
            }
            _ => return None,
        };
        self.end_args()?;
        Some(value)
    }

    // A fixed list or successful result, with a fallback arm.
    pub(super) fn match_value(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        let t = self.types.root(t);
        self.take(KwIs)?;
        self.take(LParen)?;
        let base = self.locals.len();
        let outer = self.frame.outer;
        self.frame.outer = base;
        let result = matches!(t, TRY_NAT | TRY_WORDS);
        let (test, yes) = if result {
            (self.take(TypeIdent)? == ty::OK).then_some(())?;
            self.take(CallParen)?;
            let test = self.success(v);
            let yes = self.ssa.start(None);
            self.pattern((v, if t == TRY_NAT { NAT } else { WORDS }))?;
            self.end_args()?;
            (test, yes)
        } else {
            matches!(t, RANGE | WORDS..=RECORDS | TEXTS).then_some(())?;
            let ty = item(t)?;
            let (v, _) = self.materialize((v, t));
            self.take(LBracket)?;
            let size = self.bound(v);
            let count = self.ssa.code.len();
            let n = self.ssa.int(0);
            let test = self.ssa.binary(Bin::Eq, size, n, BOOL);
            let yes = self.ssa.start(None);
            let mut len = 0;
            while self.kind() != RBracket {
                let at = self.ssa.int(len);
                let x = self.ssa.read(v, at, ty);
                self.pattern((x, ty))?;
                len += 1;
                if self.take(Comma).is_none() {
                    break;
                }
            }
            self.ssa.code[count].1 = Inst::Num(len);
            self.take(RBracket)?;
            (test, yes)
        };
        self.take(KwThen)?;
        let a = self.expr(next)?;
        self.frame.outer = outer;
        self.locals.truncate(base);
        if result && self.kind() == TypeIdent {
            (self.take(TypeIdent)? == ty::ERROR).then_some(())?;
            self.take(CallParen)?;
            self.take(Wild)?;
            self.end_args()?;
        } else {
            self.take(Wild)?;
        }
        self.take(KwThen)?;
        let no = self.ssa.start(None);
        let b = self.expr(next)?;
        self.take(RParen)?;
        self.join(test, yes, a, no, b)
    }
}
