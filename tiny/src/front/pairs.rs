//! Tuple fields cross calls, branches and loop edges in source order.
use super::boxed::spread;
use super::{Arg, DefId, Front, Output, Type, Value};
use crate::check::{
    FAILED, LAST, NATS, NUM, NUMS, PAIR, RANGE, TRY_PAIR, TUPLE, Ty, integer, numerals,
};
use crate::ssa::{Inst, Val, narrow, wide};
use faun_syntax::lex::Kind::{
    Arrow, CallParen, Comma, Eq, Ident, KwElse, KwThen, LBrace, LParen, TypeIdent, Wild,
};
use faun_syntax::lex::Token;

// A group starts at its first field. Its width includes any group
// nested on the right. For example (a, (b, c, d)) has widths 4, 3, 0, 0.
#[derive(Clone, Copy)]
pub(super) struct Member {
    pub(super) value: Value,
    pub(super) width: u32,
}

/// Where the bracket that `tokens` starts with closes.
pub(super) fn closing(tokens: &[Token]) -> Option<usize> {
    let mut depth = 0;
    tokens.iter().position(|t| {
        depth += i32::from(t.kind.is_opening()) - i32::from(t.kind.is_closing());
        depth == 0
    })
}

impl Front<'_, '_> {
    pub(super) fn components(&self, first: Val) -> std::ops::Range<usize> {
        let i = first.index();
        i..i + wide(self.members[i].width)
    }

    pub(super) fn pair(&mut self, a: Value, b: Value) -> Option<Value> {
        self.tuple(&[a, b])
    }

    pub(super) fn tuple(&mut self, fields: &[Value]) -> Option<Value> {
        let whole;
        let fields = if let Some(fields) = self.whole_fields(fields)? {
            if fields.len() > 2 {
                return self.construct_tuple(&fields);
            }
            whole = fields;
            &whole
        } else {
            fields
        };
        let start = self.members.len();
        let tail = fields.last()?;
        let pair = fields.len() == 2 && !matches!(tail.1, PAIR | TUPLE);
        for (i, &value) in fields.iter().enumerate() {
            if i + 1 == fields.len() && matches!(value.1, PAIR | TUPLE) {
                let nested = self.components(value.0);
                for field in &self.members[nested.clone()] {
                    self.types.scalar(field.value.1)?;
                }
                self.members.extend_from_within(nested);
            } else {
                self.types.field(value.1, pair)?;
                self.members.push(Member { value, width: 0 });
            }
        }
        self.members[start].width = narrow(self.members.len() - start);
        Some((Val::new(start), if pair { PAIR } else { TUPLE }))
    }

    /// The fields of a tuple that needs some of them, or all of them if it has
    /// more than two, in one place. `None` if every one can have its own words.
    #[expect(clippy::option_option, reason = "making a tuple can fail")]
    fn whole_fields(&mut self, fields: &[Value]) -> Option<Option<Vec<Value>>> {
        let (&tail, rest) = fields.split_last()?;
        let mut pointers = false;
        for &(_, t) in fields {
            let t = self.types.root(t);
            pointers |= !(crate::check::scalar(t) || self.types.undecided(t) || t == TUPLE);
        }
        if !pointers {
            return Some(None);
        }
        let nested = |t| spread(t) || t == RANGE || t == FAILED;
        if fields.len() == 2 && !nested(rest[0].1) && (!nested(tail.1)) {
            return Some(None);
        }
        let all = fields.iter().map(|&v| self.boxed(v));
        Some(Some(all.collect::<Option<_>>()?))
    }

    pub(super) fn parts(&self, v: Val) -> (Value, Value) {
        let i = v.index();
        (self.members[i].value, self.members[i + 1].value)
    }

    /// Pass a value as argument `i` of a definition. One that names its types
    /// needs a list in place of a range.
    pub(super) fn pass(&mut self, v: Value, def: DefId, i: usize, concrete: bool) -> Option<Arg> {
        let v = if concrete { self.materialize(v) } else { v };
        if integer(v.1) && v.1 != NUM {
            self.inputs.push(v.0);
            return Some(Arg::Data(v.1));
        }
        self.accepts(def, i, v)?;
        let sure = self.attempts.sure.contains(&v);
        let v = if (sure || v.1 == PAIR) && self.takes_errors(def, i) {
            if let Some(arg) = self.only_error(v, def)? {
                return Some(arg);
            }
            self.like(v, PAIR)?
        } else {
            v
        };
        let v = self.sent(v, def, i)?;
        if v.1 == PAIR {
            let (left, right) = self.parts(v.0);
            self.inputs.extend([left.0, right.0]);
            let (x, y) = (self.settle(left, NUM)?, self.settle(right, NUM)?);
            return Some(Arg::Pair(self.types.root(x), self.types.root(y)));
        }
        let mut t = self.types.root(v.1);
        let mut value = v.0;
        if self.open(value, t) && !self.types.has_arguments(t) {
            let (file, d) = self.definition(def);
            let expected = match file.signature(d).map(|s| s.args[i]) {
                Some(Type::Data(t)) => t.into(),
                _ => NUM,
            };
            if expected == NUM && numerals(t) {
                value = self.another(value, t);
            }
            t = self.settle((value, t), expected)?;
        }
        self.inputs.push(value);
        Some(Arg::Data(t))
    }

    /// The argument for a value that is always an error. The type of the value
    /// that it leaves out can stay unknown.
    #[expect(clippy::option_option, reason = "the type of the error can be wrong")]
    fn only_error(&mut self, v: Value, def: DefId) -> Option<Option<Arg>> {
        if v.1 != PAIR || !self.carries(v) || !self.definition(def).1.cases() {
            return Some(None);
        }
        let (value, error) = self.parts(v.0);
        if self.ssa.number(value.0) != Some(-1) {
            return Some(None);
        }
        self.inputs.extend([value.0, error.0]);
        let t = self.settle(error, NUM)?;
        Some(Some(Arg::Pair(FAILED, self.types.root(t))))
    }

    /// Whether a parameter is a generic result whose error has a value.
    fn takes_errors(&self, def: DefId, i: usize) -> bool {
        let (file, d) = self.definition(def);
        let applied = |s: crate::index::Signature<'_>| matches!(s.args[i], Type::Applied(_, 2));
        self.valued && file.signature(d).is_some_and(applied)
    }

    /// Make a named literal again for a function that takes any list, so that a
    /// later use can still decide the numerals in the first one.
    fn another(&mut self, v: Val, t: Ty) -> Val {
        let named = self.locals[self.frame.base..].iter().any(|l| l.2 == v);
        let link = self.types.root(self.link(v));
        if !named || !self.types.undecided(link) {
            return v;
        }
        let Some(copy) = self.ssa.literal_again(v, t) else {
            return v;
        };
        self.numeral_item(copy);
        copy
    }

    /// Store an argument in the way that the callee reads it.
    fn sent(&mut self, v: Value, def: DefId, i: usize) -> Option<Value> {
        let t = self.types.root(v.1);
        // `Ok(3)` doesn't say how the callee stores an error.
        if !spread(t) && t != FAILED && self.width(t).is_none() && !self.attempts.sure.contains(&v)
        {
            return Some(v);
        }
        let (file, d) = self.definition(def);
        match file.signature(d).map(|s| s.args[i]) {
            Some(Type::Pair(..)) => self.like(v, PAIR),
            Some(Type::Data(t)) => {
                let v = self.like(v, t.into())?;
                self.boxed(v)
            }
            None if t == PAIR => Some(v),
            None if t == FAILED
                && let Some(id) = self.heads[def.index()].checked_sub(1) =>
            {
                let at = self.instances[wide(id)].args().start + i;
                let v = match self.args[at] {
                    Arg::Data(t) => self.like(v, t)?,
                    _ => v,
                };
                self.boxed(v)
            }
            _ => self.boxed(v),
        }
    }

    // A base clause can establish both result slots before a recursive call.
    pub(super) fn hint(&mut self, id: usize, value: Value) -> Option<()> {
        let result = self.types.root(self.instances[id].result);
        // A signature can already say that the function returns a cell.
        if matches!(value.1, PAIR | TRY_PAIR) && (spread(result) || result > LAST) {
            let (a, b) = self.parts(value.0);
            self.types.unify(self.instances[id].result, value.1)?;
            let layout =
                if let Some(Output::Pair(x, y)) = self.aggregates.get(&id).and_then(|a| a.output) {
                    let (a, b) = (self.settle(a, x)?, self.settle(b, y)?);
                    Output::Pair(self.types.common(x, a)?, self.types.common(y, b)?)
                } else if self.depth > 0 {
                    // Another clause can return a list of any integers here.
                    let (a, b) = (self.settle(a, NUM)?, self.settle(b, NUM)?);
                    let mut open = |t| {
                        if numerals(t) {
                            t - NUMS + NATS
                        } else {
                            self.types.open(t)
                        }
                    };
                    Output::Pair(open(a), open(b))
                } else {
                    return self.types.fail("a forward pair return needs a signature");
                };
            self.aggregates.entry(id).or_default().output = Some(layout);
        }
        Some(())
    }

    /// Give a function that calls itself first the result of a later clause, if that
    /// is a pair or an error that holds a value. Each takes two words.
    #[cold]
    pub(super) fn expect_pair(&mut self, id: usize) -> Option<()> {
        let (a, b) = if self.error_has_value(id) {
            self.valued = true;
            let [a, b] = [self.types.fresh(), self.types.fresh()];
            let result = |f: &mut Self, t| f.types.apply(crate::check::RESULT, vec![t]);
            (result(self, a)?, result(self, b)?)
        } else if self.ends_in_pair(id) {
            (self.types.fresh(), self.types.fresh())
        } else {
            return Some(());
        };
        self.types.unify(self.instances[id].result, PAIR)?;
        self.aggregates.entry(id).or_default().output = Some(Output::Pair(a, b));
        Some(())
    }

    /// Whether a value is a call whose result will take two words.
    fn awaits_pair(&mut self, (v, t): Value) -> bool {
        self.unknown(t)
            && self.ssa.call_args(v).map(|(id, _)| id).is_some_and(|id| {
                self.early(id) && (self.error_has_value(id) || self.ends_in_pair(id))
            })
    }

    /// Whether a branch or clause of a function is written `(a, b)`.
    #[cold]
    fn ends_in_pair(&self, id: usize) -> bool {
        let (file, d) = self.definition(self.instances[id].def);
        if d.signature != 0 || file.origin.is_some() {
            return false;
        }
        let tokens = &file.tokens[d.start()..d.end()];
        let mut starts = tokens
            .windows(2)
            .enumerate()
            .filter(|(_, t)| matches!(t[0].kind, Arrow | KwThen | KwElse) && t[1].kind == LParen);
        starts.any(|(i, _)| {
            let Some(end) = closing(&tokens[i + 1..]) else {
                return false;
            };
            let mut depth = 0;
            let commas = tokens[i + 1..=i + 1 + end].iter().filter(|t| {
                depth += i32::from(t.kind.is_opening()) - i32::from(t.kind.is_closing());
                depth == 1 && t.kind == Comma
            });
            commas.count() == 1
        })
    }

    pub(super) fn pattern(&mut self, value: Value) -> Option<()> {
        if self.eat(Wild).is_some() {
            return Some(());
        }
        if !matches!(self.kind(), Ident | LParen)
            || self.kind() == LParen && !matches!(value.1, TUPLE | PAIR)
        {
            return self.certainly(value);
        }
        if self.eat(LParen).is_some() {
            return self.tuple_pattern(value);
        }
        let name = self.take(Ident)?;
        if Some(name) == self.frame.host || (self.frame.id == 0 && name == "args") {
            return self.types.fail("unsupported local binding");
        }
        self.available(name, self.frame.outer)?;
        let ty = self.types.root(value.1);
        if !matches!(ty, PAIR | RANGE | FAILED) {
            self.types.field(ty, true)?;
        }
        self.locals.push((name, Arg::Data(ty), value.0));
        Some(())
    }

    /// Field `i` of a tuple, stored at `at`, and whether it is a group that
    /// contains the remaining fields.
    pub(super) fn member(&self, i: usize, at: usize) -> (Value, bool) {
        let Member { value, width } = self.members[at];
        if i == 0 || width == 0 {
            return (value, false);
        }
        let t = if width == 2 { PAIR } else { TUPLE };
        ((Val::new(at), t), true)
    }

    fn tuple_pattern(&mut self, (v, t): Value) -> Option<()> {
        matches!(t, TUPLE | PAIR).then_some(())?;
        let base = self.locals.len();
        for (i, k) in self.components(v).enumerate() {
            self.separator(i)?;
            let (value, last) = self.member(i, k);
            self.pattern(value)?;
            if last {
                break;
            }
        }
        self.distinct(base)?;
        self.end_args()
    }

    /// Check that a pattern binds each name once.
    pub(super) fn distinct(&mut self, base: usize) -> Option<()> {
        for i in base..self.locals.len() {
            if self.locals[base..i].iter().any(|x| x.0 == self.locals[i].0) {
                return self.types.fail("duplicate binding in a pattern");
            }
        }
        Some(())
    }

    pub(super) fn bindings(&mut self, next: u16) -> Option<()> {
        loop {
            let start = self.frame.at;
            let tokens = &self.frame.tokens[start..];
            let width = match self.kind() {
                Ident | Wild => 1,
                TypeIdent if tokens.get(1)?.kind == CallParen => closing(&tokens[1..])? + 2,
                LBrace => closing(tokens)? + 1,
                LParen
                    if tokens.get(2)?.kind == Comma
                        || matches!(tokens[1].kind, LBrace | LParen) =>
                {
                    closing(tokens)? + 1
                }
                _ => break,
            };
            if tokens.get(width)?.kind != Eq {
                break;
            }
            self.frame.at += width + 1;
            let first = self.ssa.ssa().code.len();
            let mut value = self.expr(next)?;
            if tokens[0].kind == Wild && self.scalar(value.1) {
                self.discard_call(first, value.0);
            }
            if width > 1 || self.awaits_pair(value) {
                value = self.resolve_argument(value)?;
            }
            let end = self.frame.at;
            self.frame.at = start;
            self.pattern(value)?;
            self.eat(Eq)?;
            self.frame.at = end;
        }
        Some(())
    }

    // Check the call but discard it before ownership counts its tree arguments.
    // An earlier binding can also name the last call, as in x = f(y), _ = x.
    fn discard_call(&mut self, first: usize, result: Val) {
        let code = &self.ssa.ssa().code;
        if code.len() > first
            && let Some(&(v, Inst::Call(f, _))) = code.last()
            && v == result
            && !self.definition(self.instances[f.index()].def).1.returns()
        {
            self.ssa.edit().code.pop();
        }
    }
}
