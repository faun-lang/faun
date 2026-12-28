// A pair names two SSA values. Its fields cross calls and branches separately.
use super::{Arg, DefId, Front, Type, Value};
use crate::check::{NATS, NUM, NUMS, PAIR, RANGE, TRY_PAIR, TUPLE, numerals};
use crate::ssa::Val;
use faun_syntax::lex::Kind::{
    CallParen, Comma, Eq, Ident, LBrace, LParen, RBrace, RParen, TypeIdent, Wild,
};

impl Front<'_, '_> {
    pub(super) fn pair(&mut self, a: Value, b: Value) -> Option<Value> {
        self.types.field(a.1, true)?;
        if b.1 == TUPLE {
            return self.tuple(&[a, b], &[]);
        }
        self.types.field(b.1, true)?;
        self.pairs.push((a, b));
        Some((Val::new(self.pairs.len() - 1), PAIR))
    }

    pub(super) fn tuple(&mut self, fields: &[Value], groups: &[usize]) -> Option<Value> {
        let mut tail = *fields.last()?;
        // A pair tag within the chain starts a nested tuple.
        if tail.1 == TUPLE {
            tail.1 = PAIR;
        }
        for (i, &v) in fields[..fields.len() - 1].iter().enumerate().rev() {
            if groups.binary_search(&(i + 1)).is_ok() {
                tail.1 = PAIR;
            }
            self.pairs.push((v, tail));
            tail = (Val::new(self.pairs.len() - 1), TUPLE);
        }
        Some(tail)
    }

    pub(super) fn tuple_values(&mut self, mut value: Value) -> Option<(Vec<Value>, Vec<usize>)> {
        let mut fields = Vec::new();
        let mut groups = Vec::new();
        (value.1 == TUPLE).then_some(())?;
        while matches!(value.1, TUPLE | PAIR) {
            if value.1 == PAIR {
                groups.push(fields.len());
            }
            let (x, rest) = self.pairs[value.0.index()];
            self.types.scalar(x.1)?;
            fields.push(x);
            value = rest;
        }
        self.types.scalar(value.1)?;
        fields.push(value);
        Some((fields, groups))
    }

    pub(super) fn split(&self, (v, t): Value) -> Option<(Value, Value)> {
        (t == PAIR).then(|| self.pairs[v.index()])
    }

    pub(super) fn parts(&self, (v, t): Value) -> Option<(Value, Value)> {
        matches!(t, PAIR | TRY_PAIR).then(|| self.pairs[v.index()])
    }

    /// Pass a value as argument `i` of a definition. One that names its types
    /// needs a list in place of a range.
    pub(super) fn pass(&mut self, v: Value, def: DefId, i: usize, concrete: bool) -> Option<Arg> {
        let v = if concrete { self.materialize(v) } else { v };
        if let Some((a, b)) = self.split(v) {
            self.inputs.extend([a.0, b.0]);
            let (x, y) = (self.settle(a, NUM)?, self.settle(b, NUM)?);
            return Some(Arg::Pair(self.types.root(x), self.types.root(y)));
        }
        self.inputs.push(v.0);
        let mut t = self.types.root(v.1);
        if self.open(v.0, t) {
            let (file, d) = self.definition(def);
            let expected = match file.signature(d).map(|s| s.args[i]) {
                Some(Type::Data(t)) => t.into(),
                _ => NUM,
            };
            t = self.settle((v.0, t), expected)?;
        }
        Some(Arg::Data(t))
    }

    // A base clause can establish both result slots before a recursive call.
    pub(super) fn hint(&mut self, id: usize, value: Value) -> Option<()> {
        if let Some((a, b)) = self.parts(value) {
            let expected = self.results.get(&id).map_or((NUM, NUM), |&r| r);
            let (a, b) = (self.settle(a, expected.0)?, self.settle(b, expected.1)?);
            self.types.unify(self.instances[id].result, value.1)?;
            if let Some((x, y)) = self.results.get_mut(&id) {
                *x = self.types.common(*x, a)?;
                *y = self.types.common(*y, b)?;
            } else if self.depth > 0 {
                // Another clause can return a list of any integers here.
                let open = |types: &mut crate::check::Types, t| {
                    if numerals(t) {
                        t - NUMS + NATS
                    } else {
                        types.open(t)
                    }
                };
                let open = (open(&mut self.types, a), open(&mut self.types, b));
                self.results.insert(id, open);
            } else {
                return self.types.fail("a forward pair return needs a signature");
            }
        }
        Some(())
    }

    pub(super) fn pattern(&mut self, value: Value) -> Option<()> {
        if self.eat(Wild).is_some() {
            return Some(());
        }
        if self.kind() == LBrace {
            return self.record_pattern(value);
        }
        if !matches!(self.kind(), Ident | LParen)
            || self.kind() == LParen && !matches!(value.1, TUPLE | PAIR)
        {
            return self.certainly(value);
        }
        if self.eat(LParen).is_some() {
            let base = self.locals.len();
            let mut rest = value;
            loop {
                matches!(rest.1, TUPLE | PAIR).then_some(())?;
                let (a, mut b) = self.pairs[rest.0.index()];
                self.pattern(a)?;
                self.eat(Comma)?;
                if b.1 != TUPLE {
                    if b.1 == PAIR && rest.1 == TUPLE {
                        b.1 = TUPLE;
                    }
                    self.pattern(b)?;
                    break;
                }
                rest = b;
            }
            for i in base..self.locals.len() {
                if self.locals[base..i].iter().any(|x| x.0 == self.locals[i].0) {
                    return self.types.fail("duplicate pair binding");
                }
            }
            return self.end_args();
        }
        let name = self.take(Ident)?;
        if Some(name) == self.frame.host || (self.frame.id == 0 && name == "args") {
            return self.types.fail("unsupported local binding");
        }
        self.available(name, self.frame.outer)?;
        let ty = self.types.root(value.1);
        if !matches!(ty, PAIR | RANGE) {
            self.types.field(ty, true)?;
        }
        self.locals.push((name, Arg::Data(ty), value.0));
        Some(())
    }

    pub(super) fn bindings(&mut self, next: u16) -> Option<()> {
        loop {
            let start = self.frame.at;
            let tokens = &self.frame.file.tokens[start..];
            let width = match self.kind() {
                Ident | Wild => 1,
                TypeIdent if tokens.get(1)?.kind == CallParen => {
                    let mut depth = 0;
                    let end = tokens[1..].iter().position(|t| {
                        depth += i32::from(t.kind.is_opening()) - i32::from(t.kind.is_closing());
                        depth == 0
                    });
                    end? + 2
                }
                LBrace => tokens.iter().position(|t| t.kind == RBrace)? + 1,
                LParen if tokens.get(2)?.kind == Comma => {
                    let mut depth = 0;
                    tokens.iter().position(|t| {
                        depth += i32::from(t.kind == LParen) - i32::from(t.kind == RParen);
                        depth == 0
                    })? + 1
                }
                _ => break,
            };
            if tokens.get(width)?.kind != Eq {
                break;
            }
            self.frame.at += width + 1;
            let value = self.expr(next)?;
            let end = self.frame.at;
            self.frame.at = start;
            self.pattern(value)?;
            self.eat(Eq)?;
            self.frame.at = end;
        }
        Some(())
    }
}
