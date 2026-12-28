// A pair names two SSA values. Its fields cross calls and branches separately.
use super::{Arg, Front, Value};
use crate::check::{PAIR, RANGE, TUPLE};
use crate::ssa::Val;
use faun_syntax::lex::Kind::{Comma, Eq, Ident, LBrace, LParen, RBrace, RParen, Wild};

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

    pub(super) fn tuple(&mut self, fields: &[Value], mut groups: &[usize]) -> Option<Value> {
        let mut tail = *fields.last()?;
        // A pair tag within the chain starts a nested tuple.
        if tail.1 == TUPLE {
            tail.1 = PAIR;
        }
        for (i, &v) in fields[..fields.len() - 1].iter().enumerate().rev() {
            if groups.last() == Some(&(i + 1)) {
                groups = &groups[..groups.len() - 1];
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
        matches!(t, PAIR | crate::check::TRY_PAIR).then(|| self.pairs[v.index()])
    }

    pub(super) fn pass(&mut self, v: Value) -> Arg {
        let v = self.materialize(v);
        if let Some(((a, x), (b, y))) = self.split(v) {
            self.inputs.extend([a, b]);
            Arg::Pair(self.types.root(x), self.types.root(y))
        } else {
            self.inputs.push(v.0);
            Arg::Data(self.types.root(v.1))
        }
    }

    // A base clause can establish both result slots before a recursive call.
    pub(super) fn hint(&mut self, id: usize, value: Value) -> Option<()> {
        if let Some(((_, a), (_, b))) = self.parts(value) {
            self.types.unify(self.instances[id].result, value.1)?;
            if let Some((x, y)) = self.results.get_mut(&id) {
                *x = self.types.common(*x, a)?;
                *y = self.types.common(*y, b)?;
            } else if self.depth > 0 {
                self.results.insert(id, (a, b));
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
        if ty == crate::check::DATA {
            // Only parameters and unpacked children participate in reference counting.
            let (_, d) = self.definition(self.instances[self.frame.id].def);
            let f = self.frame;
            if f.file
                .tokens
                .get(f.at..d.end())?
                .iter()
                .filter(|t| t.kind == Ident && t.text(f.file.source) == name)
                .nth(1)
                .is_some()
            {
                return self.types.fail("recursive local used more than once");
            }
        } else if !matches!(ty, PAIR | RANGE) {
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
