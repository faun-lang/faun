// A pair names two SSA values. Its fields cross calls and branches separately.
use super::{Arg, Front, Value};
use crate::check::{FLAGS, PAIR, RANGE, RECORD};
use faun_syntax::lex::Kind::{Comma, Eq, Ident, LBrace, LParen, RBrace, RParen, Wild};

impl Front<'_, '_> {
    pub(super) fn pair(&mut self, a: Value, b: Value) -> Option<Value> {
        self.types.field(a.1, true)?;
        self.types.field(b.1, true)?;
        self.pairs.push((a, b));
        Some((self.pairs.len() - 1, PAIR))
    }

    pub(super) fn split(&self, (v, t): Value) -> Option<(Value, Value)> {
        (t == PAIR).then(|| self.pairs[v])
    }

    pub(super) fn pass(&mut self, v: Value) -> Arg {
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
        if let Some(((_, a), (_, b))) = self.split(value) {
            self.types.unify(self.instances[id].result, PAIR)?;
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
        if self.take(Wild).is_some() {
            return Some(());
        }
        if self.kind() == LBrace {
            return self.record_pattern(value);
        }
        if self.take(LParen).is_some() {
            let (a, b) = self.split(value)?;
            let base = self.locals.len();
            self.pattern(a)?;
            self.take(Comma)?;
            self.pattern(b)?;
            if let [a, b] = &self.locals[base..]
                && a.0 == b.0
            {
                return self.types.fail("duplicate pair binding");
            }
            return self.end_args();
        }
        let name = self.take(Ident)?;
        if Some(name) == self.frame.host || (self.frame.id == 0 && name == "args") {
            return self.types.fail("unsupported local binding");
        }
        self.available(name, self.frame.outer)?;
        let ty = self.types.root(value.1);
        if !matches!(ty, PAIR | RANGE | FLAGS | RECORD) {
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
                LParen if tokens.get(4).is_some_and(|t| t.kind == RParen) => 5,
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
            self.take(Eq)?;
            self.frame.at = end;
        }
        Some(())
    }
}
