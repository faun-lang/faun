// A pair names two SSA values. Its fields cross calls and branches separately.
use super::{Arg, Front, Type, Value};
use crate::check::{FLAGS, LONGS, PAIR, RANGE, WORDS};
use faun_syntax::lex::Kind::{Comma, Eq, Ident, LBrace, LParen, RBrace, RParen, Wild};

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn pair(&mut self, a: Value, b: Value) -> Option<Value> {
        for (_, t) in [a, b] {
            if !matches!(self.types.root(t), WORDS..=LONGS | crate::check::EMPTY) {
                self.types.scalar(t)?;
            }
        }
        self.pairs.push((a, b));
        Some((self.pairs.len() - 1, PAIR))
    }

    pub(super) fn split(&self, (v, t): Value) -> Option<(Value, Value)> {
        (t == PAIR).then(|| self.pairs[v])
    }

    pub(super) fn pass(&mut self, v: Value, values: &mut Vec<usize>) -> Arg {
        if let Some(((a, x), (b, y))) = self.split(v) {
            values.extend([a, b]);
            Arg::Pair(self.types.root(x), self.types.root(y))
        } else {
            values.push(v.0);
            Arg::Data(self.types.root(v.1))
        }
    }

    pub(super) fn pair_result(&self, id: usize) -> Option<(usize, usize)> {
        let (file, d) = self.definition(self.instances[id].def);
        let Type::Pair(x, y) = file.signature(d)?.result else {
            return None;
        };
        Some((x, y))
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
            self.pattern(a)?;
            self.take(Comma)?;
            self.pattern(b)?;
            return self.end_args();
        }
        let name = self.take(Ident)?;
        if Some(name) == self.frame.host || (self.frame.id == 0 && name == "args") {
            return self.types.fail("unsupported local binding");
        }
        let ty = self.types.root(value.1);
        if !matches!(
            ty,
            PAIR | RANGE | FLAGS | crate::check::EMPTY | crate::check::RECORD | WORDS..=LONGS
        ) {
            self.types.scalar(ty)?;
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
            let value = self.expr(0, next)?;
            let end = self.frame.at;
            self.frame.at = start;
            self.pattern(value)?;
            self.take(Eq)?;
            self.frame.at = end;
        }
        Some(())
    }
}
