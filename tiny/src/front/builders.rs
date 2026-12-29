//! `f.{a: x, b: y, c: z}` calls `f` for each field after the first:
//!
//! ```text
//! f(f(x, y, |a, b| (a, b)), z, |(a, b), c| {a, b, c})
//! ```
//!
//! The index lists the record itself as the last function.
use super::{Arg, Def, DefId, Derived, Front, Value};
use crate::ssa::Val;
use faun_syntax::lex::Kind::{Colon, Comma, Dot, Ident, LBrace, RBrace, Wild};

impl<'a> Front<'a, '_> {
    /// The fields after `f`, and then the calls.
    #[cold]
    pub(super) fn builder(&mut self, f: DefId, next: u16) -> Option<Value> {
        self.eat(Dot)?;
        let start = self.frame.at;
        self.eat(LBrace)?;
        let mut values = Vec::new();
        while self.kind() != RBrace {
            if self.eat(Wild).is_some() {
                self.eat(Colon)?;
            } else {
                self.take(Ident)?;
                if self.eat(Colon).is_none() {
                    matches!(self.kind(), Comma | RBrace).then_some(())?;
                    self.frame.at -= 1;
                }
            }
            values.push(self.expr(next)?);
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.eat(RBrace)?;
        let [first, middle @ .., last] = &values[..] else {
            return self.types.fail("a record builder needs two fields or more");
        };
        let file = self.frame.file;
        let record = DefId::new(file.base + file.callback(start)?)?;
        let pair = DefId::new(Derived::ALL.len())?;
        let mut so_far = *first;
        for &value in middle {
            so_far = self.combine(f, so_far, value, pair)?;
        }
        self.combine(f, so_far, *last, record)
    }

    fn combine(&mut self, f: DefId, a: Value, b: Value, with: DefId) -> Option<Value> {
        let base = self.inputs.len();
        let mut args = [Arg::Callback(with); 3];
        for (i, value) in [a, b].into_iter().enumerate() {
            let value = self.resolve_argument(value)?;
            args[i] = self.pass(value, f, i, true)?;
        }
        self.dispatch(f, &mut args, base, true)
    }

    /// The record of a builder, from nested pairs of its fields and the last one.
    #[cold]
    pub(super) fn built(&mut self, d: Def) -> Option<Value> {
        let [a, b] = self.args[self.instances[self.frame.id].args()] else {
            return None;
        };
        let mut rest = self.parameter_value(a, Val::new(0))?;
        let last = self.parameter_value(b, Val::new(self.slots(a)))?;
        let names = self.built_names(d);
        let mut fields = vec![last];
        for _ in 2..names.len() {
            let [before, field] = self.members_of(rest)?[..] else {
                return None;
            };
            fields.push(field);
            rest = before;
        }
        fields.push(rest);
        let fields = names.into_iter().zip(fields.into_iter().rev());
        let mut fields: Vec<_> = fields.filter(|f| f.0 != "_").collect();
        self.whole_record(&mut fields, None, None)
    }

    pub(super) fn parameter_value(&mut self, arg: Arg, slot: Val) -> Option<Value> {
        match arg {
            Arg::Data(t) => Some((slot, t)),
            Arg::Pair(a, b) => self.pair((slot, a), (slot + 1, b)),
            Arg::Callback(_) | Arg::Type(_) => None,
        }
    }

    fn built_names(&self, d: Def) -> Vec<&'a str> {
        let file = self.frame.file;
        let mut names = Vec::new();
        let mut depth = 0;
        for pair in file.tokens[d.start()..].windows(2) {
            let (before, token) = (pair[0].kind, pair[1]);
            depth += i32::from(before.is_opening()) - i32::from(before.is_closing());
            if depth == 0 {
                break;
            }
            if depth == 1 && matches!(before, LBrace | Comma) && token.kind != RBrace {
                names.push(token.text(file.source));
            }
        }
        names
    }
}
