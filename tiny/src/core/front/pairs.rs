//! Tuple fields cross calls, branches and loop edges in source order.
use super::{Arg, DefId, Front, Type, Value};
use crate::check::{NATS, NUM, NUMS, PAIR, RANGE, TRY_PAIR, TUPLE, numerals};
use crate::ssa::{Val, narrow, wide};
use faun_syntax::lex::Kind::{Comma, Eq, Ident, LBrace, LParen, RBrace, RParen, Wild};

// A group starts at its first field. Its width includes any group
// nested on the right. For example (a, (b, c, d)) has widths 4, 3, 0, 0.
#[derive(Clone, Copy)]
pub(super) struct Member {
    pub(super) value: Value,
    pub(super) width: u32,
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

    pub(super) fn parts(&self, v: Val) -> (Value, Value) {
        let i = v.index();
        (self.members[i].value, self.members[i + 1].value)
    }

    /// Pass a value as argument `i` of a definition. One that names its types
    /// needs a list in place of a range.
    pub(super) fn pass(&mut self, v: Value, def: DefId, i: usize, concrete: bool) -> Option<Arg> {
        let v = if concrete { self.materialize(v) } else { v };
        if v.1 == PAIR {
            let (left, right) = self.parts(v.0);
            self.inputs.extend([left.0, right.0]);
            let (x, y) = (self.settle(left, NUM)?, self.settle(right, NUM)?);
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
        if matches!(value.1, PAIR | TRY_PAIR) {
            let (a, b) = self.parts(value.0);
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
        if self.eat(LParen).is_some() {
            return self.tuple_pattern(value);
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

    fn tuple_pattern(&mut self, (v, t): Value) -> Option<()> {
        matches!(t, TUPLE | PAIR).then_some(())?;
        let base = self.locals.len();
        for (i, k) in self.components(v).enumerate() {
            self.separator(i)?;
            if i > 0 && self.members[k].width != 0 {
                let nested = if self.members[k].width == 2 {
                    PAIR
                } else {
                    TUPLE
                };
                self.pattern((Val::new(k), nested))?;
                break;
            }
            self.pattern(self.members[k].value)?;
        }
        for i in base..self.locals.len() {
            if self.locals[base..i].iter().any(|x| x.0 == self.locals[i].0) {
                return self.types.fail("duplicate pair binding");
            }
        }
        self.end_args()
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
