//! Lower a chain of list operations when its final sum is known.
use super::{Arg, Expr, Front, Length, Value};
use crate::check::{BOOL, INT, ITEMS, RANGE};
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, Ident, LBracket, Minus, Number, RBracket, RParen,
};

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn literal(&mut self) -> Option<Value> {
        if DIRECT {
            return None;
        }
        self.take(LBracket)?;
        let mut values = vec![];
        while self.kind() != RBracket {
            let start = self.frame.at;
            self.take(Minus);
            self.take(Number)?;
            let number = self.frame.file.text(start, self.frame.at);
            values.push(number.parse().ok()?);
            if self.take(Comma).is_none() {
                break;
            }
        }
        self.take(RBracket)?;
        Some((self.add(Expr::Literal(values)), ITEMS))
    }

    pub(super) fn range(&mut self, next: u16) -> Option<Value> {
        if DIRECT {
            return None;
        }
        self.method(Ident, "range")?;
        let (bound, ty) = self.expr(0, next)?;
        self.types.unify(ty, INT)?;
        self.take(RParen)?;
        Some((self.add(Expr::Range(bound)), RANGE))
    }

    pub(super) fn sequence(&mut self, (mut input, ty): Value, next: u16) -> Option<Value> {
        if DIRECT || self.frame.element.is_some() {
            return None;
        }
        if self.types.root(ty) == ITEMS {
            let length = match self.length(input) {
                Some(Length::Exact(n)) => Some(n),
                _ => None,
            };
            input = self.add(Expr::Items(input, length));
        } else {
            self.types.unify(ty, RANGE)?;
        }
        for _ in 0..128 {
            self.take(Dot)?;
            let op = self.take(Ident)?;
            self.take(CallParen)?;
            if op == "sum" {
                self.take(RParen)?;
                return Some((self.add(Expr::Sum(input)), INT));
            }
            let (body, t) = self.callback(next)?;
            self.take(RParen)?;
            let step = match op {
                "map" => {
                    self.types.unify(t, INT)?;
                    Expr::Map(input, body)
                }
                "keep_if" | "filter" => {
                    self.types.unify(t, BOOL)?;
                    Expr::Filter(input, body)
                }
                _ => return None,
            };
            input = self.add(step);
        }
        None
    }

    fn callback(&mut self, next: u16) -> Option<Value> {
        if self.take(Bar).is_some() {
            let name = self.take(Ident)?;
            self.take(Bar)?;
            self.frame.element = Some(name);
            let body = self.expr(0, next);
            self.frame.element = None;
            return body;
        }
        let name = self.take(Ident)?;
        let (Arg::Callback(def), _) = self.lookup(name)? else {
            return None;
        };
        let (target, ty) = self.instance(def, &[Arg::Data(INT)])?;
        let value = self.add(Expr::Element);
        Some((self.add(Expr::Resolved(target, vec![value])), ty))
    }
}
