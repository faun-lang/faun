//! A List(Bool) holds one byte per element. An update takes ownership.
use super::{BOOL, Front, INT, Value};
use crate::check::{FLAGS, FOUND};
use crate::standard::ty;
use crate::{
    facts::Op,
    ssa::{Host, Inst, Val},
};
use faun_syntax::lex::Kind::{Bar, Comma, Dot, Ident, RParen};

impl Front<'_, '_> {
    pub(super) fn flags_method(&mut self, mut list: Val, next: u16) -> Option<Value> {
        while self.kind() == Dot {
            let op = self.method(ty::LIST)?;
            let (v, t) = match op {
                Op::Size => (self.ssa.bind(Inst::Length(list), INT), INT),
                Op::Get => {
                    let at = self.typed(INT, next)?;
                    (self.ssa.host(Host::Get, &[list, at], FOUND), FOUND)
                }
                Op::Set => {
                    let at = self.typed(INT, next)?;
                    self.take(Comma)?;
                    let value = self.typed(BOOL, next)?;
                    (self.ssa.host(Host::Set, &[list, at, value], FLAGS), FLAGS)
                }
                Op::Count => {
                    self.take(Bar)?;
                    let name = self.take(Ident)?;
                    self.take(Bar)?;
                    (self.take(Ident)? == name).then_some(())?;
                    (self.ssa.host(Host::Count, &[list], INT), INT)
                }
                _ => return None,
            };
            if op != Op::Size {
                self.take(Comma);
            }
            self.take(RParen)?;
            list = v;
            if t != FLAGS {
                return Some((list, t));
            }
        }
        Some((list, FLAGS))
    }
}
