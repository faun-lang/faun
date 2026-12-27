//! A List(Bool) holds one byte per element. An update takes ownership.
use super::{BOOL, Front, INT, Value};
use crate::check::{FLAGS, FOUND};
use crate::native::{COUNT, GET, SET};
use crate::standard::ty;
use crate::{Inst, facts::Op};
use faun_syntax::lex::Kind::{Bar, Comma, Dot, Ident, RParen};

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn flags_method(&mut self, mut list: usize, next: u16) -> Option<Value> {
        while self.kind() == Dot {
            let op = self.method(ty::LIST)?;
            let (inst, t) = match op {
                Op::Size => (Inst::Length(list), INT),
                Op::Get => (Inst::Call(GET, vec![list, self.typed(INT, next)?]), FOUND),
                Op::Set => {
                    let at = self.typed(INT, next)?;
                    self.take(Comma)?;
                    let value = self.typed(BOOL, next)?;
                    (Inst::Call(SET, vec![list, at, value]), FLAGS)
                }
                Op::Count => {
                    self.take(Bar)?;
                    let name = self.take(Ident)?;
                    self.take(Bar)?;
                    (self.take(Ident)? == name).then_some(())?;
                    (Inst::Call(COUNT, vec![list]), INT)
                }
                _ => return None,
            };
            if op != Op::Size {
                self.take(Comma);
            }
            self.take(RParen)?;
            list = self.ssa.bind(inst);
            if t != FLAGS {
                return Some((list, t));
            }
        }
        Some((list, FLAGS))
    }
}
