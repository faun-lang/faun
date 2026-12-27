//! A List(Bool) holds one byte per element. An update takes ownership.
use super::{BOOL, Front, INT, Value};
use crate::check::{FLAGS, FOUND};
use crate::facts::Op;
use crate::native::host::{COUNT, GET, SET};
use crate::standard::ty;
use faun_syntax::lex::Kind::{Bar, Comma, Dot, Ident, RParen};

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn flags_method(&mut self, mut list: usize, next: u16) -> Option<Value> {
        while self.kind() == Dot {
            let op = self.method(ty::LIST)?;
            let (value, t) = match op {
                Op::Size => (self.ssa.length(list), INT),
                Op::Get => {
                    let at = self.typed(INT, next)?;
                    (self.ssa.call(GET, &[list, at]), FOUND)
                }
                Op::Set => {
                    let at = self.typed(INT, next)?;
                    self.take(Comma)?;
                    let value = self.typed(BOOL, next)?;
                    (self.ssa.call(SET, &[list, at, value]), FLAGS)
                }
                Op::Count => {
                    self.take(Bar)?;
                    let name = self.take(Ident)?;
                    self.take(Bar)?;
                    (self.take(Ident)? == name).then_some(())?;
                    (self.ssa.call(COUNT, &[list]), INT)
                }
                _ => return None,
            };
            if op != Op::Size {
                self.take(Comma);
            }
            self.take(RParen)?;
            list = value;
            if t != FLAGS {
                return Some((list, t));
            }
        }
        Some((list, FLAGS))
    }
}
