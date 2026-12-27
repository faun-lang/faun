//! A List(Bool) holds one byte per element. An update takes ownership.
use super::{BOOL, Front, INT, Value};
use crate::check::{FLAGS, FOUND};
use crate::native::{COUNT, GET, REPEAT, SET};
use crate::{End, Inst};
use faun_syntax::lex::Kind::{Bar, CallParen, Comma, Dot, Ident, RParen};

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn repeat_flags(&mut self, next: u16) -> Option<Value> {
        self.method(Ident, "repeat")?;
        let value = self.typed(BOOL, next)?;
        self.take(Comma)?;
        let n = self.typed(INT, next)?;
        self.end_args()?;
        Some((self.ssa.bind(Inst::Call(REPEAT, vec![value, n])), FLAGS))
    }

    pub(super) fn flags_method(&mut self, mut list: usize, next: u16) -> Option<Value> {
        while self.take(Dot).is_some() {
            let op = self.take(Ident)?;
            self.take(CallParen)?;
            let (inst, t) = match op {
                "size" => (Inst::Length(list), INT),
                "get" => (Inst::Call(GET, vec![list, self.typed(INT, next)?]), FOUND),
                "set" => {
                    let at = self.typed(INT, next)?;
                    self.take(Comma)?;
                    let value = self.typed(BOOL, next)?;
                    (Inst::Call(SET, vec![list, at, value]), FLAGS)
                }
                "count" => {
                    self.take(Bar)?;
                    let name = self.take(Ident)?;
                    self.take(Bar)?;
                    (self.take(Ident)? == name).then_some(())?;
                    (Inst::Call(COUNT, vec![list]), INT)
                }
                _ => return None,
            };
            if op != "size" {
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

    // An argument or local may be borrowed many times before a call
    // consumes it. Mutually exclusive branches can each consume it once.
    pub(super) fn check_flags(&mut self) -> Option<()> {
        let bit = |v: usize| if v < 128 { self.flags & (1 << v) } else { 0 };
        let mut live = vec![0; self.ssa.blocks.len()];
        for (i, block) in self.ssa.blocks.iter().enumerate().rev() {
            let mut needed = match block.end {
                End::Return(v) => bit(v),
                End::Branch(_, yes, no) => live[yes] | live[no],
                End::Jump(to, v) if live[to] & bit(v) == 0 => live[to] | bit(v),
                _ => return self.types.fail("shared list at branch join"),
            };
            let mut conflict = false;
            for (_, inst) in block.code.iter().rev() {
                let owns = matches!(inst, Inst::Call(id, _) if !matches!(*id, GET | COUNT));
                inst.inputs(|v| {
                    let use_bit = bit(v);
                    conflict |= owns && needed & use_bit != 0;
                    needed |= use_bit;
                });
            }
            if conflict {
                return self.types.fail("list used after ownership transfer");
            }
            live[i] = needed;
        }
        Some(())
    }
}
