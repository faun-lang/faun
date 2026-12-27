use super::{Bin, Front, Value};
use crate::{
    Inst,
    check::{INT, NATURAL},
    facts::Op,
};
use faun_syntax::lex::Kind::{CallParen, Comma, Dot, Ident};

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn peano_tag(&mut self, tag: &str, next: u16) -> Option<Value> {
        let ty = self.frame.file.natural.as_ref()?;
        if tag == ty.zero {
            return Some((self.ssa.bind(Inst::Num(0)), NATURAL));
        }
        if tag == ty.succ {
            self.take(CallParen)?;
            let n = self.typed(NATURAL, next)?;
            self.end_args()?;
            let one = self.ssa.bind(Inst::Num(1));
            return Some((self.ssa.bind(Inst::Binary(Bin::Add, n, one)), NATURAL));
        }
        (tag == ty.name).then_some(())?;
        self.peano_call(None, next)
    }

    pub(super) fn peano_method(&mut self, v: Value, next: u16) -> Option<Value> {
        self.peano_call(Some(v.0), next)
    }

    fn peano_call(&mut self, receiver: Option<usize>, next: u16) -> Option<Value> {
        self.take(Dot)?;
        let op = self.frame.file.natural.as_ref()?.get(self.take(Ident)?)?;
        self.take(CallParen)?;
        if op == Op::FromNat && receiver.is_none() {
            let n = self.typed(INT, next)?;
            self.end_args()?;
            return Some((n, NATURAL));
        }
        let n = match receiver {
            Some(v) => v,
            None => {
                let v = self.typed(NATURAL, next)?;
                if op != Op::ToNat {
                    self.take(Comma)?;
                }
                v
            }
        };
        if op == Op::Times {
            return self.sequence_call((n, INT), Op::Times, next);
        }
        let value = if op == Op::ToNat {
            (n, INT)
        } else {
            let b = self.typed(NATURAL, next)?;
            (self.natural_arithmetic(op, n, b)?, NATURAL)
        };
        self.end_args()?;
        Some(value)
    }

    pub(super) fn peano_binary(&mut self, op: Bin, a: Value, b: Value) -> Option<Value> {
        self.types.unify(a.1, NATURAL)?;
        self.types.unify(b.1, NATURAL)?;
        let name = match op {
            Bin::Add => "add",
            Bin::Sub => "sub",
            Bin::Mul => "mul",
            _ => return None,
        };
        Some((
            self.natural_arithmetic(self.frame.file.natural.as_ref()?.get(name)?, a.0, b.0)?,
            NATURAL,
        ))
    }

    pub(super) fn natural_arithmetic(&mut self, op: Op, a: usize, b: usize) -> Option<usize> {
        let bin = match op {
            Op::Add => Bin::Add,
            Op::Sub => Bin::Sub,
            Op::Mul => Bin::Mul,
            _ => return None,
        };
        let mut v = self.ssa.bind(Inst::Binary(bin, a, b));
        if op == Op::Sub {
            let ok = self.ssa.bind(Inst::Binary(Bin::Uge, a, b));
            v = self
                .ssa
                .branch(ok, |s, yes| if yes { v } else { s.bind(Inst::Num(0)) });
        }
        Some(v)
    }
}
