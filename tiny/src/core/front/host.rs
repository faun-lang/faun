//! Lower run! with an argument record and a final interpolated string.
//! Each interpolation writes its value without allocating a string.
use super::{Arg, Front, INT, Value};
use crate::Inst;
use crate::check::{FLAGS, U64};
use crate::native::{ARG_NAT, PRINT_INT, PRINT_NAT, PRINT_TEXT};
use faun_syntax::lex::Kind::{
    Bar, Dot, Eq, Ident, InterpolationEnd, InterpolationStart, LBrace, LParen, RBrace, RParen,
    StrEnd, StrStart, StrText, TypeIdent,
};

impl<const DIRECT: bool> Front<'_, '_, DIRECT> {
    pub(super) fn run_host(&mut self) -> Option<()> {
        self.take(Bar)?;
        self.take(LBrace)?;
        (self.take(Ident)? == "args").then_some(())?;
        self.take(RBrace)?;
        self.take(Bar)?;
        self.frame.host = None;
        let group = self.take(LParen).is_some();
        if group {
            self.bindings(128)?;
        }
        self.take(StrStart)?;
        while self.take(StrEnd).is_none() {
            if let Some(text) = self.take(StrText) {
                self.write(&faun_syntax::literal::decode_text(text).ok()?);
            } else {
                self.take(InterpolationStart)?;
                let (v, t) = self.expr(0, 128)?;
                let print = if self.types.root(t) == U64 {
                    PRINT_NAT
                } else {
                    self.types.unify(t, INT)?;
                    PRINT_INT
                };
                self.take(InterpolationEnd)?;
                self.ssa.bind(Inst::Call(print, vec![v]));
            }
        }
        if group {
            self.take(RParen)?;
        }
        self.write("\n");
        Some(())
    }

    fn write(&mut self, text: &str) {
        let words = text.as_bytes().chunks(8).map(|chunk| {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            i64::from_le_bytes(word)
        });
        let data = self.ssa.bind(Inst::Literal(words.collect()));
        let len = self.ssa.bind(Inst::Num(i64::try_from(text.len()).unwrap()));
        self.ssa.bind(Inst::Call(PRINT_TEXT, vec![data, len]));
    }

    pub(super) fn bindings(&mut self, next: u16) -> Option<()> {
        while self.kind() == Ident && self.frame.file.tokens[self.frame.at + 1].kind == Eq {
            let name = self.take(Ident)?;
            self.take(Eq)?;
            let (v, t) = self.expr(0, next)?;
            let ty = self.types.root(t);
            if ty != FLAGS {
                self.types.scalar(ty)?;
            }
            if Some(name) == self.frame.host || (self.frame.id == 0 && name == "args") {
                return self.types.fail("unsupported local binding");
            }
            self.locals.push((name, Arg::Data(ty), v));
        }
        Some(())
    }

    pub(super) fn arg_nat(&mut self, next: u16) -> Option<Value> {
        self.method(Ident, "get")?;
        let index = self.typed(INT, next)?;
        self.end_args()?;
        self.method(Ident, "try_map")?;
        (self.take(TypeIdent)? == "Nat").then_some(())?;
        self.take(Dot)?;
        (self.take(Ident)? == "from_utf8").then_some(())?;
        self.end_args()?;
        self.method(Ident, "ok_or")?;
        let default = self.typed(INT, next)?;
        self.end_args()?;
        Some((
            self.ssa.bind(Inst::Call(ARG_NAT, vec![index, default])),
            INT,
        ))
    }

    pub(super) fn typed(&mut self, ty: usize, next: u16) -> Option<usize> {
        let (v, t) = self.expr(0, next)?;
        self.types.unify(t, ty)?;
        Some(v)
    }
}
