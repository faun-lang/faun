//! Lower run! with an argument record and a final interpolated string.
//! Each interpolation writes its value without allocating a string.
use super::{Front, INT, Value};
use crate::Inst;
use crate::check::Ty;
use crate::check::{BOOL, F64, U64};
use crate::facts::Op;
use crate::native::{ARG_NAT, PRINT_FIXED, PRINT_INT, PRINT_NAT, PRINT_TEXT};
use crate::standard::ty;
use faun_syntax::lex::Kind::{
    Bar, Ident, InterpolationEnd, InterpolationStart, KwElse, KwIf, KwThen, LBrace, LParen, RBrace,
    RParen, StrEnd, StrStart, StrText, TypeIdent,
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
        self.print()?;
        if group {
            self.take(RParen)?;
        }
        self.write("\n");
        Some(())
    }

    pub(super) fn print(&mut self) -> Option<()> {
        if self.take(KwIf).is_none() {
            return self.print_value();
        }
        let test = self.typed(BOOL, 128)?;
        self.take(KwThen)?;
        let yes = self.ssa.start(None);
        self.print_value()?;
        self.take(KwElse)?;
        let no = self.ssa.start(None);
        self.print_value()?;
        self.ssa.join(test, yes, test, no, test);
        Some(())
    }

    fn print_value(&mut self) -> Option<()> {
        if self.kind() != StrStart {
            let v = self.typed(F64, 128)?;
            self.print_fixed(v)?;
        } else {
            self.take(StrStart)?;
            while self.take(StrEnd).is_none() {
                if let Some(text) = self.take(StrText) {
                    self.write(&faun_syntax::literal::decode_text(text).ok()?);
                } else {
                    self.take(InterpolationStart)?;
                    let (v, t) = self.expr(0, 128)?;
                    if self.types.root(t) == F64 {
                        self.print_fixed(v)?;
                        self.take(InterpolationEnd)?;
                        continue;
                    }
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
        }
        Some(())
    }

    fn print_fixed(&mut self, v: usize) -> Option<()> {
        self.expect_method(ty::F64, Op::Fixed)?;
        let digits = self
            .take(faun_syntax::lex::Kind::Number)?
            .parse::<u8>()
            .ok()?;
        self.end_args()?;
        let places = self.ssa.bind(Inst::Num(i64::from(digits)));
        self.ssa.bind(Inst::Call(PRINT_FIXED, vec![v, places]));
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

    pub(super) fn arg_nat(&mut self, next: u16) -> Option<Value> {
        let index = self.typed(INT, next)?;
        self.end_args()?;
        self.expect_method(ty::RESULT, Op::TryMap)?;
        (self.take(TypeIdent)? == ty::NAT).then_some(())?;
        (self.reference(ty::NAT)? == Op::FromUtf8).then_some(())?;
        self.end_args()?;
        self.expect_method(ty::RESULT, Op::OkOr)?;
        let default = self.typed(INT, next)?;
        self.end_args()?;
        Some((
            self.ssa.bind(Inst::Call(ARG_NAT, vec![index, default])),
            INT,
        ))
    }

    pub(super) fn typed(&mut self, ty: Ty, next: u16) -> Option<usize> {
        let (v, t) = self.expr(0, next)?;
        self.types.unify(t, ty)?;
        Some(v)
    }
}
