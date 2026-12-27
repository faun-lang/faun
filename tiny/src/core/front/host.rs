//! Lower run! with an argument record and a final interpolated string.
//! Each interpolation writes its value without allocating a string.
use super::{Arg, EXPR_DEPTH, Front, INT, Value};
use crate::check::Ty;
use crate::check::{BOOL, F64, NAT, STATUS, TEXT, TEXTS, U64, WORDS};
use crate::facts::Op;
use crate::native::{
    ARG_NAT, CHECKPOINT, NUMBER_TEXT, PRINT_FIXED, PRINT_INT, PRINT_NAT, PRINT_TEXT, READ_ALL,
    READ_LINE, REPEAT_WORD, RESTORE, SPLIT_TEXT, WRITE_BYTES,
};
use crate::standard::ty;
use crate::{Bin, Inst};
use faun_syntax::lex::Kind::{
    Bar, Comma, Dot, Ident, InterpolationEnd, InterpolationStart, KwElse, KwIf, KwThen, LBrace,
    LParen, RBrace, RParen, StrEnd, StrStart, StrText, TypeIdent,
};

impl Front<'_, '_> {
    pub(super) fn run_host(&mut self, input: bool) -> Option<()> {
        self.take(Bar)?;
        self.take(LBrace)?;
        let field = self.take(Ident)?;
        if input {
            (field == "stdin").then_some(())?;
            self.take(Comma)?;
            self.take(faun_syntax::lex::Kind::Star)?;
            let stream = self.stream();
            let bytes = self.ssa.call(READ_ALL, &[stream], WORDS);
            self.locals.push((field, Arg::Data(WORDS), bytes));
        } else {
            (field == "args").then_some(())?;
        }
        self.take(RBrace)?;
        self.take(Bar)?;
        self.frame.host = None;
        let group = self.take(LParen).is_some();
        if group {
            self.bindings(EXPR_DEPTH)?;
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
        let test = self.typed(BOOL, EXPR_DEPTH)?;
        self.take(KwThen)?;
        let yes = self.ssa.start(None);
        self.print_value()?;
        self.take(KwElse)?;
        let no = self.ssa.start(None);
        self.print_value()?;
        self.ssa.join(test, yes, test, no, test, BOOL);
        Some(())
    }

    fn print_value(&mut self) -> Option<()> {
        if self.kind() == StrStart {
            self.string(EXPR_DEPTH, true)?;
        } else {
            let (v, t) = self.expr(EXPR_DEPTH)?;
            if self.types.root(t) == F64 {
                self.print_fixed(v)?;
            } else {
                self.types.unify(t, TEXT)?;
                self.ssa.call(WRITE_BYTES, &[v], U64);
            }
        }
        Some(())
    }

    // Print directly at the output boundary. Elsewhere a string is an immutable
    // list of UTF-8 bytes, so to_utf8 needs no conversion.
    pub(super) fn string(&mut self, next: u16, direct: bool) -> Option<usize> {
        self.take(StrStart)?;
        let mut result = None;
        while self.take(StrEnd).is_none() {
            let part = if let Some(text) = self.take(StrText) {
                let text = faun_syntax::literal::decode_text(text).ok()?;
                if direct {
                    self.write(&text);
                    continue;
                }
                self.ssa.literal(text.bytes().map(i64::from), TEXT)
            } else {
                self.take(InterpolationStart)?;
                let (v, t) = self.expr(next)?;
                let t = self.types.root(t);
                if direct && t == F64 {
                    self.print_fixed(v)?;
                    self.take(InterpolationEnd)?;
                    continue;
                }
                self.take(InterpolationEnd)?;
                let print = match t {
                    TEXT => WRITE_BYTES,
                    U64 => PRINT_NAT,
                    _ => {
                        self.types.unify(t, INT)?;
                        PRINT_INT
                    }
                };
                if direct {
                    self.ssa.call(print, &[v], U64);
                    continue;
                }
                if t == TEXT {
                    v
                } else {
                    let signed = self.ssa.bind(Inst::Num(i64::from(t != U64)), BOOL);
                    self.ssa.call(NUMBER_TEXT, &[v, signed], TEXT)
                }
            };
            result = Some(result.map_or(part, |v| self.concat(v, part, TEXT)));
        }
        Some(if direct {
            0
        } else {
            result.unwrap_or_else(|| self.ssa.literal([], TEXT))
        })
    }

    pub(super) fn text_method(&mut self, v: usize, next: u16) -> Option<Value> {
        let value = match self.method(ty::STR)? {
            Op::ToUtf8 => (v, WORDS),
            Op::Size => (self.bound(v), NAT),
            Op::Split => {
                let sep = self.typed(TEXT, next)?;
                (self.ssa.call(SPLIT_TEXT, &[v, sep], TEXTS), TEXTS)
            }
            _ => return None,
        };
        self.end_args()?;
        Some(value)
    }

    fn stream(&mut self) -> usize {
        let zero = self.ssa.int(0);
        let capacity = self.ssa.int(1026);
        self.ssa.call(REPEAT_WORD, &[zero, capacity], WORDS)
    }

    pub(super) fn stdin(&mut self, host: &str, next: u16) -> Option<Value> {
        self.take(Dot)?;
        self.take(Ident)?;
        self.expect_method(ty::STDIN, Op::MapLines)?;
        (self.take(Ident)? == host).then_some(())?;
        self.take(Dot)?;
        (self.take(Ident)? == "stdout").then_some(())?;
        self.take(Comma)?;
        let zero = self.ssa.int(0);
        let one = self.ssa.int(1);
        let stream = self.stream();
        let mark = self.ssa.call(CHECKPOINT, &[], U64);
        // A positive pointer is a line. Zero is EOF and -1 is an input error.
        let line = self.ssa.call(READ_LINE, &[stream], TEXT);
        let done = self.ssa.binary(Bin::Le, line, zero, BOOL);
        let (header, i) = self.ssa.loop_start(one, done, (line, TEXT), None);
        let (out, ty) = self.apply(&[(i + 1, TEXT)], next)?;
        self.types.unify(ty, TEXT)?;
        self.end_args()?;
        self.ssa.call(WRITE_BYTES, &[out], U64);
        self.write("\n");
        self.ssa.call(RESTORE, &[mark, zero, zero], U64);
        let line = self.ssa.call(READ_LINE, &[stream], TEXT);
        let done = self.ssa.binary(Bin::Le, line, zero, BOOL);
        self.ssa.loop_jump(header, done, line, None);
        Some((self.ssa.binary(Bin::Eq, i + 1, zero, STATUS), STATUS))
    }

    fn print_fixed(&mut self, v: usize) -> Option<()> {
        self.expect_method(ty::F64, Op::Fixed)?;
        let digits = self
            .take(faun_syntax::lex::Kind::Number)?
            .parse::<u8>()
            .ok()?;
        self.end_args()?;
        let places = self.ssa.int(i64::from(digits));
        self.ssa.call(PRINT_FIXED, &[v, places], U64);
        Some(())
    }

    fn write(&mut self, text: &str) {
        let words = text.as_bytes().chunks(8).map(|chunk| {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            i64::from_le_bytes(word)
        });
        let data = self.ssa.literal(words, WORDS);
        let len = self.ssa.int(i64::try_from(text.len()).unwrap());
        self.ssa.call(PRINT_TEXT, &[data, len], U64);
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
        Some((self.ssa.call(ARG_NAT, &[index, default], NAT), NAT))
    }

    pub(super) fn typed(&mut self, ty: Ty, next: u16) -> Option<usize> {
        let (v, t) = self.expr(next)?;
        self.types.unify(t, ty)?;
        Some(v)
    }
}
