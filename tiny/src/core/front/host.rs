//! Lower run! with an argument record and a final interpolated string.
//! Each interpolation writes its value without allocating a string.
use super::{Arg, EXPR_DEPTH, Front, INT, NAT, Value};
use crate::check::{
    BOOL, BYTES, END_LIST, F64, INTS, LONGS, STATUS, TEXT, TEXTS, Ty, U8, U16, U32, U64,
};
use crate::facts::Op;
use crate::ssa::{Bin, Host, Inst, Val};
use crate::standard::ty;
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
            let bytes = self.ssa.host(Host::ReadAll, &[stream], BYTES);
            self.locals.push((field, Arg::Data(BYTES), bytes));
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

    pub(super) fn each(&mut self, host: &str, v: Val, t: Ty) -> Option<()> {
        let t = self.types.root(t);
        matches!(t, INTS..=END_LIST | TEXTS).then_some(())?;
        self.expect_method(ty::LIST, Op::Each)?;
        let n = self.bound(v);
        let zero = self.ssa.int(0);
        // The only result of each iteration is the text already written.
        let mark = self.ssa.host(Host::Checkpoint, &[], U64);
        let (header, i) = self.ssa.loop_start(n, zero, []);
        let x = self.read((v, t), i)?;
        let base = self.locals.len();
        self.take(Bar)?;
        self.pattern(x)?;
        self.take(Bar)?;
        let group = self.take(LParen).is_some();
        if group {
            self.bindings(EXPR_DEPTH)?;
        }
        (self.take(Ident)? == host).then_some(())?;
        let op = self.method(ty::HOST)?;
        self.print_call(op)?;
        if group {
            self.take(RParen)?;
        }
        self.locals.truncate(base);
        self.end_args()?;
        self.ssa.host(Host::Restore, &[mark, zero, zero], U64);
        self.ssa.loop_end(header, i, []);
        Some(())
    }

    pub(super) fn print_call(&mut self, op: Op) -> Option<()> {
        matches!(op, Op::Print | Op::Println).then_some(())?;
        self.print()?;
        if op == Op::Println {
            self.write("\n");
        }
        self.end_args()
    }

    pub(super) fn print(&mut self) -> Option<()> {
        if self.take(KwIf).is_none() {
            return self.print_value();
        }
        let test = self.typed(BOOL, EXPR_DEPTH)?;
        self.take(KwThen)?;
        let yes = self.ssa.start();
        self.print_value()?;
        self.take(KwElse)?;
        let no = self.ssa.start();
        self.print_value()?;
        self.ssa.join(test, (yes, []), (no, []), []);
        Some(())
    }

    // Stream a literal list directly. A formatted float need not become a string.
    pub(super) fn print_lines(&mut self) -> Option<()> {
        use faun_syntax::lex::Kind::{LBracket, RBracket};
        if self.kind() != LBracket {
            let list = self.typed(TEXTS, EXPR_DEPTH)?;
            let n = self.bound(list);
            let zero = self.ssa.int(0);
            let (header, i) = self.ssa.loop_start(n, zero, []);
            let line = self.ssa.read(list, i, TEXT);
            self.ssa.host(Host::WriteBytes, &[line], U64);
            self.write("\n");
            self.ssa.loop_end(header, i, []);
            return Some(());
        }
        self.take(LBracket)?;
        while self.kind() != RBracket {
            self.print_value()?;
            self.write("\n");
            if self.take(Comma).is_none() {
                break;
            }
        }
        self.take(RBracket)?;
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
                self.ssa.host(Host::WriteBytes, &[v], U64);
            }
        }
        Some(())
    }

    // Print directly at the output boundary. Elsewhere a string is an immutable
    // list of UTF-8 bytes, so to_utf8 needs no conversion.
    pub(super) fn string(&mut self, next: u16, direct: bool) -> Option<Val> {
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
                    TEXT => Host::WriteBytes,
                    U64 | U32 | U16 | U8 => Host::PrintWord,
                    INT => Host::PrintInt,
                    _ => {
                        self.types.unify(t, NAT)?;
                        Host::PrintInt
                    }
                };
                if direct {
                    self.ssa.host(print, &[v], U64);
                    continue;
                }
                if t == TEXT {
                    v
                } else {
                    let signed = self
                        .ssa
                        .bind(Inst::Num(i64::from(print == Host::PrintInt)), BOOL);
                    self.ssa.host(Host::NumberText, &[v, signed], TEXT)
                }
            };
            result = Some(result.map_or(part, |v| self.ssa.host(Host::Concat, &[v, part], TEXT)));
        }
        Some(if direct {
            Val::NONE
        } else {
            result.unwrap_or_else(|| self.ssa.literal([], TEXT))
        })
    }

    pub(super) fn text_method(&mut self, v: Val, next: u16) -> Option<Value> {
        let value = match self.method(ty::STR)? {
            Op::ToUtf8 => (v, BYTES),
            Op::Size => (self.bound(v), NAT),
            Op::Split => {
                let sep = self.typed(TEXT, next)?;
                (self.ssa.host(Host::SplitText, &[v, sep], TEXTS), TEXTS)
            }
            _ => return None,
        };
        self.end_args()?;
        Some(value)
    }

    fn stream(&mut self) -> Val {
        let zero = self.ssa.int(0);
        let capacity = self.ssa.int(1026);
        self.ssa.host(Host::RepeatWord, &[zero, capacity], LONGS)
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
        let mark = self.ssa.host(Host::Checkpoint, &[], U64);
        // A positive pointer is a line. Zero is EOF and -1 is an input error.
        let line = self.ssa.host(Host::ReadLine, &[stream], TEXT);
        let done = self.ssa.binary(Bin::Le, line, zero, BOOL);
        let (header, i) = self.ssa.loop_start(one, done, [(line, TEXT)]);
        let (out, ty) = self.apply(&[(i + 1, TEXT)], next)?;
        self.types.unify(ty, TEXT)?;
        self.end_args()?;
        self.ssa.host(Host::WriteBytes, &[out], U64);
        self.write("\n");
        self.ssa.host(Host::Restore, &[mark, zero, zero], U64);
        let line = self.ssa.host(Host::ReadLine, &[stream], TEXT);
        let done = self.ssa.binary(Bin::Le, line, zero, BOOL);
        self.ssa.loop_jump(header, done, [line]);
        Some((self.ssa.binary(Bin::Eq, i + 1, zero, STATUS), STATUS))
    }

    fn print_fixed(&mut self, v: Val) -> Option<()> {
        self.expect_method(ty::F64, Op::Fixed)?;
        let digits = self
            .take(faun_syntax::lex::Kind::Number)?
            .parse::<u8>()
            .ok()?;
        self.end_args()?;
        let places = self.ssa.int(i64::from(digits));
        self.ssa.host(Host::PrintFixed, &[v, places], U64);
        Some(())
    }

    fn write(&mut self, text: &str) {
        let words = text.as_bytes().chunks(8).map(|chunk| {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            i64::from_le_bytes(word)
        });
        let data = self.ssa.literal(words, LONGS);
        let len = self.ssa.int(i64::try_from(text.len()).unwrap());
        self.ssa.host(Host::PrintText, &[data, len], U64);
    }

    pub(super) fn arg_nat(&mut self, next: u16) -> Option<Value> {
        let index = self.typed(NAT, next)?;
        self.end_args()?;
        self.expect_method(ty::RESULT, Op::TryMap)?;
        (self.take(TypeIdent)? == ty::NAT).then_some(())?;
        (self.reference(ty::NAT)? == Op::FromUtf8).then_some(())?;
        self.end_args()?;
        self.expect_method(ty::RESULT, Op::OkOr)?;
        let default = self.typed(NAT, next)?;
        self.end_args()?;
        Some((self.ssa.host(Host::ArgNat, &[index, default], NAT), NAT))
    }

    pub(super) fn typed(&mut self, ty: Ty, next: u16) -> Option<Val> {
        let (v, t) = self.expr(next)?;
        let t = self.settle((v, t), ty)?;
        self.types.unify(t, ty)?;
        Some(v)
    }
}
