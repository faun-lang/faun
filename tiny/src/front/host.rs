//! Lower run! with an argument record and a final interpolated string.
//! Each interpolation writes its value without allocating a string.
use super::{Arg, EXPR_DEPTH, Front, INT, NAT, Value};
use crate::check::{
    BOOL, BYTES, END_LIST, F64, FAILED, INTS, LONGS, STATUS, TEXT, TEXTS, Ty, U8, U16, U32, U64,
};
use crate::ssa::{Bin, Host, Inst, Val};
use crate::standard::{Op, ty};
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, Ident, InterpolationEnd, InterpolationStart, KwElse, KwIf, KwThen,
    LBrace, LParen, RBrace, RParen, StrEnd, StrStart, StrText, TypeIdent,
};

impl Front<'_, '_> {
    pub(super) fn run_host(&mut self, input: bool) -> Option<()> {
        self.expect([Bar, LBrace])?;
        let field = self.take(Ident)?;
        if input {
            (field == "stdin").then_some(())?;
            self.eat(Comma)?;
            self.eat(faun_syntax::lex::Kind::Star)?;
            let stream = self.stream();
            let mode = self.ssa.int(0);
            let bytes = self.ssa.host(Host::ReadAll, &[stream, mode], BYTES);
            self.locals.push((field, Arg::Data(BYTES), bytes));
        } else {
            (field == "args").then_some(())?;
        }
        self.expect([RBrace, Bar])?;
        self.frame.host = None;
        let group = self.eat(LParen).is_some();
        if group {
            self.bindings(EXPR_DEPTH)?;
        }
        self.print()?;
        if group {
            self.eat(RParen)?;
        }
        self.write("\n");
        Some(())
    }

    pub(super) fn each(&mut self, host: &str, v: Val, t: Ty) -> Option<()> {
        let t = self.types.root(t);
        matches!(t, INTS..=END_LIST | TEXTS).then_some(())?;
        self.expect_method(ty::LIST, Op::Each)?;
        let length = self.bound(v);
        let zero = self.ssa.int(0);
        // The only result of each iteration is the text already written.
        let mark = self.ssa.checkpoint();
        let (header, i) = self.ssa.loop_start(length, zero, []);
        let x = self.read((v, t), i)?;
        let base = self.locals.len();
        self.eat(Bar)?;
        self.pattern(x)?;
        self.eat(Bar)?;
        let group = self.eat(LParen).is_some();
        if group {
            self.bindings(EXPR_DEPTH)?;
        }
        (self.take(Ident)? == host).then_some(())?;
        let op = self.method(ty::HOST)?;
        self.print_call(op)?;
        if group {
            self.eat(RParen)?;
        }
        self.locals.truncate(base);
        self.end_args()?;
        self.ssa.host(Host::Restore, &[mark, zero, zero], U64);
        self.ssa.loop_end(header, i, []);
        Some(())
    }

    pub(super) fn print_call(&mut self, op: Op) -> Option<()> {
        match op {
            Op::Print => self.print()?,
            Op::Println => {
                self.print()?;
                self.write("\n");
            }
            Op::PrintLines => self.print_lines()?,
            _ => return None,
        }
        self.end_args()
    }

    fn print(&mut self) -> Option<()> {
        if self.eat(KwIf).is_none() {
            return self.print_value();
        }
        let test = self.typed(BOOL, EXPR_DEPTH)?;
        self.eat(KwThen)?;
        let yes = self.ssa.start();
        self.print_value()?;
        self.eat(KwElse)?;
        let no = self.ssa.start();
        self.print_value()?;
        self.ssa.join(test, (yes, []), (no, []), []);
        Some(())
    }

    // Whether the bracket here closes just before the call does.
    fn closes_argument(&self) -> bool {
        let mut depth = 0usize;
        let rest = &self.frame.tokens[self.frame.at..];
        let end = rest.iter().position(|t| {
            depth += usize::from(t.kind.is_opening());
            depth -= usize::from(t.kind.is_closing());
            depth == 0
        });
        end.is_some_and(|i| matches!(rest[i + 1].kind, RParen | Comma))
    }

    // Stream a literal list directly. A formatted float need not become a string.
    fn print_lines(&mut self) -> Option<()> {
        use faun_syntax::lex::Kind::{LBracket, RBracket};
        if self.kind() != LBracket || !self.closes_argument() {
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
        self.eat(LBracket)?;
        while self.kind() != RBracket {
            self.print_value()?;
            self.write("\n");
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.eat(RBracket)
    }

    fn print_value(&mut self) -> Option<()> {
        if self.kind() == StrStart {
            self.string(EXPR_DEPTH, true)?;
        } else {
            let v = self.typed(TEXT, EXPR_DEPTH)?;
            self.ssa.host(Host::WriteBytes, &[v], U64);
        }
        Some(())
    }

    // Print directly at the output boundary. Elsewhere a string is an immutable
    // list of UTF-8 bytes, so to_utf8 needs no conversion.
    pub(super) fn string(&mut self, next: u16, direct: bool) -> Option<Val> {
        self.eat(StrStart)?;
        let mut result = None;
        while self.eat(StrEnd).is_none() {
            let part = if let Some(text) = self.take(StrText) {
                let text = faun_syntax::literal::decode_text(text).ok()?;
                if direct {
                    self.write(&text);
                    continue;
                }
                self.ssa.literal(text.bytes().map(i64::from), TEXT)
            } else {
                let part = self.interpolated(next, direct)?;
                if direct {
                    continue;
                }
                part
            };
            result = Some(result.map_or(part, |v| self.ssa.host(Host::Concat, &[v, part], TEXT)));
        }
        Some(if direct {
            Val::NONE
        } else {
            result.unwrap_or_else(|| self.ssa.literal([], TEXT))
        })
    }

    /// Print the value between `${` and `}`, or return its text.
    fn interpolated(&mut self, next: u16, direct: bool) -> Option<Val> {
        self.eat(InterpolationStart)?;
        let (v, t) = self.expr(next)?;
        self.resolve_argument((v, t))?;
        let t = self.types.root(t);
        if t == F64 {
            let print = if direct {
                Host::PrintFixed
            } else {
                Host::FixedText
            };
            let text = self.fixed(v, print)?;
            self.eat(InterpolationEnd)?;
            return Some(text);
        }
        self.eat(InterpolationEnd)?;
        if t == BOOL {
            let text = self.flag_text(v);
            return self.interpolation(text, TEXT, direct);
        }
        self.interpolation(v, t, direct)
    }

    fn flag_text(&mut self, v: Val) -> Val {
        let [yes, no] = ["True", "False"].map(|s| self.ssa.literal(s.bytes().map(i64::from), TEXT));
        self.ssa.select(v, yes, no, TEXT)
    }

    fn interpolation(&mut self, v: Val, t: Ty, direct: bool) -> Option<Val> {
        let print = match t {
            TEXT => Host::WriteBytes,
            U64 | U32 | U16 | U8 => Host::PrintWord,
            INT => Host::PrintInt,
            _ => {
                self.types.unify(t, NAT)?;
                Host::PrintInt
            }
        };
        Some(if direct {
            self.ssa.host(print, &[v], U64)
        } else if t == TEXT {
            v
        } else {
            let signed = self
                .ssa
                .bind(Inst::Num(i64::from(print == Host::PrintInt)), BOOL);
            self.ssa.host(Host::NumberText, &[v, signed], TEXT)
        })
    }

    pub(super) fn text_method(&mut self, v: Val, next: u16) -> Option<Value> {
        let Some(op) = self.peek_method(ty::STR) else {
            self.eat(Dot)?;
            let entry = crate::standard::lookup(ty::STR, self.take(Ident)?)?;
            self.eat(CallParen)?;
            let def = self.library_def(entry)?;
            return self.call(def, Some((v, TEXT)), next);
        };
        self.frame.at += 2;
        self.eat(CallParen)?;
        let value = match op {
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
        self.expect([Dot, Ident])?;
        let op = self.method(ty::STDIN)?;
        if op == Op::MapLines {
            return self.map_lines(host, next);
        }
        let stream = self.stream();
        let (value, read) = match op {
            Op::ReadAll | Op::ReadText => {
                let (mode, t) = if op == Op::ReadText {
                    (2, TEXT)
                } else {
                    (1, BYTES)
                };
                let mode = self.ssa.int(mode);
                let all = self.ssa.host(Host::ReadAll, &[stream, mode], t);
                ((all, t), self.succeeds(all, true))
            }
            Op::ReadLines | Op::FoldLines => {
                let (state, line) = self.fold_lines(stream, op, next)?;
                let end = self.ssa.int(0);
                (state, self.ssa.binary(Bin::Eq, line, end, BOOL))
            }
            _ => return None,
        };
        self.end_args()?;
        let yes = self.ssa.start();
        let known = self.known.len();
        let value = self.boxed(value)?;
        let result = self.succeed(value, FAILED)?;
        self.known.truncate(known);
        let no = self.ssa.start();
        let missing = self.missing();
        self.join(read, (yes, result), (no, missing))
    }

    /// Read the next line, and whether there is none. A positive pointer is a
    /// line. Zero is the end of the input and -1 is an error.
    pub(super) fn next_line(&mut self, stream: Val) -> (Val, Val) {
        let line = self.ssa.host(Host::ReadLine, &[stream], TEXT);
        let zero = self.ssa.int(0);
        (line, self.ssa.binary(Bin::Le, line, zero, BOOL))
    }

    fn map_lines(&mut self, host: &str, next: u16) -> Option<Value> {
        (self.take(Ident)? == host).then_some(())?;
        self.eat(Dot)?;
        (self.take(Ident)? == "stdout").then_some(())?;
        self.eat(Comma)?;
        let zero = self.ssa.int(0);
        let one = self.ssa.int(1);
        let stream = self.stream();
        let mark = self.ssa.checkpoint();
        let (line, done) = self.next_line(stream);
        let (header, i) = self.ssa.loop_start(one, done, [(line, TEXT)]);
        let (out, ty) = self.apply(&[(i + 1, TEXT)], next)?;
        self.types.unify(ty, TEXT)?;
        self.end_args()?;
        self.ssa.host(Host::WriteBytes, &[out], U64);
        self.write("\n");
        self.ssa.host(Host::Restore, &[mark, zero, zero], U64);
        let (line, done) = self.next_line(stream);
        self.ssa.loop_jump(header, done, [line]);
        Some((self.ssa.binary(Bin::Eq, i + 1, zero, STATUS), STATUS))
    }

    /// Print a number with a fixed number of decimals, or return its text.
    pub(super) fn fixed(&mut self, v: Val, host: Host) -> Option<Val> {
        self.expect_method(ty::F64, Op::Fixed)?;
        let digits = self
            .take(faun_syntax::lex::Kind::Number)?
            .parse::<u8>()
            .ok()?;
        self.end_args()?;
        let places = self.ssa.int(i64::from(digits));
        let t = if host == Host::PrintFixed { U64 } else { TEXT };
        Some(self.ssa.host(host, &[v, places], t))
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
        let v = self.expr(next)?;
        let (v, t) = self.like(v, ty)?;
        let t = self.settle((v, t), ty)?;
        self.types.argument(t, ty)?;
        Some(v)
    }
}
