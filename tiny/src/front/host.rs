//! Lower run! with an argument record and a final interpolated string.
//! Each interpolation writes its value without allocating a string.
use super::{Arg, EXPR_DEPTH, Front, INT, NAT, NUM, Value};
use crate::check::{
    BOOL, BYTES, F64, FAILED, HOST, LONGS, RECORD, STATUS, STRIDE, TEXT, TEXTS, TRY, Ty, U8, U16,
    U32, U64, integer, variable,
};
use crate::index::Trace;
use crate::ssa::{Bin, Host, Inst, Val, wide};
use crate::standard::{Op, ty};
use faun_syntax::lex::Kind::{
    Bar, CallParen, Comma, Dot, EffectIdent, Ident, InterpolationEnd, InterpolationStart, KwElse,
    KwIf, KwThen, LBrace, LParen, Number, RBrace, RParen, Star, StrEnd, StrStart, StrText,
    TypeIdent,
};

impl Front<'_, '_> {
    #[cold]
    pub(super) fn debug_call(&mut self, next: u16) -> Option<Value> {
        self.eat(CallParen)?;
        let file = self.frame.file;
        if file.trace == Trace::Parts && self.kind() == Number {
            return self.traced(next);
        }
        let start = self.frame.at;
        let locals = self.locals.len();
        let value = self.expr(next)?;
        self.locals.truncate(locals);
        let tokens = &self.frame.tokens[start..self.frame.at];
        self.end_args()?;
        if file.trace == Trace::Values {
            let text = file.source;
            let offset = wide(self.frame.tokens[start - 2].start);
            let line = text[..offset].bytes().filter(|&b| b == b'\n').count() + 1;
            let path = file.path?.file_name()?.to_string_lossy();
            let expr = &text[wide(tokens.first()?.start)..wide(tokens.last()?.end)];
            let header = format!("[{path}:{line}] {expr} = ");
            let header = self.ssa.literal(header.bytes().map(i64::from), TEXT);
            let shown = self.value_text(value)?;
            let mut line = self.ssa.host(Host::Concat, &[header, shown], TEXT);
            if tokens.len() > 1 {
                line = self.debug_locals(line, tokens)?;
            }
            let line = self.add_text(line, "\n");
            self.ssa.host(Host::ReportError, &[line], U64);
        }
        Some(value)
    }

    /// The text of a value, where nothing has to decide its type yet.
    pub(super) fn value_text(&mut self, value: Value) -> Option<Val> {
        self.resolve_argument(value)?;
        if self.types.root(value.1) == TEXT {
            return self.inspect(value);
        }
        self.shown(value, false)
    }

    fn debug_locals(&mut self, mut line: Val, tokens: &[faun_syntax::lex::Token]) -> Option<Val> {
        let mut names = Vec::new();
        let mut any = self.ssa.bind(Inst::Num(0), BOOL);
        for name in self.frame.file.reads(tokens) {
            let Some((Arg::Data(ty), v)) = self.binding(name) else {
                continue;
            };
            let ty = self.types.root(ty);
            if names.contains(&name) || !self.small_local(name, ty) {
                continue;
            }
            names.push(name);
            let text = self.inspect((v, ty))?;
            let n = self.bound(text);
            let limit = self.ssa.int(40);
            let short = self.ssa.binary(Bin::Le, n, limit, BOOL);
            let first = self.add_text(line, "  (");
            let more = self.add_text(line, ", ");
            let prefix = self.ssa.select(any, more, first, TEXT);
            let added = self.add_text(prefix, &format!("{name} = "));
            let added = self.ssa.host(Host::Concat, &[added, text], TEXT);
            line = self.ssa.select(short, added, line, TEXT);
            any = self.ssa.select(short, short, any, BOOL);
        }
        let end = self.add_text(line, ")");
        Some(self.ssa.select(any, end, line, TEXT))
    }

    /// Omit a parameter that has a different type for each caller.
    fn small_local(&self, name: &str, ty: Ty) -> bool {
        let (file, d) = self.definition(self.instances[self.frame.id].def);
        let locals = &self.locals[self.frame.base..];
        let start = locals.partition_point(|p| matches!(p.1, Arg::Type(_)));
        if let Some(sig) = file.signature(d)
            && let Some(i) = locals[start..].iter().rposition(|p| p.0 == name)
            && matches!(sig.args.get(i), Some(crate::index::Type::Variable(..)))
        {
            return false;
        }
        integer(ty)
            || matches!(ty, F64 | BOOL | TEXT)
            || self.declared_type(ty).is_some_and(|m| m.printable)
                && self
                    .constructors(ty)
                    .all(|c| c.variants > 0 && c.fields.is_empty())
    }

    /// The status after running the program's function and printing its result.
    pub(super) fn run_host(&mut self, op: Op) -> Option<Value> {
        let rest = self.frame.tokens[self.frame.at..].iter().map(|t| t.kind);
        let input = op == Op::RunStdin;
        let written = if input {
            rest.take(6).eq([Bar, LBrace, Ident, Comma, Star, RBrace])
        } else {
            rest.take(5).eq([Bar, LBrace, Ident, RBrace, Bar])
        };
        if !written || matches!(op, Op::TryRun | Op::TryRunStdin) {
            return self.run_function(op);
        }
        self.expect([Bar, LBrace])?;
        let field = self.take(Ident)?;
        if input {
            (field == "stdin").then_some(())?;
            self.eat(Comma)?;
            self.eat(Star)?;
            let bytes = self.whole_input();
            self.locals.push((field, Arg::Data(BYTES), bytes));
        } else {
            (field == "args").then_some(())?;
        }
        self.expect([RBrace, Bar])?;
        self.frame.running = true;
        let group = self.eat(LParen).is_some();
        if group {
            self.bindings(EXPR_DEPTH)?;
        }
        self.output(Op::Println)?;
        if group {
            self.eat(RParen)?;
        }
        Some((self.ssa.int(0), NUM))
    }

    fn whole_input(&mut self) -> Val {
        let stream = self.stream();
        let mode = self.ssa.int(0);
        self.ssa.host(Host::ReadAll, &[stream, mode], BYTES)
    }

    /// The arguments of the program, with its name first.
    pub(super) fn all_arguments(&mut self) -> Value {
        let t = BYTES + STRIDE;
        (self.ssa.host(Host::Arguments, &[], t), t)
    }

    /// Pass the arguments, and the input too if the program asks for it, to a function.
    fn run_function(&mut self, op: Op) -> Option<Value> {
        let fails = matches!(op, Op::TryRun | Op::TryRunStdin);
        let mut fields = vec![("args", self.all_arguments())];
        if !matches!(op, Op::Run | Op::TryRun) {
            fields.push(("stdin", (self.whole_input(), BYTES)));
        }
        self.frame.running = true;
        let input = self.whole_record(&mut fields, None, None)?;
        let value = self.apply(&[input], EXPR_DEPTH)?;
        let zero = self.ssa.int(0);
        if !fails {
            self.shown(value, true)?;
            self.end_line();
            return Some((zero, NUM));
        }
        let (value, error) = self.halves(value)?;
        let value = self.boxed(value)?;
        let test = self.succeeds(value.0, true);
        let yes = self.ssa.start();
        let known = self.known.len();
        let value = self.success(value)?;
        self.shown(value, true)?;
        self.end_line();
        self.known.truncate(known);
        let no = self.ssa.start();
        let error = match error {
            Some(error) => {
                let error = self.held(error)?;
                self.shown(error, false)?
            }
            None => self.error_text(value.0, None)?,
        };
        let mut line = self.ssa.literal("error: ".bytes().map(i64::from), TEXT);
        let end = self.ssa.literal([i64::from(b'\n')], TEXT);
        for part in [error, end] {
            line = self.ssa.host(Host::Concat, &[line, part], TEXT);
        }
        let status = self.ssa.host(Host::ReportError, &[line], U64);
        let status = self.ssa.join(test, (yes, [zero]), (no, [status]), [U64]);
        self.wrap((status, NUM), U8)
    }

    pub(super) fn each(&mut self, v: Value, next: u16) -> Option<Value> {
        let (v, t) = self.materialize(v);
        let length = self.bound(v);
        let zero = self.ssa.int(0);
        let (header, i) = self.ssa.loop_start(length, zero, []);
        let x = self.read((v, t), i)?;
        self.apply_as(&[x], next, faun_syntax::ast::Arrow::Effect)?;
        self.end_args()?;
        self.ssa.loop_end(header, i, []);
        self.tuple(&[])
    }

    pub(super) fn print_call(&mut self, op: Op) -> Option<()> {
        self.output(op)?;
        self.end_args()
    }

    fn output(&mut self, op: Op) -> Option<()> {
        // Only a complete text can bypass the buffer. An enclosing print
        // might already have written part of a line.
        let whole = self.performs();
        let parts = match self.kind() {
            _ if whole => false,
            KwIf => true,
            StrStart => {
                self.frame.tokens[self.frame.at + 1..]
                    .iter()
                    .find(|t| t.kind != StrText)?
                    .kind
                    != StrEnd
            }
            _ => false,
        };
        if self.frame.id == 0
            && !self.ssa.printing
            && !parts
            && matches!(op, Op::Print | Op::Println)
        {
            let text = self.typed(TEXT, EXPR_DEPTH)?;
            let newline = self.ssa.int(i64::from(op == Op::Println));
            self.ssa.host(Host::Output, &[text, newline], U64);
            return Some(());
        }
        let nested = std::mem::replace(&mut self.ssa.printing, true);
        match op {
            Op::Print | Op::Println => {
                self.print(whole)?;
                if op == Op::Println {
                    self.write("\n");
                }
            }
            Op::PrintLines => self.print_lines(whole)?,
            _ => return None,
        }
        self.ssa.printing = nested;
        self.flush();
        Some(())
    }

    /// Write what the program has printed. The host doesn't keep output after
    /// a call returns, but the parts of one call go together.
    pub(super) fn flush(&mut self) -> Val {
        self.ssa.host(Host::Flush, &[], U64)
    }

    fn end_line(&mut self) {
        self.write("\n");
        self.flush();
    }

    fn print(&mut self, whole: bool) -> Option<()> {
        if whole {
            return self.print_text();
        }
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

    // Whether what the call prints can print something else first.
    fn performs(&self) -> bool {
        let tokens = &self.frame.tokens[self.frame.at - 1..];
        let end = super::pairs::closing(tokens).unwrap_or(0);
        tokens[..end].iter().any(|t| t.kind == EffectIdent)
    }

    // Stream a literal list directly. A formatted float need not become a string.
    fn print_lines(&mut self, whole: bool) -> Option<()> {
        use faun_syntax::lex::Kind::{LBracket, RBracket};
        if whole || self.kind() != LBracket || !self.closes_argument() {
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
            return Some(());
        }
        self.print_text()
    }

    fn print_text(&mut self) -> Option<()> {
        let v = self.typed(TEXT, EXPR_DEPTH)?;
        self.ssa.host(Host::WriteBytes, &[v], U64);
        Some(())
    }

    // Print directly at the output boundary. Elsewhere a string is an immutable
    // list of UTF-8 bytes, so to_utf8 needs no conversion.
    pub(super) fn string(&mut self, next: u16, direct: bool) -> Option<Val> {
        self.eat(StrStart)?;
        let mut result = None;
        while self.eat(StrEnd).is_none() {
            let start = self.ssa.ssa().code.len();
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
            result = Some(result.map_or(part, |v| self.ssa.join_text(v, part, start)));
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
        if self.types.root(t) == F64 && self.kind() != InterpolationEnd {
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
        self.shown((v, t), direct)
    }

    /// Print a value, or return its text.
    fn shown(&mut self, (v, t): Value, direct: bool) -> Option<Val> {
        self.resolve_argument((v, t))?;
        let t = self.types.root(t);
        if t == TEXT || integer(t) || variable(t) {
            return self.interpolation(v, t, direct);
        }
        let text = self.inspect((v, t))?;
        self.interpolation(text, TEXT, direct)
    }

    pub(super) fn flag_text(&mut self, v: Val) -> Val {
        let [yes, no] = ["True", "False"].map(|s| self.ssa.literal(s.bytes().map(i64::from), TEXT));
        self.ssa.select(v, yes, no, TEXT)
    }

    pub(super) fn interpolation(&mut self, v: Val, t: Ty, direct: bool) -> Option<Val> {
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
        // Only the two places in the buffer need a value. The system adds the pages
        // of the buffer as input fills them.
        let words = self.ssa.int(2 + (1 << 16) / 8);
        let stream = self.ssa.host(Host::Array, &[words], LONGS);
        for i in 0..2 {
            let at = self.ssa.int(i);
            let zero = self.ssa.int(0);
            self.ssa.store(stream, at, zero);
        }
        stream
    }

    pub(super) fn stdin(&mut self, next: u16) -> Option<Value> {
        self.expect([Dot, Ident])?;
        let op = self.method(ty::STDIN)?;
        if op == Op::MapLines {
            return self.map_lines(next);
        }
        let stream = self.stream();
        self.read_input(stream, op, next)
    }

    fn read_input(&mut self, stream: Val, op: Op, next: u16) -> Option<Value> {
        let (value, read) = match op {
            Op::ReadAll | Op::ReadText => {
                let (mode, t) = if op == Op::ReadText {
                    (2, TEXT)
                } else {
                    (1, BYTES)
                };
                let mode = self.ssa.int(mode);
                let all = self.ssa.host(Host::ReadAll, &[stream, mode], TRY + t);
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
        self.unnamed((false, true))?;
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
        let line = self.ssa.host(Host::ReadLine, &[stream], TRY + TEXT);
        let zero = self.ssa.int(0);
        (line, self.ssa.binary(Bin::Le, line, zero, BOOL))
    }

    fn map_lines(&mut self, next: u16) -> Option<Value> {
        let host = self.take(Ident)?;
        matches!(self.binding(host)?.0, Arg::Data(HOST)).then_some(())?;
        self.eat(Dot)?;
        (self.take(Ident)? == "stdout").then_some(())?;
        self.eat(Comma)?;
        let zero = self.ssa.int(0);
        let one = self.ssa.int(1);
        let stream = self.stream();
        let (line, done) = self.next_line(stream);
        let (header, i) = self.ssa.loop_start(one, done, [(line, TRY + TEXT)]);
        let (out, ty) = self.apply(&[(i + 1, TEXT)], next)?;
        self.types.unify(ty, TEXT)?;
        self.end_args()?;
        self.ssa.host(Host::WriteBytes, &[out], U64);
        self.write("\n");
        let (line, done) = self.next_line(stream);
        self.ssa.loop_jump(header, done, [line]);
        self.flush();
        Some((self.ssa.binary(Bin::Eq, i + 1, zero, STATUS), STATUS))
    }

    /// Print a number with a fixed number of decimals, or return its text.
    pub(super) fn fixed(&mut self, v: Val, host: Host) -> Option<Val> {
        self.expect_method(ty::F64, Op::Fixed)?;
        let digits = self.take(Number)?.parse::<u8>().ok()?;
        self.end_args()?;
        let places = self.ssa.int(i64::from(digits));
        let t = if host == Host::PrintFixed { U64 } else { TEXT };
        Some(self.ssa.host(host, &[v, places], t))
    }

    fn write(&mut self, text: &str) {
        let text = self.ssa.literal(text.bytes().map(i64::from), TEXT);
        self.ssa.host(Host::WriteBytes, &[text], U64);
    }

    pub(super) fn argument_at(&mut self, next: u16) -> Option<Value> {
        let index = self.typed(NAT, next)?;
        self.end_args()?;
        self.expect_method(ty::RESULT, Op::TryMap)?;
        let tag = self.take(TypeIdent)?;
        self.eat(Dot)?;
        (self.take(Ident)? == "from_utf8").then_some(())?;
        if matches!(self.frame.file.scalar(tag)?, U8 | U16 | U32 | U64) {
            // An argument that isn't a number is too large for a word.
            let large = self.ssa.numeral([0, 1], NAT);
            let v = self.ssa.host(Host::ArgNat, &[index, large], NAT);
            let def = self.library_def(crate::standard::lookup(tag, "from_nat")?)?;
            return self.call(def, Some((v, NAT)), next);
        }
        (tag == ty::NAT).then_some(())?;
        self.end_args()?;
        self.expect_method(ty::RESULT, Op::OkOr)?;
        let default = self.typed(NAT, next)?;
        self.end_args()?;
        Some((self.ssa.host(Host::ArgNat, &[index, default], NAT), NAT))
    }

    pub(super) fn typed(&mut self, ty: Ty, next: u16) -> Option<Val> {
        self.expect_value(ty, next)
    }

    pub(super) fn expect_value(&mut self, ty: Ty, next: u16) -> Option<Val> {
        let v = self.expr(next)?;
        self.expected(v, ty)
    }

    /// The field of a constructor.
    pub(super) fn part_of(&mut self, ty: Ty, next: u16) -> Option<Val> {
        if ty < RECORD {
            return self.typed(ty, next);
        }
        let v = self.part(Some(ty), next)?;
        let v = self.kept_as(v, ty)?;
        self.expected(v, ty)
    }

    fn expected(&mut self, v: Value, ty: Ty) -> Option<Val> {
        let v = self.materialize(v);
        let (v, t) = self.like(v, ty)?;
        let t = self.settle(t, ty)?;
        self.types.unify(t, ty)?;
        Some(v)
    }
}
