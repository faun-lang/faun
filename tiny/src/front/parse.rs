use super::{
    Arg, BOOL, Def, DefId, EXPR_DEPTH, Errors, FORWARD, Front, INT, NUM, Output, READY, Resolution,
    STARTED, Value,
    cases::{Checks, Failed},
};
use crate::standard::{Op, ty};
use crate::{
    check::{
        BYTES, EMPTY, END_LIST, END_RECORD, F64, FAILED, INTS, LAST, NAT, NUMS, PAIR, RANGE,
        RECORD, ROWS, SMALL, STATUS, TEXT, TEXTS, TRY_PAIR, TUPLE, Ty, Types, U8, U16, U32, U64,
        integer,
    },
    ssa::{Bin, BlockId, Host, Inst, Val, wide},
};
use faun_syntax::lex::Kind::{
    self, Arrow, Bar, CallParen, Comma, Dot, EffectIdent, Ident, KwElse, KwIf, KwThen, LBracket,
    LParen, Minus, Number, Question, RParen, TypeIdent, Wild,
};
use faun_syntax::{
    ExpressionParser, Infix,
    ast::{BinaryOp, Numeral, NumeralKind},
    lex::Token,
};

impl<'a> Front<'a, '_> {
    pub(super) const fn kind(&self) -> Kind {
        self.frame.tokens[self.frame.at].kind
    }

    #[inline]
    pub(super) fn eat(&mut self, k: Kind) -> Option<()> {
        (self.kind() == k).then_some(())?;
        self.frame.at += 1;
        Some(())
    }

    #[inline]
    pub(super) fn take(&mut self, k: Kind) -> Option<&'a str> {
        self.eat(k)?;
        let f = &self.frame;
        Some(f.tokens[f.at - 1].text(f.file.source))
    }

    pub(super) fn expect<const N: usize>(&mut self, kinds: [Kind; N]) -> Option<()> {
        for kind in kinds {
            self.eat(kind)?;
        }
        Some(())
    }

    pub(super) fn separator(&mut self, position: usize) -> Option<()> {
        if position != 0 {
            self.eat(Comma)?;
        }
        Some(())
    }

    pub(super) fn clauses(&mut self, d: Def) -> Option<Value> {
        if self.frame.tokens[d.start()].kind == EffectIdent {
            let v = self.entry()?;
            return (self.frame.at == d.end()).then_some(v);
        }
        if self.frame.tokens[d.start()].kind == Bar {
            self.frame.at -= 1;
            self.params()?;
            self.eat(Bar)?;
            let body = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(body);
        }
        if self.frame.tokens[d.start()].kind == Dot {
            // A section such as `.append(x)` starts with its parameter.
            self.frame.at = d.start();
            let Arg::Data(t) = self.args[self.instances[self.frame.id].args().start] else {
                return None;
            };
            let value = self.methods((Val::new(0), t), EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(value);
        }
        if self.frame.tokens[d.start()].kind == Kind::LBrace {
            return self.built(d);
        }
        if self.frame.tokens[d.start()].kind == TypeIdent {
            return self.made(self.frame.tokens[d.start()].text(self.frame.file.source));
        }
        (self.frame.tokens[d.start()].kind == Ident).then_some(())?;
        if d.arity() == 0 {
            let value = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(value);
        }
        if d.cases() || d.matched() {
            return self.cases(d.end());
        }
        self.params()?;
        self.body(d.end(), EXPR_DEPTH)
    }

    // The first instance checks g(x, f, y) -> f(x, y). Later calls can skip g.
    pub(super) fn forward(file: &super::Index, d: Def, args: &[Arg]) -> Option<u16> {
        let n = args.len();
        let tokens = &file.tokens[d.start()..d.end()];
        if n >= usize::from(READY / FORWARD) || tokens.len() != n * 4 + 3 || tokens[0].kind != Ident
        {
            return None;
        }
        let i = args.iter().position(|a| matches!(a, Arg::Callback(_)))?;
        let (head, call) = tokens.split_at(n * 2 + 3);
        if head[n * 2 + 2].kind != Arrow || call[1].kind != CallParen {
            return None;
        }
        let params = head[2..].iter().step_by(2).take(n);
        let mut args = call[2..].as_chunks::<2>().0.iter();
        for (p, name) in params.enumerate() {
            let arg = if p == i {
                call[0]
            } else {
                let a = args.next()?;
                matches!(a[1].kind, Comma | RParen).then_some(())?;
                a[0]
            };
            (name.kind == Ident && name.text(file.source) == arg.text(file.source)).then_some(())?;
        }
        Some(u16::try_from(i + 1).ok()? * FORWARD)
    }

    fn forwarded(&self, def: DefId) -> Option<usize> {
        let first = wide(self.heads[def.index()].checked_sub(1)?);
        let index = (self.instances[first].state & !(STARTED | READY)) / FORWARD;
        Some(usize::from(index.checked_sub(1)?))
    }

    pub(super) fn params(&mut self) -> Option<()> {
        let mut slot = Val::new(0);
        for (i, p) in self.instances[self.frame.id].args().enumerate() {
            let arg = self.args[p];
            let v = self.incoming(arg, &mut slot)?;
            self.local(i, arg, v)?;
        }
        Some(())
    }

    /// The value of the parameter at `slot`, which moves to the next one.
    /// A record that arrives one field at a time takes a slot for each field.
    pub(super) fn incoming(&mut self, arg: Arg, slot: &mut Val) -> Option<Val> {
        let first = *slot;
        if self.frame.fields
            && let Arg::Data(t @ RECORD..=END_RECORD) = arg
        {
            let n = self.fields(t)?.len();
            *slot = first + n;
            return Some(self.ssa.record((0..n).map(|i| first + i), t));
        }
        *slot = first + self.slots(arg);
        Some(first)
    }

    pub(super) fn local(&mut self, i: usize, arg: Arg, slot: Val) -> Option<()> {
        self.separator(i)?;
        if let Arg::Pair(a, b) = arg {
            let v = self.pair((slot, a), (slot + 1, b))?;
            return self.pattern(v);
        }
        if let Arg::Data(t) = arg {
            if self.kind() == Kind::LBrace {
                return self.certainly((slot, t));
            }
            if self.kind() == LParen {
                return self.pattern((slot, t));
            }
            if let Some(name) = self.take(TypeIdent) {
                let ty = self.frame.file.scalar(name)?;
                self.types.unify(ty, t)?;
                self.eat(CallParen)?;
                self.certainly((slot, t))?;
                return self.end_args();
            }
        }
        let name = if self.eat(Wild).is_some() {
            ""
        } else {
            let name = self.take(Ident)?;
            self.available(name, self.locals.len())?;
            name
        };
        self.locals.push((name, arg, slot));
        Some(())
    }

    pub(super) fn available(&mut self, name: &str, end: usize) -> Option<()> {
        let scope = &self.locals[self.frame.base..end];
        let named = |p: &&(&str, Arg, Val)| p.0 == name && !matches!(p.1, Arg::Type(_));
        if scope.iter().any(|p| named(&p)) {
            return self.types.fail(format!("duplicate binding {name}"));
        }
        Some(())
    }

    pub(super) fn body(&mut self, end: usize, limit: u16) -> Option<Value> {
        self.end_args()?;
        let result = if self.eat(Arrow).is_some() {
            self.expr(EXPR_DEPTH)?
        } else {
            self.guards(limit, end)?
        };
        (self.frame.at == end).then_some(result)
    }

    pub(super) fn end_args(&mut self) -> Option<()> {
        if self.kind() == Comma && self.frame.tokens[self.frame.at - 1].kind != CallParen {
            self.frame.at += 1;
        }
        self.eat(RParen)
    }

    pub(super) fn peek_method(&self, owner: &str) -> Option<Op> {
        let f = &self.frame;
        let name = f.tokens.get(f.at + 1)?;
        if self.kind() != Dot || !matches!(name.kind, Ident | EffectIdent) {
            return None;
        }
        crate::standard::lookup(owner, name.text(f.file.source))?.op
    }

    /// Whether the token after the next one is `name`, as in `.prepend(x)`.
    fn names(&self, name: &str) -> bool {
        let f = &self.frame;
        let token = f.tokens.get(f.at + 1);
        token.is_some_and(|t| t.text(f.file.source) == name)
    }

    pub(super) fn reference(&mut self, owner: &str) -> Option<Op> {
        let op = self.peek_method(owner)?;
        self.frame.at += 2;
        Some(op)
    }

    pub(super) fn method(&mut self, owner: &str) -> Option<Op> {
        let op = self.reference(owner)?;
        self.eat(CallParen)?;
        Some(op)
    }

    pub(super) fn expect_method(&mut self, owner: &str, op: Op) -> Option<()> {
        (self.method(owner)? == op).then_some(())
    }

    fn host_calls(
        &mut self,
        host: &'a str,
        grouped: bool,
        exits: &mut Vec<(Val, BlockId, Value, BlockId)>,
    ) -> Option<Value> {
        let mut input = None;
        loop {
            if grouped {
                self.bindings(EXPR_DEPTH)?;
                if input.is_some() {
                    self.statement(host, exits, &mut input)?;
                    continue;
                }
            }
            if self.kind() == EffectIdent {
                return self.terminal(host);
            }
            if grouped {
                if self.eat(KwIf).is_some() {
                    let test = self.typed(BOOL, EXPR_DEPTH)?;
                    self.eat(Kind::KwReturn)?;
                    let yes = self.ssa.start();
                    let code = self.exit(host)?;
                    exits.push((test, yes, code, self.ssa.start()));
                    continue;
                }
                let ends = matches!(
                    self.host_method(host),
                    Some(Op::Exit | Op::Run | Op::RunStdin | Op::TryRunStdin)
                );
                if !ends {
                    self.statement(host, exits, &mut input)?;
                    continue;
                }
            }
            let receiver = self.take(Ident)?;
            (receiver == host).then_some(())?;
            let method = self.method(ty::HOST)?;
            match method {
                Op::Run | Op::RunStdin | Op::TryRunStdin => return self.run_host(method),
                Op::Exit => return self.exit_code(),
                _ => return None,
            }
        }
    }

    fn entry(&mut self) -> Option<Value> {
        let host = self.take(Ident)?;
        self.frame.host = Some(host);
        if !self.instances[self.frame.id].args().is_empty() {
            self.eat(Comma)?;
            self.params()?;
        }
        self.end_args()?;
        self.eat(Arrow)?;
        let grouped = self.eat(LParen).is_some();
        let mut exits = Vec::new();
        let mut result = self.host_calls(host, grouped, &mut exits)?;
        self.end_args()?;
        for (test, yes, code, no) in exits.into_iter().rev() {
            result = self.join(test, (yes, code), (no, result))?;
        }
        if grouped {
            self.eat(RParen)?;
        }
        Some(result)
    }

    /// The method of the host that is called next, if any.
    fn host_method(&self, host: &str) -> Option<Op> {
        let tokens = &self.frame.tokens[self.frame.at..];
        let source = self.frame.file.source;
        (tokens.get(1)?.kind == Dot && tokens[0].text(source) == host).then_some(())?;
        crate::standard::lookup(ty::HOST, tokens.get(2)?.text(source))?.op
    }

    /// An expression for its effects, or `test else return host.exit!(code)`.
    fn statement(
        &mut self,
        host: &str,
        exits: &mut Vec<(Val, BlockId, Value, BlockId)>,
        input: &mut Option<(&'a str, Val)>,
    ) -> Option<()> {
        let base = self.locals.len();
        let mut failed = Failed::default();
        let value = if let Some((name, stream)) = input.take() {
            let value = self.close_after(name, stream)?;
            self.eat(Kind::KwIs)?;
            self.matches(value, &mut failed)?
        } else if self
            .frame
            .tokens
            .get(self.frame.at + 2)
            .is_some_and(|t| t.text(self.frame.file.source) == "files")
            && self.frame.tokens[self.frame.at].text(self.frame.file.source) == host
        {
            let (ok, name, stream) = self.open_input()?;
            *input = Some((name, stream));
            (ok, BOOL)
        } else {
            self.line(EXPR_DEPTH, &mut failed)?
        };
        if input.is_some() || self.kind() == KwElse {
            self.expect([KwElse, Kind::KwReturn])?;
            let (yes, code, no) = self.required(value, failed, base, |f| f.exit(host))?;
            exits.push((Val::NONE, yes, code, no));
        } else {
            self.decided(value, &failed, base)?;
        }
        Some(())
    }

    fn terminal(&mut self, host: &str) -> Option<Value> {
        let name = self.take(EffectIdent)?;
        let def = *self.frame.file.names.get(name)?;
        let (file, d) = self.definition(def);
        file.signature(d)?;
        self.eat(CallParen)?;
        (self.take(Ident)? == host).then_some(())?;
        let base = self.inputs.len();
        let mut args = std::mem::take(&mut self.spill);
        args.clear();
        for i in 0..d.arity() {
            self.eat(Comma)?;
            args.push(self.argument(def, i, EXPR_DEPTH, true)?);
        }
        let result = self.dispatch(def, &mut args, base, false);
        self.spill = args;
        result
    }

    fn exit(&mut self, host: &str) -> Option<Value> {
        let code = if self.kind() == EffectIdent {
            self.terminal(host)?
        } else {
            (self.take(Ident)? == host).then_some(())?;
            self.expect_method(ty::HOST, Op::Exit)?;
            self.exit_code()?
        };
        self.end_args()?;
        Some(code)
    }

    fn exit_code(&mut self) -> Option<Value> {
        if let Some(digits) = self.take(Number) {
            return Some((self.ssa.int(digits.parse::<u8>().ok()?.into()), NUM));
        }
        Some((self.typed(U8, EXPR_DEPTH)?, U8))
    }

    #[inline]
    fn atom(&mut self, next: u16) -> Option<Value> {
        Some(match self.kind() {
            Number | Minus | Kind::Decimal | Kind::Char => return self.signed_literal(next),
            Kind::Bang => {
                self.frame.at += 1;
                let (v, t) = self.operand(next.checked_sub(1)?)?;
                let (mask, ty) = match self.types.root(t) {
                    BOOL => (1, BOOL),
                    U8 => (255, U8),
                    U16 => (0xffff, U16),
                    U32 => (i64::from(u32::MAX), U32),
                    U64 => (-1, U64),
                    _ => return None,
                };
                let mask = self.ssa.bind(Inst::Num(mask), ty);
                (self.ssa.binary(Bin::Xor, v, mask, t), t)
            }
            Ident => self.name(next)?,
            TypeIdent => self.tag(next)?,
            Kind::StrStart => (self.string(next, false)?, TEXT),
            Kind::LBrace if self.frame.tokens[self.frame.at + 1].kind == Kind::RBrace => {
                self.expect([Kind::LBrace, Kind::RBrace])?;
                self.construct_tuple(&[])?
            }
            Kind::LBrace => self.record(next, None)?,
            LBracket => self.literal_list(next)?,
            LParen => return self.group(next),
            _ => return None,
        })
    }

    #[inline]
    fn signed_literal(&mut self, next: u16) -> Option<Value> {
        let negative = self.eat(Minus).is_some();
        // A method call binds more tightly than unary minus.
        if negative
            && (!matches!(self.kind(), Number | Kind::Decimal)
                || self.frame.tokens[self.frame.at + 1].kind == Dot)
        {
            let (v, t) = self.operand(next.checked_sub(1)?)?;
            if self.types.root(t) == F64 {
                let sign = self.ssa.bind(Inst::Num(i64::MIN), U64);
                return Some((self.ssa.binary(Bin::Xor, v, sign, F64), F64));
            }
            self.types.unify(t, INT)?;
            let zero = self.ssa.int(0);
            return Some((self.ssa.binary(Bin::Sub, zero, v, INT), INT));
        }
        let token = self.frame.tokens[self.frame.at];
        self.frame.at += 1;
        self.literal(token, self.frame.file.source, negative)
    }

    fn group(&mut self, next: u16) -> Option<Value> {
        self.frame.at += 1;
        let base = self.locals.len();
        let start = self.frame.at;
        self.bindings(next)?;
        let block = self.frame.at != start;
        let mut v = self.lines(next)?;
        if !block && self.eat(Comma).is_some() {
            let b = self.expr(next)?;
            if self.eat(Comma).is_some() && self.kind() != RParen {
                let mut fields = vec![v, b, self.expr(next)?];
                while self.eat(Comma).is_some() && self.kind() != RParen {
                    fields.push(self.expr(next)?);
                }
                v = self.tuple(&fields)?;
            } else {
                v = self.pair(v, b)?;
            }
        }
        self.locals.truncate(base);
        self.eat(RParen)?;
        Some(v)
    }

    pub(super) fn expr(&mut self, limit: u16) -> Option<Value> {
        self.expression(limit, true)
    }

    fn expression(&mut self, limit: u16, conditional: bool) -> Option<Value> {
        let base = self.locals.len();
        let mut reader = Reader::new(self, limit)?;
        let value = faun_syntax::expression(&mut reader, conditional).ok()?;
        let failed = reader.failed;
        self.checked(value, failed, base)
    }

    /// The last expression of a block, or a condition before `else return`.
    pub(super) fn line(&mut self, limit: u16, failed: &mut Failed) -> Option<Value> {
        let mut reader = Reader::new(self, limit)?;
        let value = faun_syntax::expression(&mut reader, true).ok()?;
        if let Some(checks) = reader.failed {
            failed.append(*checks);
        }
        Some(value)
    }

    /// Go on only if a condition holds, with the names it binds.
    pub(super) fn condition(&mut self, limit: u16, failed: &mut Failed) -> Option<()> {
        let outer = std::mem::replace(&mut self.frame.outer, self.locals.len());
        let mut reader = Reader::new(self, limit)?;
        let (test, ty) = faun_syntax::expression(&mut reader, false).ok()?;
        if let Some(checks) = reader.failed {
            failed.append(*checks);
        }
        self.frame.outer = outer;
        if test != Val::NONE {
            self.types.unify(ty, BOOL)?;
            self.check(test, failed);
        }
        Some(())
    }

    fn operand(&mut self, next: u16) -> Option<Value> {
        let v = self.atom(next)?;
        if matches!(self.kind(), Dot | Question) {
            self.methods(v, next)
        } else {
            Some(v)
        }
    }

    /// The type of a value before a method call, if it's a list without items or
    /// one whose items have no type yet.
    fn receiver(&mut self, (v, t): Value) -> Ty {
        let root = self.types.root(t);
        if root != EMPTY && !self.unknown(root) {
            return t;
        }
        match self.peek_method(ty::LIST) {
            Some(Op::Append) => EMPTY,
            None if self.names("prepend") => EMPTY,
            // Assume that the items are numbers.
            Some(Op::Get | Op::Contains) if self.growing((v, root)) => NUMS,
            _ => t,
        }
    }

    /// The fields and method calls after a value.
    pub(super) fn methods(&mut self, mut v: Value, next: u16) -> Option<Value> {
        while matches!(self.kind(), Dot | Question) {
            self.resolve_argument(v)?;
            if self.eat(Question).is_some() {
                v = self.attempt(v)?;
                continue;
            }
            v.1 = self.receiver(v);
            if let Some(value) = self.derived_method(v, next)? {
                v = value;
                continue;
            }
            v = match self.types.root(v.1) {
                t if t > LAST && self.types.template(t) == crate::check::RESULT => {
                    self.result_method((v.0, t), next)?
                }
                t if self.carries((v.0, t)) => self.result_method((v.0, t), next)?,
                t @ (RECORD..=END_RECORD) => self.project(v.0, t, next)?,
                t if Types::is_open(t) => self.project(v.0, t, next)?,
                TEXT => self.text_method(v.0, next)?,
                t if self.is_result(t) => self.result_method((v.0, t), next)?,
                STATUS => {
                    self.expect_method(ty::RESULT, Op::IsOk)?;
                    self.end_args()?;
                    (v.0, BOOL)
                }
                EMPTY | RANGE | INTS..=ROWS | TEXTS => self.list_method(v, next)?,
                F64 if self.peek_method(ty::F64) == Some(Op::Fixed) => {
                    let after = self.frame.tokens.get(self.frame.at + 5);
                    if after.is_some_and(|t| t.kind == Kind::InterpolationEnd) {
                        // Printing the text doesn't need to allocate it.
                        break;
                    }
                    (self.fixed(v.0, Host::FixedText)?, TEXT)
                }
                _ => self.numeric_method(v, next)?,
            };
        }
        Some(v)
    }

    pub(super) fn join(
        &mut self,
        test: Val,
        (yes, a): (BlockId, Value),
        (no, b): (BlockId, Value),
    ) -> Option<Value> {
        let b = self.agree(a, b)?;
        let errors = self.either_errors(a, b);
        let a = if a.1 == FAILED && !super::boxed::spread(b.1) {
            (a.0, b.1)
        } else {
            a
        };
        let (ty, item) = self.either(a, b)?;
        if matches!(ty, PAIR | TRY_PAIR | TUPLE) {
            (a.1 == ty && b.1 == ty).then_some(())?;
            return self.join_tuple(test, (yes, a), (no, b), (ty, errors));
        }
        if matches!(ty, RECORD..=END_RECORD)
            && let (Some(x), Some(y)) = (self.ssa.fields(a.0), self.ssa.fields(b.0))
            && let Some(fields) = self.flat_record(ty)
        {
            let result =
                self.ssa
                    .join_record(test, (yes, x), (no, y), fields.iter().map(|f| f.1), ty);
            return Some((result, ty));
        }
        let id = self.ssa.join(test, (yes, [a.0]), (no, [b.0]), [ty]);
        self.set_errors(id, errors);
        if matches!(ty, INTS..=END_LIST | EMPTY) {
            self.join_length(id, a.0, b.0);
        }
        Some(self.with_items(id, ty, item))
    }

    fn join_tuple(
        &mut self,
        test: Val,
        (yes, a): (BlockId, Value),
        (no, b): (BlockId, Value),
        (ty, errors): (Ty, Option<Errors>),
    ) -> Option<Value> {
        let (left, right) = (self.components(a.0), self.components(b.0));
        (left.len() == right.len()).then_some(())?;
        let start = self.members.len();
        let mut slot = Val::new(self.ssa.ssa().repr.len());
        for (x, y) in left.clone().zip(right.clone()) {
            let (x, y) = (self.members[x], self.members[y]);
            (x.width == y.width).then_some(())?;
            let (field_ty, link) = self.either(x.value, y.value)?;
            let value = self.with_items(slot, field_ty, link);
            if self.valued {
                self.set_errors(slot, self.either_errors(x.value, y.value));
            }
            self.members.push(super::pairs::Member {
                value,
                width: x.width,
            });
            slot = slot + 1;
        }
        let values = |i: usize| self.members[i].value.0;
        self.ssa.join(
            test,
            (yes, left.map(values)),
            (no, right.map(values)),
            self.members[start..].iter().map(|m| m.value.1),
        );
        self.set_errors(self.members[start].value.0, errors);
        Some((Val::new(start), ty))
    }

    pub(super) fn branch(&mut self, limit: u16) -> Option<Value> {
        self.expression(limit, false)
    }

    pub(super) fn guards(&mut self, limit: u16, end: usize) -> Option<Value> {
        let next = limit.checked_sub(1)?;
        self.eat(KwIf)?;
        let (base, known) = (self.locals.len(), self.known.len());
        let mut failed = Failed::default();
        self.condition(next, &mut failed)?;
        let early = end == 0 && self.eat(Kind::KwReturn).is_some();
        let yes = self.ssa.block();
        let a = if early {
            self.expr(next)?
        } else {
            self.eat(KwThen)?;
            self.branch(next)?
        };
        self.locals.truncate(base);
        let no = self.otherwise(&failed)?;
        let b = if early {
            self.lines(next)?
        } else if self.kind() == KwIf {
            self.guards(next, end)?
        } else if self.eat(KwElse).is_some() {
            self.branch(next)?
        } else if self.frame.at < end {
            // The next clause binds its own names to the same parameters.
            self.expect([Ident, CallParen])?;
            self.locals.truncate(self.frame.base);
            self.params()?;
            self.body(end, next)?
        } else {
            return self.types.fail("missing else or final clause");
        };
        self.known.truncate(known);
        self.join(Val::NONE, (yes, a), (no, b))
    }

    pub(super) fn lookup(&mut self, name: &str) -> Option<(Arg, Val)> {
        (self.frame.host != Some(name)).then_some(())?;
        if let Some(local) = self.binding(name) {
            return Some(local);
        }
        let f = &self.frame;
        self.named(f.file.find(f.at.saturating_sub(1), name)?)
    }

    pub(super) fn named(&mut self, def: DefId) -> Option<(Arg, Val)> {
        let (file, d) = self.definition(def);
        if d.arity() != 0 {
            return Some((Arg::Callback(def), Val::NONE));
        }
        let value = d.start() + 2;
        (file.tokens[value - 1].kind == Kind::Eq).then_some(())?;
        let token = file.tokens[value];
        let literal = d.end() == value + 1
            && (!matches!(token.kind, Ident | TypeIdent)
                || matches!(token.text(file.source), ty::TRUE | ty::FALSE));
        if !literal {
            let number = |t: &Token| matches!(t.kind, Number | Kind::Char | Comma);
            if d.signature == 0
                && token.kind == LBracket
                && let [_, items @ .., _] = &file.tokens[value..d.end()]
                && items.iter().all(number)
            {
                // Each use decides the type of the numerals.
                let frame = self.frame;
                (self.frame.file, self.frame.tokens, self.frame.at) = (file, &file.tokens, value);
                let (v, t) = self.literal_list(EXPR_DEPTH)?;
                self.frame = frame;
                return Some((Arg::Data(t), v));
            }
            return self.global(def);
        }
        let (v, mut ty) = self.literal(token, file.source, false)?;
        if d.signature != 0 {
            let super::Type::Data(t) = file.signature(d)?.result else {
                return None;
            };
            self.types.unify(ty, t.into())?;
            ty = t.into();
        }
        Some((Arg::Data(ty), v))
    }

    /// A constant that the program computes when it starts.
    fn global(&mut self, def: DefId) -> Option<(Arg, Val)> {
        let (id, t) = self.instance(def, &mut [])?;
        if self.instances[id].state == STARTED {
            return self.types.fail("recursive constant");
        }
        if self.instances[id].state == 0 {
            let prior = self.resolution;
            self.resolution = Resolution::Initializer;
            self.force(id)?;
            self.resolution = prior;
            // Constants have one instance. Its variant count stores the stack slot.
            self.constants += 1;
            (self.constants < STARTED).then_some(())?;
            self.instances[id].state |= self.constants;
        }
        let ty = self.types.root(t);
        self.types.field(ty, true)?;
        let slot = self.instances[id].state & !STARTED;
        Some((Arg::Data(ty), self.ssa.bind(Inst::Global(slot), ty)))
    }

    pub(super) fn binding(&self, name: &str) -> Option<(Arg, Val)> {
        let &(_, arg, v) = self.locals[self.frame.base..]
            .iter()
            .rev()
            .find(|p| p.0 == name)?;
        Some((arg, v))
    }

    pub(super) fn literal(&mut self, token: Token, source: &str, negative: bool) -> Option<Value> {
        let word = token.text(source);
        let numeral = |kind| Numeral {
            span: token.span(),
            kind,
        };
        let (bits, ty) = match token.kind {
            Number => {
                let n = numeral(NumeralKind::Number);
                let number = if word.starts_with('0') {
                    i64::from_str_radix(n.digits(source), n.radix(source))
                } else {
                    word.parse()
                };
                let Some(x) = number.ok().filter(|&x| x < SMALL) else {
                    return self.large(n, source, negative);
                };
                if !negative {
                    return Some(self.numeral(x));
                }
                (-x, INT)
            }
            Kind::Char => {
                let c =
                    faun_syntax::literal::scalar(numeral(NumeralKind::Character), source).ok()?;
                let n = u32::from(c);
                // Character literals stand for ASCII when used as bytes.
                let bits = n.bit_width().max(if c.is_ascii() { 0 } else { 9 });
                return Some((self.ssa.int(n.into()), self.types.literal(bits.into())));
            }
            Kind::Decimal => {
                let n = word.parse::<f64>().ok()?;
                ((if negative { -n } else { n }).to_bits().cast_signed(), F64)
            }
            TypeIdent if matches!(word, ty::TRUE | ty::FALSE) => {
                (i64::from(word == ty::TRUE), BOOL)
            }
            _ => return None,
        };
        Some((self.ssa.bind(Inst::Num(bits), ty), ty))
    }

    fn numeral(&mut self, n: i64) -> Value {
        if n < 0 {
            return (self.ssa.int(n), self.types.difference());
        }
        let bits = n.cast_unsigned().bit_width();
        (self.ssa.int(n), self.types.literal(bits.into()))
    }

    fn large(&mut self, n: Numeral, source: &str, negative: bool) -> Option<Value> {
        let value = faun_syntax::literal::magnitude(n, source).ok()?;
        let ty = if negative {
            INT
        } else {
            self.types.literal(value.bits())
        };
        let v = self
            .ssa
            .numeral(value.iter_u64_digits().map(u64::cast_signed), ty);
        if !negative {
            return Some((v, ty));
        }
        let zero = self.ssa.int(0);
        Some((self.ssa.binary(Bin::Sub, zero, v, INT), INT))
    }

    fn arguments(&mut self, next: u16) -> Option<Value> {
        match self.method(ty::LIST)? {
            Op::Get => self.argument_at(next),
            Op::Size => {
                self.eat(RParen)?;
                Some((self.ssa.bind(Inst::Argc, U64), NAT))
            }
            _ => None,
        }
    }

    pub(super) fn allow_effect(&mut self) -> Option<()> {
        if self.frame.inline == Some(faun_syntax::ast::Arrow::Pure) || self.frame.host.is_none() {
            return self.types.fail("effect in a pure callback");
        }
        Some(())
    }

    fn name(&mut self, next: u16) -> Option<Value> {
        let name = self.take(Ident)?;
        if self.frame.id == 0 && name == "args" && self.frame.host.is_none() {
            return self.arguments(next);
        }
        if self.frame.host == Some(name) {
            self.allow_effect()?;
            let file = self.frame.file;
            let field = file.tokens.get(self.frame.at + 1)?.text(file.source);
            if field == "stdin" {
                return self.stdin(name, next);
            }
            if matches!(field, "stdout" | "stderr") {
                self.expect([Dot, Ident])?;
                self.expect_method(ty::STDOUT, Op::Write)?;
                let bytes = self.typed(BYTES, next)?;
                self.end_args()?;
                if field == "stderr" {
                    let status = self.ssa.host(Host::ReportError, &[bytes], U64);
                    let success = self.ssa.int(1);
                    return Some((self.ssa.binary(Bin::Eq, status, success, STATUS), STATUS));
                }
                self.ssa.host(Host::WriteBytes, &[bytes], U64);
                return Some((self.flush(), U64));
            }
            let op = self.method(ty::HOST)?;
            if op != Op::Args {
                self.print_call(op)?;
                return self.construct_tuple(&[]);
            }
            self.eat(RParen)?;
            return self.arguments(next);
        }
        match self.lookup(name) {
            Some((Arg::Data(t), v)) => Some((v, t)),
            Some((Arg::Callback(def), _)) => self.call(def, None, next),
            Some((Arg::Type(t), _)) => self.type_function(t, next),
            Some((Arg::Pair(..), _)) => unreachable!("pair parameters are bound as locals"),
            None => self.library_call(name, next),
        }
    }

    /// Another definition of the library type or module that the current one is in.
    fn neighbor(&self, name: &str) -> Option<&'static crate::standard::Entry> {
        let entry = self.frame.file.origin?;
        let (owner, _) = entry.key().rsplit_once('.')?;
        crate::standard::lookup(owner, name)
            .or_else(|| crate::standard::lookup(entry.code().0, name))
    }

    /// A value or function that an argument names.
    pub(super) fn argument_named(&mut self, name: &str) -> Option<(Arg, Val)> {
        if let Some(found) = self.lookup(name) {
            return Some(found);
        }
        let def = self.library_def(self.neighbor(name)?)?;
        Some((Arg::Callback(def), Val::NONE))
    }

    fn library_call(&mut self, name: &str, next: u16) -> Option<Value> {
        (self.types.error.is_none()).then_some(())?;
        if self.frame.file.origin.is_some() {
            let e = self.neighbor(name)?;
            let owner = e.key().rsplit_once('.')?.0;
            if e.op == Some(Op::Wrap) {
                self.eat(CallParen)?;
                return self.conversion(Op::Wrap, owner, next);
            }
            if matches!(e.op, Some(Op::ShiftLeft | Op::ShiftRight)) {
                self.eat(CallParen)?;
                let v = self.expr(next)?;
                self.eat(Comma)?;
                return self.numeric_operation(e, v, next);
            }
            if e.arity == 0 {
                return self.scalar_constant(owner, e);
            }
            let def = self.library_def(e)?;
            return self.call(def, None, next);
        }
        self.types.fail(format!("unknown name {name}"))
    }

    fn push_slots(&mut self, first: Val, count: usize) {
        self.inputs.extend((0..count).map(|i| first + i));
    }

    // A specialized callback is known statically. Only its free variables travel
    // at run time, as consecutive arguments in the callback's position.
    fn lambda(&mut self) -> Option<Arg> {
        let file = self.frame.file;
        let id = file.callback(self.frame.at)?;
        let d = file.defs[id];
        let def = DefId::new(file.base + id)?;
        let tokens = &file.tokens[d.start() + 1..d.end()];
        let section = file.tokens[d.start()].kind == Dot;
        let body = match tokens.iter().position(|t| t.kind == Bar) {
            _ if section => 1,
            bar => bar? + 1,
        };
        for t in &tokens[..if section { 0 } else { body }] {
            if t.kind == Ident {
                self.available(t.text(file.source), self.locals.len())?;
            }
        }
        let start = self.environment.len();
        let base = self.inputs.len();
        self.free_names(tokens, body, start)?;
        self.frame.at = d.end();
        self.capture(def, start, self.inputs.len() - base)
            .map(Arg::Callback)
    }

    fn free_names(&mut self, tokens: &'a [Token], body: usize, start: usize) -> Option<()> {
        let file = self.frame.file;
        // A pattern can bind more names in the body. A call's head is a use
        // even when the surrounding expression introduces a name.
        let inner = tokens.get(body..)?;
        let patterns = std::cell::LazyCell::new(|| {
            inner
                .iter()
                .any(|t| matches!(t.kind, Kind::Eq | Kind::KwIs | Kind::LBrace | Bar))
        });
        let mentions = |part: &[Token], name| {
            part.iter()
                .any(|t| t.kind == Ident && t.text(file.source) == name)
        };
        for i in body..tokens.len() {
            if tokens[i].kind == EffectIdent {
                self.frame.at += i + 1;
                return self.types.fail("effect in a pure callback");
            }
            if tokens[i].kind != Ident || tokens[i - 1].kind == Dot {
                continue;
            }
            let name = tokens[i].text(file.source);
            if let Some((arg, v)) = self.binding(name) {
                if !self.environment[start..].iter().any(|&(n, _)| n == name) {
                    self.capture_local(name, arg, v)?;
                }
            } else if !file.in_library()
                && self.frame.host != Some(name)
                && !mentions(&tokens[..body], name)
                && file.find(self.frame.at, name).is_none()
                && (!*patterns
                    || tokens.get(i + 1).is_some_and(|t| t.kind == CallParen)
                        && !mentions(&tokens[body..i], name))
            {
                self.frame.at += i + 1;
                return self.types.fail(format!("unknown name {name}"));
            }
        }
        Some(())
    }

    fn capture_local(&mut self, name: &'a str, mut arg: Arg, mut v: Val) -> Option<()> {
        if let Arg::Data(t) = arg {
            let (whole, t) = self.boxed((v, t))?;
            v = whole;
            let t = self.settle((v, t), NUM)?;
            self.types.field(t, true)?;
            arg = Arg::Data(self.types.root(t));
        }
        self.environment.push((name, arg));
        self.push_slots(v, self.slots(arg));
        Some(())
    }

    fn capture(&mut self, source: DefId, start: usize, slots: usize) -> Option<DefId> {
        let mut id = source;
        for _ in 0..256 {
            use std::collections::hash_map::Entry;
            let c = match self.closures.entry(id) {
                Entry::Occupied(e) => e.into_mut(),
                Entry::Vacant(e) => {
                    e.insert(super::Closure {
                        source,
                        next: None,
                        env: start.try_into().ok()?..self.environment.len().try_into().ok()?,
                        slots: slots.try_into().ok()?,
                    });
                    return Some(id);
                }
            };
            if self.environment[wide(c.env.start)..wide(c.env.end)] == self.environment[start..] {
                self.environment.truncate(start);
                return Some(id);
            }
            if c.next.is_none() {
                c.next = Some(DefId::new(self.heads.len())?);
                self.heads.push(0);
            }
            id = c.next?;
        }
        self.types.fail("too many capture variants")
    }

    #[inline]
    fn argument(&mut self, def: DefId, i: usize, next: u16, concrete: bool) -> Option<Arg> {
        if matches!(self.kind(), Bar | Dot) {
            return self.lambda();
        }
        let f = &self.frame;
        if self.kind() == TypeIdent
            && f.tokens[f.at + 1].kind == Dot
            && f.tokens[f.at + 2].kind == Ident
            && matches!(f.tokens[f.at + 3].kind, Comma | RParen)
        {
            let own = f.file.scalar(f.tokens[f.at].text(f.file.source));
            let start = f.at;
            if let Some(def) = self.function_named(own)
                && self.definition(def).1.arity() > 0
            {
                return Some(Arg::Callback(def));
            }
            self.frame.at = start;
        }
        if self.kind() == TypeIdent
            && let Some(def) = self.maker()
        {
            return Some(Arg::Callback(def));
        }
        let f = &self.frame;
        let value = if self.kind() == Ident && matches!(f.tokens[f.at + 1].kind, Comma | RParen) {
            let (arg, slot) = self.argument_named(f.tokens[f.at].text(f.file.source))?;
            self.frame.at += 1;
            let Arg::Data(t) = arg else {
                self.push_slots(slot, self.slots(arg));
                return Some(arg);
            };
            (slot, t)
        } else {
            self.expr(next)?
        };
        let value = self.resolve_argument(value)?;
        self.pass(value, def, i, concrete)
    }

    /// Whether a function can be checked before its caller. The caller may have
    /// to decide a type variable first.
    pub(super) fn early(&mut self, id: usize) -> bool {
        let Some(instance) = self.instances.get(id) else {
            return false;
        };
        instance.state & STARTED == 0
            && self.varied.get(&id) != Some(&true)
            && !(instance.result > LAST
                && self.types.unsettled(instance.result)
                && self.args[instance.args()]
                    .iter()
                    .any(|arg| matches!(arg, Arg::Callback(_))))
    }

    /// Whether a function without a signature can return part of a generic type.
    pub(super) fn generic(&self, id: usize, t: Ty) -> bool {
        t > LAST && {
            let (file, d) = self.definition(self.instances[id].def);
            d.signature == 0 && !file.generics.is_empty()
        }
    }

    #[inline]
    pub(super) fn resolve_argument(&mut self, value: Value) -> Option<Value> {
        if value.1 <= LAST {
            return Some(value);
        }
        self.resolve_call(value)
    }

    fn resolve_call(&mut self, value: Value) -> Option<Value> {
        // An argument's representation is part of the callee's specialization.
        if self.unknown(value.1)
            && let Some((id, _)) = self.ssa.call_args(value.0)
            && self.early(id)
        {
            self.force(id)?;
            let output = self.aggregates.get(&id).and_then(|a| a.output);
            if let Some(Output::Pair(first, _) | Output::Array(first, _)) = output {
                // The other results have to come right after the call.
                let last = self.ssa.ssa().repr.len() - 1;
                (value.0.index() == last).then_some(())?;
                self.ssa.refine(value.0, first);
            }
            let t = self.types.root(value.1);
            return self.call_result(value.0, t, output);
        }
        Some(value)
    }

    fn traversal_call(&mut self, receiver: Option<Value>, op: Op, next: u16) -> Option<Value> {
        let input = if let Some(v) = receiver {
            v
        } else if op == Op::Fold || self.kind() == KwIf {
            let v = self.expr(next)?;
            self.eat(Comma)?;
            v
        } else {
            // Read just the list operand. If a loop consumes our callback,
            // the next infix operator belongs to the caller.
            let depth = next.checked_sub(1)?;
            let mark = self.consumers.len();
            self.consumers.push((self.frame.id, depth, op));
            let mut v = self.operand(depth)?;
            if self.consumers.len() <= mark {
                return Some(v);
            }
            self.consumers.pop();
            if self.eat(Kind::KwIs).is_some() {
                v = self.arms(v, depth)?;
            }
            self.eat(Comma)?;
            v
        };
        let input = self.resolve_argument(input)?;
        self.sequence_call(input, op, next)
    }

    pub(super) fn call(&mut self, def: DefId, receiver: Option<Value>, next: u16) -> Option<Value> {
        if receiver.is_none() && self.eat(CallParen).is_none() {
            return self.builder(def, next);
        }
        let (file, d) = self.definition(def);
        if let Some(op) = d.traversal
            && (d.signature == 0 || file.signature(d)?.traversal(op)?)
        {
            return self.traversal_call(receiver, op, next);
        }
        let arity = d.arity();
        (arity > 0).then_some(())?;
        let mut local = [Arg::Data(INT); 4];
        let mut spill = Vec::new();
        let args = if let Some(args) = local.get_mut(..arity) {
            args
        } else {
            spill = std::mem::take(&mut self.spill);
            spill.resize(arity, Arg::Data(INT));
            &mut spill[..]
        };
        let eager = receiver.is_some() || d.matched() || file.origin.is_some();
        let base = self.inputs.len();
        for (i, arg) in args.iter_mut().enumerate() {
            *arg = if let (0, Some(v)) = (i, receiver) {
                self.pass(v, def, 0, true)?
            } else {
                self.separator(i - usize::from(receiver.is_some()))?;
                self.argument(def, i, next, eager || d.signature != 0)?
            };
            if eager && d.signature == 0 && *arg == Arg::Data(EMPTY) {
                *arg = Arg::Data(self.types.empty_list());
            }
        }
        self.end_args()?;
        self.concrete_call(d, base);
        let value = self.dispatch(def, args, base, eager);
        if !spill.is_empty() {
            self.spill = spill;
        }
        value
    }

    fn concrete_call(&mut self, d: Def, base: usize) {
        if !self.ssa.roots.is_empty() && d.concrete() {
            for &v in &self.inputs[base..] {
                self.ssa.fixed(v);
            }
        }
    }
    pub(super) fn dispatch(
        &mut self,
        def: DefId,
        args: &mut [Arg],
        base: usize,
        eager: bool,
    ) -> Option<Value> {
        let force = eager || (1..32).contains(&self.depth);
        if args.len() > 1
            && !force
            && let Some(i) = self.forwarded(def)
            && let Arg::Callback(target) = args[i]
            && self.instances[self.frame.id].def != target
            && args
                .iter()
                .enumerate()
                .all(|(j, a)| j == i || matches!(*a, Arg::Data(t) if self.word(t) || t == BOOL))
            && !self.definition(target).1.matched()
        {
            // Captures travel after the ordinary parameters of a direct call.
            let captured = self.slots(args[i]);
            self.inputs[base + i..].rotate_left(captured);
            args[i..].rotate_left(1);
            let (id, t) = self.instance(target, args.split_last_mut()?.1)?;
            return self.call_bound(id, t, base);
        }
        let (id, mut t) = self.instance(def, args)?;
        // Check readers early to propagate borrows up the call chain. Main
        // has no parameters to lend and should constrain inferred results first.
        let reader = self.depth == 0
            && (crate::check::scalar(t) || t > LAST && self.frame.id != 0)
            && args
                .iter()
                .any(|a| matches!(*a, Arg::Data(t) if !crate::check::scalar(t)));
        if (force || reader || self.generic(id, t)) && self.early(id) {
            self.force(id)?;
            t = self.vary(id, t);
        }
        self.invoke(id, t, base)
    }

    pub(super) fn invoke(&mut self, id: usize, t: Ty, base: usize) -> Option<Value> {
        let callback = Arg::Callback(self.instances[id].def);
        let count = self.slots(callback);
        if count != 0 {
            let &(_, _, slot) = self.locals[self.frame.base..]
                .iter()
                .rev()
                .find(|p| p.1 == callback)?;
            self.push_slots(slot, count);
        }
        self.call_bound(id, t, base)
    }

    fn resolve_callee(&mut self, id: usize, t: Ty) -> Option<()> {
        // Initializers must see all dependencies before claiming a global slot.
        // A queued callee could still introduce another constant.
        if self.instances[id].state & STARTED == 0
            && (self.resolution == Resolution::Initializer
                || (self.ssa.loops != 0
                    || matches!(
                        self.kind(),
                        Dot | Question | Kind::KwIs | Kind::InterpolationEnd
                    ))
                    && self.unknown(t)
                    && self.early(id))
        {
            self.force(id)?;
        }
        if id == self.frame.id {
            if self.unknown(t) && self.depth > 0 {
                self.expect_pair(id)?;
            }
        } else if self.instances[id].state & READY == 0 {
            if self.resolution == Resolution::Initializer {
                return self.types.fail("unresolved constant dependency");
            }
            self.frame.pending = true;
        }
        Some(())
    }

    fn call_bound(&mut self, id: usize, t: Ty, base: usize) -> Option<Value> {
        self.resolve_callee(id, t)?;
        let call = self.aggregates.get(&id);
        let output = call.and_then(|a| a.output);
        if call.is_some_and(|a| a.fields) {
            self.pass_fields(id, base)?;
        }
        let t = self.types.root(t);
        let first = match output {
            Some(Output::Pair(x, _) | Output::Array(x, _) | Output::Record(x)) => x,
            _ if matches!(t, PAIR | TRY_PAIR | TUPLE) => return None,
            _ => t,
        };
        let v = self.ssa.call(id, &self.inputs[base..], first);
        self.inputs.truncate(base);
        let value = self.call_result(v, t, output)?;
        if crate::check::scalar(t) {
            return Some(value);
        }
        let (file, d) = self.definition(self.instances[id].def);
        if file.origin.is_none() && !d.fails() {
            return Some(value);
        }
        let errors = self.declared_errors(file, d, d.arity());
        if errors.is_some() && matches!(value.1, PAIR | TUPLE) {
            let members = self.members_of(value)?;
            self.declare_errors(errors, &members)?;
        } else {
            self.declare_errors(errors, &[value])?;
        }
        Some(value)
    }

    fn call_result(&mut self, v: Val, t: Ty, output: Option<Output>) -> Option<Value> {
        match output {
            Some(Output::Record(_)) => {
                let fields = self.fields(t)?;
                for (&(_, ty), read) in fields[1..].iter().zip([Inst::Second, Inst::Third]) {
                    self.ssa.bind(read, ty);
                }
                Some((self.ssa.record((0..fields.len()).map(|i| v + i), t), t))
            }
            Some(Output::Array(list, n)) => {
                let ty = super::loops::item(list)?;
                let start = self.members.len();
                for i in 0..n {
                    let at = self.ssa.int(i.into());
                    let value = (self.read_item(v, at, ty)?, ty);
                    self.members.push(super::pairs::Member { value, width: 0 });
                }
                self.members[start].width = n.into();
                Some((Val::new(start), TUPLE))
            }
            Some(Output::Pair(x, y)) => {
                let second = self.ssa.bind(Inst::Second, y);
                Some((self.pair((v, x), (second, y))?.0, t))
            }
            Some(Output::List(n)) => {
                self.call_length(n, v);
                Some((v, t))
            }
            None => Some((v, t)),
        }
    }

    /// Whether a call hasn't returned enough to tell how to use its result.
    pub(super) fn unknown(&mut self, t: Ty) -> bool {
        let ty = self.types.root(t);
        ty > LAST && !self.types.undecided(ty)
    }

    /// Whether a type is a number with a known layout.
    fn word(&self, t: Ty) -> bool {
        integer(t) || t == F64 || self.types.undecided(t)
    }
}

impl Front<'_, '_> {
    pub(super) fn arithmetic(&mut self, op: Bin, a: Value, b: Value) -> Option<Value> {
        let ty = self.types.binary(op, a.1, b.1)?;
        if self.types.exact(ty) && self.types.exact(a.1) && self.types.exact(b.1) {
            if let Some(n) = self.fold(op, a.0, b.0) {
                // The operands and the result must all fit the chosen word.
                let (v, result) = self.numeral(n);
                return Some((v, self.types.operand(ty, result)?));
            }
            if op == Bin::Sub && self.ssa.smaller(a.0, b.0) == Some(true) {
                let signed = self.types.difference();
                self.types.unify(ty, signed)?;
            }
        }
        let ty = self.types.open(ty);
        let v = self.ssa.binary(op, a.0, b.0, ty);
        if !self.ssa.roots.is_empty() {
            if !matches!(op, Bin::Shl | Bin::Shr) {
                self.ssa.same(a.0, b.0);
            }
            if !op.compares() {
                self.ssa.roots[v.index()] = self.ssa.source(a.0);
            }
        }
        Some((v, ty))
    }

    // Leave a result that isn't small to the running program.
    fn fold(&self, op: Bin, a: Val, b: Val) -> Option<i64> {
        let repr = &self.ssa.ssa().repr;
        if repr[a.index()].ty() != NUM || repr[b.index()].ty() != NUM {
            return None;
        }
        op.fold(self.ssa.number(a)?, self.ssa.number(b)?)
    }
}

impl Bin {
    pub(crate) fn fold(self, a: i64, b: i64) -> Option<i64> {
        let n = match self {
            Self::Add => a.checked_add(b),
            Self::Sub => a.checked_sub(b),
            Self::Mul => a.checked_mul(b),
            Self::Div => Some(a.checked_div_euclid(b).unwrap_or(0)),
            Self::Rem => Some(a.checked_rem_euclid(b).unwrap_or(a)),
            Self::And => Some(a & b),
            Self::Or => Some(a | b),
            Self::Xor => Some(a ^ b),
            Self::Shl if (0..61).contains(&b) => a.checked_mul(1 << b),
            Self::Shr if b >= 0 => Some(if b < 64 { a >> b } else { 0 }),
            _ => None,
        }?;
        (-SMALL..SMALL).contains(&n).then_some(n)
    }
}

// Parsing a right operand can emit extra blocks, for example in a & b.
struct Reader<'r, 'a, 's> {
    front: &'r mut Front<'a, 's>,
    /// Where the names that this expression binds start.
    base: usize,
    next: u16,
    remaining: u16,
    previous: Option<BinaryOp>,
    failed: Checks,
}

impl<'r, 'a, 's> Reader<'r, 'a, 's> {
    fn new(front: &'r mut Front<'a, 's>, limit: u16) -> Option<Self> {
        let next = limit.checked_sub(1)?;
        Some(Self {
            base: front.locals.len(),
            front,
            next,
            remaining: next.min(254),
            previous: None,
            failed: None,
        })
    }
}

impl ExpressionParser for Reader<'_, '_, '_> {
    type Value = Value;
    type Error = ();
    #[inline]
    fn look(&self) -> Kind {
        self.front.kind()
    }

    #[inline]
    fn operand(&mut self) -> Result<Value, ()> {
        self.front.operand(self.next).ok_or(())
    }

    #[inline]
    fn conditional(&mut self) -> Result<Value, ()> {
        self.front.guards(self.next, 0).ok_or(())
    }

    fn is_pattern(&mut self, v: Value) -> Result<Value, ()> {
        let f = &mut *self.front;
        f.frame.at += 1;
        if f.has_arms() {
            return f.arms(v, self.next).ok_or(());
        }
        f.matches(v, self.failed.get_or_insert_default()).ok_or(())
    }

    #[inline]
    fn combine(&mut self, left: Value, infix: Infix) -> Result<Value, ()> {
        if self.remaining == 0 {
            return Err(());
        }
        self.front.frame.at += 1;
        let op = Bin::from(infix.op);
        let conflicts = move |other| faun_syntax::have_no_order(infix.op, other);
        if self.previous.replace(infix.op).is_some_and(conflicts) {
            return Err(());
        }
        self.remaining -= 1;
        let f = &mut *self.front;
        if op == Bin::And && f.types.root(left.1) == BOOL {
            if left.0 != Val::NONE {
                f.check(left.0, self.failed.get_or_insert_default());
            }
            let (value, failed) = right(f, self.next, infix)?;
            if let Some(checks) = failed {
                self.failed.get_or_insert_default().append(*checks);
            }
            f.types.unify(value.1, BOOL).ok_or(())?;
            return Ok((value.0, BOOL));
        }
        // Only `&` can follow a test whose names stay in scope.
        let left = f.checked(left, self.failed.take(), self.base).ok_or(())?;
        let logical = matches!(op, Bin::And | Bin::Or) && {
            let t = f.types.root(left.1);
            !integer(t) && !f.types.undecided(t)
        };
        if logical {
            return either_side(f, (op, left), self.next, infix);
        }
        let b = operand(f, self.next, infix)?;
        f.infix(op, left, b).ok_or(())
    }
}

/// `a & b` or `a | b`, which reads `b` only if `a` doesn't decide it.
fn either_side(
    f: &mut Front<'_, '_>,
    (op, left): (Bin, Value),
    next: u16,
    infix: Infix,
) -> Result<Value, ()> {
    f.types.unify(left.1, BOOL).ok_or(())?;
    let yes = f.ssa.start();
    let (a, no, b) = if op == Bin::Or {
        let a = (f.ssa.bind(Inst::Num(1), BOOL), BOOL);
        (a, f.ssa.start(), operand(f, next, infix)?)
    } else {
        let a = operand(f, next, infix)?;
        let no = f.ssa.start();
        (a, no, (f.ssa.bind(Inst::Num(0), BOOL), BOOL))
    };
    f.join(left.0, (yes, a), (no, b)).ok_or(())
}

fn operand(f: &mut Front<'_, '_>, next: u16, infix: Infix) -> Result<Value, ()> {
    let base = f.locals.len();
    let (value, failed) = right(f, next, infix)?;
    f.checked(value, failed, base).ok_or(())
}

/// The operand after an operator, with the checks that it depends on.
fn right(f: &mut Front<'_, '_>, next: u16, infix: Infix) -> Result<(Value, Checks), ()> {
    let mut reader = Reader::new(f, next).ok_or(())?;
    let op = infix.op;
    let skipped = reader.front.attempts.skipped;
    reader.front.attempts.skipped |= matches!(op, BinaryOp::And | BinaryOp::Or);
    let value = infix.right(&mut reader)?;
    reader.front.attempts.skipped = skipped;
    let conflicts = |other| faun_syntax::have_no_order(op, other);
    if reader.previous.is_some_and(conflicts) {
        return Err(());
    }
    Ok((value, reader.failed))
}

impl From<BinaryOp> for Bin {
    fn from(op: BinaryOp) -> Self {
        use BinaryOp as B;
        match op {
            B::Add => Self::Add,
            B::Subtract => Self::Sub,
            B::Multiply => Self::Mul,
            B::Divide => Self::Div,
            B::Remainder => Self::Rem,
            B::Equal => Self::Eq,
            B::NotEqual => Self::Ne,
            B::Greater => Self::Gt,
            B::GreaterEqual => Self::Ge,
            B::Less => Self::Lt,
            B::LessEqual => Self::Le,
            B::ShiftLeft => Self::Shl,
            B::ShiftRight => Self::Shr,
            B::And => Self::And,
            B::Or => Self::Or,
            B::Xor => Self::Xor,
        }
    }
}

impl Front<'_, '_> {
    #[inline]
    fn infix(&mut self, op: Bin, left: Value, b: Value) -> Option<Value> {
        let t = self.types.root(left.1);
        let number = crate::check::scalar(t) || self.types.undecided(t);
        if number {
            return self.arithmetic(op, left, b);
        }
        if op.compares() {
            return self.ordering(op, left, b);
        }
        let template = self.types.template(left.1);
        if let Some(owner) = self.declared_type(template) {
            let name = match op {
                Bin::Add => "add",
                Bin::Sub => "sub",
                Bin::Mul => "mul",
                Bin::Div => "div",
                _ => return None,
            };
            return self.invoke_values(*owner.names.get(name)?, &[left, b]);
        }
        self.arithmetic(op, left, b)
    }
}
