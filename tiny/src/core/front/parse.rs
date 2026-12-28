use super::{
    Arg, BOOL, DATA, Data, Def, DefId, EXPR_DEPTH, FORWARD, Front, INT, NUM, READY, STARTED, Value,
    cases::Failed,
};
use crate::standard::{Op, ty};
use crate::{
    check::{
        BYTES, EMPTY, END_LIST, END_RECORD, F64, FLAGS, FOUND, INTS, LAST, NAT, NUMS, PAIR, RANGE,
        RECORD, ROWS, SMALL, STATUS, TEXT, TEXTS, TRY_BYTES, TRY_NAT, TRY_PAIR, TRY_RECORD, TUPLE,
        Ty, Types, U8, U16, U32, U64, integer, numerals, payload, result,
    },
    ssa::{Bin, BlockId, Host, Inst, Val, wide},
};
use faun_syntax::lex::Kind::{
    self, Arrow, Bar, CallParen, Comma, Dot, EffectIdent, Ident, KwElse, KwIf, KwThen, LBracket,
    LParen, Minus, Number, RParen, TypeIdent, Wild,
};
use faun_syntax::{ExpressionParser, Infix, ast::BinaryOp};

impl<'a> Front<'a, '_> {
    pub(super) fn kind(&self) -> Kind {
        self.frame.file.tokens[self.frame.at].kind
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
        Some(f.file.tokens[f.at - 1].text(f.file.source))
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
        if self.frame.id == 0 {
            let v = self.entry()?;
            return (d.second() == 0 && self.frame.at == d.end()).then_some(v);
        }
        if self.frame.file.tokens[d.start()].kind == Bar {
            self.frame.at -= 1;
            if let Some((env, slots)) = self.captures.get(self.instances[self.frame.id].def.index())
            {
                let mut slot = Val::new(self.frame.arity - wide(*slots));
                for &(name, arg) in &self.environment[wide(env.start)..wide(env.end)] {
                    self.locals.push((name, arg, slot));
                    slot = slot + self.slots(arg);
                }
            }
            self.frame.outer = self.locals.len();
            self.params(0)?;
            self.eat(Bar)?;
            let body = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(body);
        }
        (self.frame.file.tokens[d.start()].kind == Ident).then_some(())?;
        if d.arity() == 0 {
            let value = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(value);
        }
        if d.cases && self.data.is_none() {
            return self.cases(d.end());
        }
        if d.matched {
            return self.matching(d.end(), u64::MAX);
        }
        if d.second() != 0 {
            return self.case(d, self.frame.file.data?);
        }
        self.params(0)?;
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

    pub(super) fn params(&mut self, start: usize) -> Option<()> {
        let id = self.frame.id;
        let mut slot = Val::new(start);
        let range = self.instances[id].args();
        for i in start..range.len() {
            let arg = self.args[range.start + i];
            self.local(i, arg, slot)?;
            slot = slot + self.slots(arg);
        }
        Some(())
    }

    pub(super) fn local(&mut self, i: usize, arg: Arg, slot: Val) -> Option<()> {
        self.separator(i)?;
        if let Arg::Pair(a, b) = arg {
            let v = self.pair((slot, a), (slot + 1, b))?;
            return self.pattern(v);
        }
        if let Arg::Data(t) = arg {
            if self.kind() == Kind::LBrace {
                return self.record_pattern((slot, t));
            }
            if let Some(name) = self.take(TypeIdent) {
                let method = self.frame.file.methods.iter().find(|m| m.name == name)?;
                self.types.unify(method.ty, t)?;
                self.eat(CallParen)?;
                self.record_pattern((slot, t))?;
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
        if scope.iter().any(|p| p.0 == name) {
            return self.types.fail(format!("duplicate binding {name}"));
        }
        Some(())
    }

    pub(super) fn body(&mut self, end: usize, limit: u16) -> Option<Value> {
        self.end_args()?;
        let result = if self.eat(Arrow).is_some() {
            self.expr(EXPR_DEPTH)?
        } else {
            self.guards(limit, end, 0)?
        };
        (self.frame.at == end).then_some(result)
    }

    pub(super) fn end_args(&mut self) -> Option<()> {
        if self.kind() == Comma && self.frame.file.tokens[self.frame.at - 1].kind != CallParen {
            self.frame.at += 1;
        }
        self.eat(RParen)
    }

    pub(super) fn peek_method(&self, owner: &str) -> Option<Op> {
        let f = &self.frame;
        let name = f.file.tokens.get(f.at + 1)?;
        if self.kind() != Dot || !matches!(name.kind, Ident | EffectIdent) {
            return None;
        }
        crate::standard::lookup(owner, name.text(f.file.source))?.op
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

    fn entry(&mut self) -> Option<Value> {
        let host = self.take(Ident)?;
        self.frame.host = Some(host);
        self.end_args()?;
        self.eat(Arrow)?;
        let before = self.frame.at;
        while self.eat(LParen).is_some() {}
        let groups = self.frame.at - before;
        let mut exits = Vec::new();
        let mut result = loop {
            if groups > 0 {
                self.bindings(EXPR_DEPTH)?;
                if self.eat(KwIf).is_some() {
                    let test = self.typed(BOOL, EXPR_DEPTH)?;
                    self.eat(Kind::KwReturn)?;
                    let yes = self.ssa.start();
                    (self.take(Ident)? == host).then_some(())?;
                    self.expect_method(ty::HOST, Op::Exit)?;
                    let code = self.exit_code()?;
                    self.end_args()?;
                    exits.push((test, yes, code, self.ssa.start()));
                    continue;
                }
            }
            let receiver = self.take(Ident)?;
            if receiver != host && groups > 0 {
                let (Arg::Data(t), v) = self.lookup(receiver)? else {
                    return None;
                };
                self.each(host, v, t)?;
                continue;
            }
            (receiver == host).then_some(())?;
            let method = self.method(ty::HOST)?;
            match method {
                Op::Run | Op::RunStdin => {
                    self.run_host(method == Op::RunStdin)?;
                    break (self.ssa.int(0), NUM);
                }
                Op::Exit => break self.exit_code()?,
                _ if groups == 0 => return None,
                Op::PrintLines => {
                    self.print_lines()?;
                    self.end_args()?;
                }
                _ => self.print_call(method)?,
            }
        };
        self.end_args()?;
        for (test, yes, code, no) in exits.into_iter().rev() {
            result = self.join(test, (yes, code), (no, result))?;
        }
        for _ in 0..groups {
            self.eat(RParen)?;
        }
        Some(result)
    }

    fn exit_code(&mut self) -> Option<Value> {
        if let Some(digits) = self.take(Number) {
            return Some((self.ssa.int(digits.parse::<u8>().ok()?.into()), NUM));
        }
        Some((self.typed(U8, EXPR_DEPTH)?, U8))
    }

    fn case(&mut self, d: Def, data: Data<'a>) -> Option<Value> {
        let id = self.frame.id;
        let args = &self.args[self.instances[id].args()];
        let Arg::Data(t) = args[0] else {
            return None;
        };
        self.types.unify(t, DATA)?;
        let first = (d.start() + 2, d.second());
        let second = (d.second() + 2, d.end());
        let node_first = self.frame.file.tokens[first.0].text(self.frame.file.source) == data.node;
        let [present, absent] = if node_first {
            [first, second]
        } else {
            [second, first]
        };
        let yes = self.ssa.start();
        self.ssa.unpack(data);
        let node = self.arm(present, d.second(), data, true)?;
        let no = self.ssa.start();
        let empty = self.arm(absent, d.second(), data, false)?;
        self.join(Val::new(0), (yes, node), (no, empty))
    }

    fn arm(
        &mut self,
        (start, end): (usize, usize),
        second: usize,
        data: Data<'a>,
        node: bool,
    ) -> Option<Value> {
        self.frame.at = start;
        self.locals.truncate(self.frame.base);
        if start != second + 2 || self.eat(Wild).is_none() {
            let tag = if node { data.node } else { data.empty };
            (self.take(TypeIdent)? == tag).then_some(())?;
            if node {
                self.eat(CallParen)?;
                for i in 0..usize::from(data.fields) {
                    self.local(i, Arg::Data(data.field(i)), Val::new(self.frame.arity + i))?;
                }
                self.end_args()?;
            }
        }
        self.params(1)?;
        self.body(end, EXPR_DEPTH)
    }

    #[inline]
    fn atom(&mut self, next: u16) -> Option<Value> {
        Some(match self.kind() {
            Number | Minus | Kind::Decimal => {
                let start = self.frame.at;
                // A method call binds more tightly than unary minus.
                if self.eat(Minus).is_some()
                    && (!matches!(self.kind(), Number | Kind::Decimal)
                        || self.frame.file.tokens[start + 2].kind == Dot)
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
                let kind = self.kind();
                self.frame.at += 1;
                self.literal(kind, self.frame.file.text(start, self.frame.at))?
            }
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
            Kind::Char => {
                use faun_syntax::ast::{Numeral, NumeralKind};
                let token = self.frame.file.tokens[self.frame.at];
                self.frame.at += 1;
                let c = faun_syntax::literal::scalar(
                    Numeral {
                        span: token.span(),
                        kind: NumeralKind::Character,
                    },
                    self.frame.file.source,
                )
                .ok()?;
                (self.ssa.int(i64::from(u32::from(c))), NUM)
            }
            Kind::StrStart => (self.string(next, false)?, TEXT),
            Kind::LBrace => self.record(next, None)?,
            LBracket => self.literal_list(next)?,
            LParen => {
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
                        v = self.tuple(&fields, &[])?;
                    } else {
                        v = self.pair(v, b)?;
                    }
                }
                self.locals.truncate(base);
                self.eat(RParen)?;
                v
            }
            _ => return None,
        })
    }

    pub(super) fn expr(&mut self, limit: u16) -> Option<Value> {
        self.expression(limit, true)
    }

    fn expression(&mut self, limit: u16, conditional: bool) -> Option<Value> {
        let base = self.locals.len();
        let mut reader = Reader::new(self, limit)?;
        let value = faun_syntax::expression(&mut reader, conditional).ok()?;
        let failed = reader.failed;
        self.decided(value, &failed, base)
    }

    /// The last expression of a block, or a condition before `else return`.
    pub(super) fn line(&mut self, limit: u16, failed: &mut Failed) -> Option<Value> {
        let mut reader = Reader::new(self, limit)?;
        let value = faun_syntax::expression(&mut reader, true).ok()?;
        *failed = reader.failed;
        Some(value)
    }

    /// Go on only if a condition holds, with the names it binds.
    pub(super) fn condition(&mut self, limit: u16, failed: &mut Failed) -> Option<()> {
        let mut reader = Reader::new(self, limit)?;
        let (test, ty) = faun_syntax::expression(&mut reader, false).ok()?;
        failed.append(reader.failed);
        if test != Val::NONE {
            self.types.unify(ty, BOOL)?;
            self.check(test, failed);
        }
        Some(())
    }

    fn operand(&mut self, next: u16) -> Option<Value> {
        let mut v = self.atom(next)?;
        while self.kind() == Dot {
            v = match self.types.root(v.1) {
                t @ (DATA | RECORD..=END_RECORD) => self.project(v.0, t, next)?,
                t if Types::is_open(t) => self.project(v.0, t, next)?,
                TEXT => self.text_method(v.0, next)?,
                t @ (TRY_NAT..=TRY_BYTES | TRY_RECORD..=LAST) => {
                    self.result_method(v.0, t, next)?
                }
                STATUS => {
                    self.expect_method(ty::RESULT, Op::IsOk)?;
                    self.end_args()?;
                    (v.0, BOOL)
                }
                EMPTY | RANGE | INTS..=ROWS | TEXTS => self.list_method(v, next)?,
                F64 if self.peek_method(ty::F64) == Some(Op::Fixed) => break,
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
        let (ty, item) = self.either(a, b)?;
        if ty == TUPLE {
            let (a, groups) = self.tuple_values(a)?;
            let (b, other) = self.tuple_values(b)?;
            (a.len() == b.len() && groups == other).then_some(())?;
            let mut types = Vec::with_capacity(a.len());
            for (&x, &y) in a.iter().zip(&b) {
                types.push(self.either(x, y)?.0);
            }
            let first = self.ssa.join(
                test,
                (yes, a.iter().map(|x| x.0)),
                (no, b.iter().map(|x| x.0)),
                types.iter().copied(),
            );
            let fields: Vec<_> = types
                .iter()
                .enumerate()
                .map(|(i, &t)| (first + i, t))
                .collect();
            return self.tuple(&fields, &groups);
        }
        if matches!(ty, PAIR | TRY_PAIR) {
            let ((first, x), (second, y)) = self.parts(a)?;
            let ((c, t), (d, u)) = self.parts(b)?;
            let (x, p) = self.either((first, x), (c, t))?;
            let (y, q) = self.either((second, y), (d, u))?;
            let v = self
                .ssa
                .join(test, (yes, [first, second]), (no, [c, d]), [x, y]);
            let (a, b) = (self.with_items(v, x, p), self.with_items(v + 1, y, q));
            return Some((self.pair(a, b)?.0, ty));
        }
        let id = self.ssa.join(test, (yes, [a.0]), (no, [b.0]), [ty]);
        if matches!(ty, INTS..=END_LIST | EMPTY) {
            self.join_length(id, a.0, b.0);
        }
        Some(self.with_items(id, ty, item))
    }

    pub(super) fn branch(&mut self, limit: u16) -> Option<Value> {
        self.expression(limit, false)
    }

    pub(super) fn guards(&mut self, limit: u16, end: usize, remaining: u64) -> Option<Value> {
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
            self.guards(next, end, remaining)?
        } else if self.eat(KwElse).is_some() {
            self.branch(next)?
        } else if self.frame.at < end {
            // The next clause binds its own names to the same parameters.
            self.expect([Ident, CallParen])?;
            self.locals.truncate(self.frame.base);
            if remaining != 0 {
                self.matching(end, remaining)?
            } else {
                self.params(0)?;
                self.body(end, next)?
            }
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
        let def = f
            .file
            .methods
            .iter()
            .find(|m| m.body.contains(&f.at.saturating_sub(1)))
            .and_then(|m| m.names.get(name))
            .or_else(|| f.file.names.get(name))?;
        self.named(*def)
    }

    fn named(&mut self, def: DefId) -> Option<(Arg, Val)> {
        let (file, d) = self.definition(def);
        if d.arity() != 0 {
            return Some((Arg::Callback(def), Val::NONE));
        }
        let value = d.start() + 2;
        (file.tokens[value - 1].kind == Kind::Eq).then_some(())?;
        if d.end() != value + 1 || file.tokens[value].kind == Ident {
            let (id, t) = self.instance(def, &[])?;
            if self.instances[id].state == STARTED {
                return self.types.fail("recursive constant");
            }
            if self.instances[id].state == 0 {
                let prior = self.initializing;
                self.initializing = true;
                self.force(id)?;
                self.initializing = prior;
                // Constants have one instance. Its variant count stores the stack slot.
                self.constants += 1;
                (self.constants < STARTED).then_some(())?;
                self.instances[id].state |= self.constants;
            }
            let ty = self.types.root(t);
            if self.data.is_some() && (ty == DATA || ty > LAST) {
                // Nothing would release the constant at exit.
                return self.types.fail("unsupported recursive constant");
            }
            self.types.field(ty, true)?;
            let slot = self.instances[id].state & !STARTED;
            return Some((Arg::Data(ty), self.ssa.bind(Inst::Global(slot), ty)));
        }
        let token = file.tokens[value];
        let (v, mut ty) = self.literal(token.kind, token.text(file.source))?;
        if d.signature != 0 {
            let super::Type::Data(t) = file.signature(d)?.result else {
                return None;
            };
            self.types.unify(ty, t.into())?;
            ty = t.into();
        }
        Some((Arg::Data(ty), v))
    }

    fn binding(&self, name: &str) -> Option<(Arg, Val)> {
        let &(_, arg, v) = self.locals[self.frame.base..]
            .iter()
            .rev()
            .find(|p| p.0 == name)?;
        Some((arg, v))
    }

    // The digits of a numeral in base 2^64, least significant first.
    fn digits(word: &str) -> Vec<u64> {
        let (text, base) = match word.get(..2) {
            Some("0x") => (&word[2..], 16),
            Some("0b") => (&word[2..], 2),
            _ => (word, 10),
        };
        let low = |n: u128| u64::try_from(n & u128::from(u64::MAX)).unwrap();
        let mut digits = vec![];
        for digit in text.chars().filter_map(|c| c.to_digit(16)) {
            let mut carry = u128::from(digit);
            for d in &mut digits {
                let sum = u128::from(*d) * base + carry;
                *d = low(sum);
                carry = sum >> 64;
            }
            if carry != 0 {
                digits.push(low(carry));
            }
        }
        digits
    }

    pub(super) fn number(&mut self, word: &str) -> Value {
        let (negative, word) = word.strip_prefix('-').map_or((false, word), |w| (true, w));
        if let Ok(n) = word.parse::<i64>()
            && n < SMALL
        {
            return if negative {
                (self.ssa.bind(Inst::Num(-n), INT), INT)
            } else {
                (self.ssa.int(n), NUM)
            };
        }
        let digits = Self::digits(word);
        if let &[n] = &digits[..]
            && !negative
            && n < SMALL.cast_unsigned()
        {
            return (self.ssa.int(n.cast_signed()), NUM);
        }
        let ty = if negative { INT } else { self.types.numeral(0) };
        let v = self
            .ssa
            .numeral(digits.into_iter().map(u64::cast_signed), ty);
        if !negative {
            return (v, ty);
        }
        let zero = self.ssa.int(0);
        (self.ssa.binary(Bin::Sub, zero, v, INT), INT)
    }

    fn literal(&mut self, kind: Kind, word: &str) -> Option<Value> {
        let (bits, ty) = match kind {
            Number => return Some(self.number(word)),
            Kind::Decimal => (word.parse::<f64>().ok()?.to_bits().cast_signed(), F64),
            TypeIdent if matches!(word, ty::TRUE | ty::FALSE) => {
                (i64::from(word == ty::TRUE), BOOL)
            }
            _ => return None,
        };
        Some((self.ssa.bind(Inst::Num(bits), ty), ty))
    }

    fn arguments(&mut self, next: u16) -> Option<Value> {
        match self.method(ty::LIST)? {
            Op::Get => self.arg_nat(next),
            Op::Size => {
                self.eat(RParen)?;
                Some((self.ssa.bind(Inst::Argc, U64), NAT))
            }
            _ => None,
        }
    }

    fn name(&mut self, next: u16) -> Option<Value> {
        let name = self.take(Ident)?;
        if self.frame.id == 0 && name == "args" && self.frame.host.is_none() {
            return self.arguments(next);
        }
        if self.frame.host == Some(name) {
            let file = self.frame.file;
            let field = file.tokens.get(self.frame.at + 1)?.text(file.source);
            if field == "stdin" {
                return self.stdin(name, next);
            }
            if field == "stdout" {
                self.expect([Dot, Ident])?;
                self.expect_method(ty::STDOUT, Op::Write)?;
                let bytes = self.typed(BYTES, next)?;
                self.end_args()?;
                return Some((self.ssa.host(Host::WriteBytes, &[bytes], U64), U64));
            }
            self.expect_method(ty::HOST, Op::Args)?;
            self.eat(RParen)?;
            return self.arguments(next);
        }
        let Some((arg, v)) = self.lookup(name) else {
            (self.types.error.is_none()).then_some(())?;
            if let Some(&(entry, _)) = self
                .loaded
                .iter()
                .find(|(_, f)| f.base == self.frame.file.base)
            {
                let (owner, _) = entry.key().rsplit_once('.')?;
                let e = crate::standard::lookup(owner, name)
                    .or_else(|| crate::standard::lookup(entry.code().0, name))?;
                let def = self.library_def(e)?;
                return self.call(def, None, next);
            }
            return self.types.fail(format!("unknown name {name}"));
        };
        match arg {
            Arg::Data(t) => Some((v, t)),
            Arg::Callback(def) => self.call(def, None, next),
            Arg::Pair(..) => unreachable!("pair parameters are bound as locals"),
        }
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
        let mut def = DefId::new(file.base + id)?;
        let tokens = &file.tokens[d.start() + 1..d.end()];
        let bar = tokens.iter().position(|t| t.kind == Bar)?;
        for t in &tokens[..bar] {
            if t.kind == Ident {
                self.available(t.text(file.source), self.locals.len())?;
            }
        }
        let start = self.environment.len();
        let base = self.inputs.len();
        for i in bar + 1..tokens.len() {
            if tokens[i].kind != Ident || tokens[i - 1].kind == Dot {
                continue;
            }
            let name = tokens[i].text(file.source);
            if tokens[..bar].iter().any(|t| t.text(file.source) == name)
                || self.environment[start..].iter().any(|&(n, _)| n == name)
            {
                continue;
            }
            if let Some((mut arg, v)) = self.binding(name) {
                if let Arg::Data(t) = arg {
                    let t = self.settle((v, t), NUM)?;
                    self.types.field(t, true)?;
                    // The lambda is checked later and can decide the type.
                    self.types.defer(t, self.instances.len());
                    arg = Arg::Data(self.types.root(t));
                }
                self.environment.push((name, arg));
                self.push_slots(v, self.slots(arg));
            }
        }
        if start < self.environment.len() {
            def = self.capture(def, start, self.inputs.len() - base)?;
        }
        self.lambdas.push(def);
        self.frame.at = d.end();
        Some(Arg::Callback(def))
    }

    // The same lambda can close over different values in different specializations.
    fn capture(&mut self, source: DefId, start: usize, slots: usize) -> Option<DefId> {
        let mut def = source;
        if let Some((prior, _)) = self.captures.get(source.index())
            && !prior.is_empty()
        {
            let mut variants = 0;
            for id in std::iter::once(source).chain(
                self.variants
                    .iter()
                    .filter_map(|&(id, d)| (d == source).then_some(id)),
            ) {
                let (r, _) = &self.captures[id.index()];
                if self.environment[wide(r.start)..wide(r.end)] == self.environment[start..] {
                    self.environment.truncate(start);
                    return Some(id);
                }
                variants += 1;
            }
            if variants >= 256 {
                return self.types.fail("too many capture variants");
            }
            def = DefId::new(self.heads.len())?;
            self.heads.push(0);
            self.variants.push((def, source));
        }
        if self.captures.len() <= def.index() {
            self.captures.resize(self.heads.len(), (0..0, 0));
        }
        let range = start.try_into().ok()?..self.environment.len().try_into().ok()?;
        self.captures[def.index()] = (range, slots.try_into().ok()?);
        Some(def)
    }

    #[inline]
    fn argument(&mut self, def: DefId, i: usize, next: u16, concrete: bool) -> Option<Arg> {
        if self.kind() == Bar {
            return self.lambda();
        }
        let f = &self.frame;
        let value =
            if self.kind() == Ident && matches!(f.file.tokens[f.at + 1].kind, Comma | RParen) {
                let (arg, slot) = self.lookup(f.file.tokens[f.at].text(f.file.source))?;
                self.frame.at += 1;
                let Arg::Data(t) = arg else {
                    self.push_slots(slot, self.slots(arg));
                    return Some(arg);
                };
                (slot, t)
            } else {
                self.expr(next)?
            };
        self.resolve_argument(value)?;
        (!matches!(value.1, TUPLE | TRY_PAIR)).then_some(())?;
        self.pass(value, def, i, concrete)
    }

    fn resolve_argument(&mut self, value: Value) -> Option<()> {
        // An argument's representation is part of the callee's specialization.
        if self.unknown(value.1)
            && let Some((id, _)) = self.ssa.call_args(value.0)
            && self.instances.get(id)?.state & STARTED == 0
        {
            self.force(id)?;
            self.call_length(id, value.0);
        }
        Some(())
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
        self.resolve_argument(input)?;
        self.sequence_call(input, op, next)
    }

    pub(super) fn call(&mut self, def: DefId, receiver: Option<Value>, next: u16) -> Option<Value> {
        if receiver.is_none() {
            self.eat(CallParen)?;
        }
        let (file, d) = self.definition(def);
        if d.matched
            && let Some(op) =
                crate::standard::traversal(file.source, &file.tokens[d.start()..d.end()])
            && (d.signature == 0 || file.signature(d)?.traversal(op)?)
        {
            return self.traversal_call(receiver, op, next);
        }
        let arity = d.arity();
        (arity > 0).then_some(())?;
        let base = self.inputs.len();
        let mut local = [Arg::Data(INT); 4];
        let mut spill = Vec::new();
        let args = if let Some(args) = local.get_mut(..arity) {
            args
        } else {
            spill = std::mem::take(&mut self.spill);
            spill.resize(arity, Arg::Data(INT));
            &mut spill[..]
        };
        let eager = d.matched
            || receiver.is_some()
            || self
                .loaded
                .first()
                .is_some_and(|(_, f)| file.base >= f.base);
        for (i, arg) in args.iter_mut().enumerate() {
            *arg = if let (0, Some(v)) = (i, receiver) {
                self.pass(v, def, 0, true)?
            } else {
                self.separator(i - usize::from(receiver.is_some()))?;
                self.argument(def, i, next, eager || d.signature != 0)?
            };
            if eager && *arg == Arg::Data(EMPTY) {
                *arg = Arg::Data(self.types.empty_list());
            }
        }
        self.end_args()?;
        let force = eager || (self.depth > 0 && self.data.is_none());
        if arity > 1
            && !force
            && let Some(i) = self.forwarded(def)
            && let Arg::Callback(target) = args[i]
            && self.instances[self.frame.id].def != target
            && args
                .iter()
                .enumerate()
                .all(|(j, a)| j == i || matches!(*a, Arg::Data(t) if self.word(t) || t == BOOL))
            && !self.definition(target).1.matched
        {
            // Captures travel after the ordinary parameters of a direct call.
            let captured = self.slots(args[i]);
            self.inputs[base + i..].rotate_left(captured);
            args[i..].rotate_left(1);
            let (id, t) = self.instance(target, &args[..arity - 1])?;
            return self.call_bound(id, t, base);
        }
        let (id, t) = self.instance(def, args)?;
        if force && self.instances[id].state & STARTED == 0 {
            self.force(id)?;
        }
        if !spill.is_empty() {
            self.spill = spill;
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

    fn call_bound(&mut self, id: usize, t: Ty, base: usize) -> Option<Value> {
        // Initializers must see all dependencies before claiming a global slot.
        // A queued callee could still introduce another constant.
        if self.instances[id].state & STARTED == 0
            && (self.initializing
                || (self.ssa.loops != 0 || matches!(self.kind(), Dot | Kind::InterpolationEnd))
                    && self.unknown(t))
        {
            self.force(id)?;
        }
        if id != self.frame.id && self.instances[id].state & READY == 0 {
            if self.initializing {
                return self.types.fail("unresolved constant dependency");
            }
            self.pending = true;
        }
        if self.records
            || matches!(
                self.args[self.instances[id].args()].first(),
                Some(Arg::Pair(..) | Arg::Data(INTS..=FLAGS))
            )
        {
            self.copy_args(id, base)?;
        }
        let t = self.types.root(t);
        let pair = if matches!(t, PAIR | TRY_PAIR | TUPLE) {
            Some(*self.results.get(&id)?)
        } else {
            None
        };
        let v = self
            .ssa
            .call(id, &self.inputs[base..], pair.map_or(t, |p| p.0));
        self.call_length(id, v);
        self.inputs.truncate(base);
        if let Some((x, y)) = pair {
            if t == TUPLE {
                let ty = super::loops::item(x)?;
                let mut fields = Vec::with_capacity(wide(y));
                for i in 0..y {
                    let at = self.ssa.int(i.into());
                    fields.push((self.ssa.read(v, at, ty), ty));
                }
                return self.tuple(&fields, &[]);
            }
            let w = self.ssa.bind(Inst::Second, y);
            return Some((self.pair((v, x), (w, y))?.0, t));
        }
        Some((v, t))
    }

    fn tag(&mut self, next: u16) -> Option<Value> {
        const BUILTINS: [&str; 10] = {
            use ty::{BOOL, F64, INT, LIST, NAT, STR, U8, U16, U32, U64};
            [LIST, NAT, INT, BOOL, U16, U32, U64, F64, U8, STR]
        };
        let tag = self.take(TypeIdent)?;
        if matches!(tag, ty::TRUE | ty::FALSE) {
            return self.literal(TypeIdent, tag);
        }
        if BUILTINS.contains(&tag) {
            self.eat(Dot)?;
            let entry = crate::standard::lookup(tag, self.take(Ident)?)?;
            if entry.arity == 0 && tag == ty::F64 {
                let (_, body) = entry.code().1.split_once('=')?;
                let digits = body
                    .trim()
                    .strip_prefix(tag)?
                    .strip_prefix("(0x")?
                    .strip_suffix(')')?;
                let bits = u64::from_str_radix(digits, 16).ok()?;
                return Some((self.ssa.bind(Inst::Num(bits.cast_signed()), F64), F64));
            }
            let Some(op) = entry.op else {
                let def = self.library_def(entry)?;
                return self.call(def, None, next);
            };
            if op == Op::Zero {
                return Some((self.ssa.bind(Inst::Num(0), U64), U64));
            }
            self.eat(CallParen)?;
            if tag == ty::LIST {
                return self.list(op, next);
            }
            if op == Op::PackLittle {
                let byte = self.typed(U8, next)?;
                let mut v = self.wrap((byte, U8), U32)?.0;
                for bits in [8, 16, 24] {
                    self.eat(Comma)?;
                    let byte = self.typed(U8, next)?;
                    let byte = self.wrap((byte, U8), U32)?.0;
                    let shift = self.ssa.int(bits);
                    let high = self.ssa.binary(Bin::Shl, byte, shift, U32);
                    v = self.ssa.binary(Bin::Or, v, high, U32);
                }
                self.end_args()?;
                return Some((v, U32));
            }
            let (v, t) = self.expr(next)?;
            self.end_args()?;
            return Some(match op {
                Op::Hex => {
                    self.types.argument(t, BYTES)?;
                    (self.ssa.host(Host::HexText, &[v], TEXT), TEXT)
                }
                Op::Wrap => self.wrap((v, t), self.frame.file.scalar(tag)?)?,
                Op::Sqrt => {
                    self.types.unify(t, F64)?;
                    (self.ssa.binary(Bin::Sqrt, v, v, F64), F64)
                }
                Op::FromAscii => {
                    self.types.argument(t, BYTES)?;
                    self.expect_method(ty::RESULT, Op::OkOr)?;
                    let fallback = self.typed(TEXT, next)?;
                    self.end_args()?;
                    (self.ssa.host(Host::FromAscii, &[v, fallback], TEXT), TEXT)
                }
                Op::OfU32 => {
                    self.types.argument(t, U32)?;
                    (v, U64)
                }
                Op::RoundWord => {
                    self.types.unify(t, U64)?;
                    (self.ssa.host(Host::RoundWord, &[v], F64), F64)
                }
                Op::FromInt => {
                    self.types.unify(t, INT)?;
                    let zero = self.ssa.int(0);
                    let neg = self.ssa.binary(Bin::Lt, v, zero, BOOL);
                    let bad = self.ssa.bind(Inst::Num(-1), TRY_NAT);
                    (self.ssa.select(neg, bad, v, TRY_NAT), TRY_NAT)
                }
                Op::OfNat => {
                    self.types.unify(t, NAT)?;
                    (v, INT)
                }
                Op::Round => {
                    if self.types.root(t) != INT {
                        self.types.unify(t, NAT)?;
                    }
                    (self.ssa.binary(Bin::To, v, v, F64), F64)
                }
                _ => return None,
            });
        }
        if tag == ty::OK {
            self.eat(CallParen)?;
            let (v, t) = self.expr(next)?;
            self.end_args()?;
            let expected = self.types.root(self.instances[self.frame.id].result);
            let t = self.settle((v, t), payload(expected).unwrap_or(NUM))?;
            let result = match self.types.root(t) {
                BOOL => FOUND,
                PAIR => {
                    let head = self.types.root(self.pairs[v.index()].0.1);
                    matches!(head, RECORD..=END_LIST).then_some(TRY_PAIR)?
                }
                // The signature names the payload.
                t if numerals(t) => {
                    self.types.unify(t, payload(expected)?)?;
                    expected
                }
                t => result(t)?,
            };
            return Some((v, result));
        }
        if tag == ty::ERROR {
            self.eat(CallParen)?;
            (self.take(TypeIdent)? == self.frame.file.error_tag?).then_some(())?;
            self.end_args()?;
            let t = self.types.root(self.instances[self.frame.id].result);
            if t == TRY_PAIR {
                // The first field is always a pointer. Its missing sentinel
                // makes the second register irrelevant on the error path.
                let &(a, b) = self.results.get(&self.frame.id)?;
                let bad = self.ssa.bind(Inst::Num(-1), a);
                let unused = self.ssa.bind(Inst::Num(0), b);
                return Some((self.pair((bad, a), (unused, b))?.0, t));
            }
            payload(t)?;
            return Some((self.ssa.bind(Inst::Num(-1), t), t));
        }
        self.frame.at -= 1;
        if let Some(c) = self.constructor() {
            return self.construct(c, next);
        }
        self.frame.at += 1;
        if let Some(owner) = self.frame.file.methods.iter().find(|m| m.name == tag) {
            if self.eat(CallParen).is_some() {
                let value = self.record(next, Some(owner.ty))?;
                self.end_args()?;
                return Some(value);
            }
            self.eat(Dot)?;
            let name = self.take(Ident)?;
            let def = *owner.names.get(name)?;
            return match self.named(def)? {
                (Arg::Callback(_), _) => self.call(def, None, next),
                (Arg::Data(t), v) => Some((v, t)),
                _ => None,
            };
        }
        let data = self.frame.file.data?;
        if tag == data.empty {
            return Some((self.ssa.bind(Inst::Num(0), DATA), DATA));
        }
        (tag == data.node).then_some(())?;
        self.eat(CallParen)?;
        self.node(data, next)
    }

    pub(super) fn wrap(&mut self, (v, t): Value, out: Ty) -> Option<Value> {
        let t = self.types.root(t);
        self.types.unify(t, NUM)?;
        let number = if t == NUM {
            self.ssa.number(v)
        } else {
            self.ssa.low_digit(v)
        };
        if let Some(n) = number {
            let mask = match out {
                U8 => 255,
                U16 => 0xffff,
                U32 => i64::from(u32::MAX),
                _ => -1,
            };
            return Some((self.ssa.bind(Inst::Num(n & mask), out), out));
        }
        Some((self.ssa.binary(Bin::To, v, v, out), out))
    }

    /// Whether a call hasn't returned enough to tell how to use its result.
    fn unknown(&mut self, t: Ty) -> bool {
        let ty = self.types.root(t);
        ty > LAST && !self.types.undecided(ty)
    }

    /// Whether a type is a number with a known layout.
    fn word(&self, t: Ty) -> bool {
        integer(t) || t == F64 || self.types.undecided(t)
    }

    pub(super) fn numeric_method(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        use Op::{Add, Max, Min, Mul, OfNat, Select, Sqrt, Sub, Times, ToNat};
        self.eat(Dot)?;
        let name = self.take(Ident)?;
        self.eat(CallParen)?;
        let ty = self.types.root(t);
        let owner = match ty {
            INT => ty::INT,
            NAT | NUM => ty::NAT,
            BOOL => ty::BOOL,
            U64 => ty::U64,
            U16 => ty::U16,
            U32 => ty::U32,
            U8 => ty::U8,
            F64 => ty::F64,
            _ if self.types.undecided(ty) => ty::NAT,
            _ => return None,
        };
        let shared = if ty == INT {
            crate::standard::lookup(ty::NAT, name)
        } else {
            None
        };
        let entry = shared
            .filter(|e| matches!(e.op, Some(Add | Sub | Mul | Min | Max)))
            .or_else(|| crate::standard::lookup(owner, name))?;
        let Some(op) = entry.op else {
            let def = self.library_def(entry)?;
            return self.call(def, Some((v, t)), next);
        };
        let result = match op {
            Times => {
                self.types.unify(ty, NAT)?;
                return self.sequence_call((v, NAT), Times, next);
            }
            // A narrower word has the same bits as a natural.
            ToNat if ty == U64 => (self.ssa.binary(Bin::To, v, v, NAT), NAT),
            ToNat => (v, NAT),
            OfNat if ty == U64 => (self.ssa.binary(Bin::To, v, v, INT), INT),
            OfNat => {
                if !integer(ty) {
                    self.types.unify(ty, NAT)?;
                }
                (v, INT)
            }
            Op::Not => {
                let mask = self.ssa.bind(Inst::Num(-1), ty);
                (self.ssa.binary(Bin::Xor, v, mask, ty), ty)
            }
            Op::RotateRight => {
                let n = self.typed(NAT, next)?;
                (self.ssa.host(Host::RotateRight, &[v, n], U32), U32)
            }
            Op::LittleBytes | Op::BigBytes => {
                let mut bytes = [(v, U8); 4];
                for (i, byte) in bytes.iter_mut().enumerate() {
                    let shift = self.ssa.int(i64::try_from(i * 8).ok()?);
                    let v = self.ssa.binary(Bin::Shr, v, shift, U32);
                    *byte = self.wrap((v, U32), U8)?;
                }
                if op == Op::BigBytes {
                    bytes.reverse();
                }
                self.tuple(&bytes, &[])?
            }
            Op::Abs => {
                let zero = self.ssa.int(0);
                let neg = self.ssa.binary(Bin::Lt, v, zero, BOOL);
                let opposite = self.ssa.binary(Bin::Sub, zero, v, INT);
                (self.ssa.select(neg, opposite, v, NAT), NAT)
            }
            Op::IntegerPart => {
                self.end_args()?;
                let natural = self.peek_method(ty::RESULT) == Some(Op::TryMap);
                if natural {
                    self.expect_method(ty::RESULT, Op::TryMap)?;
                    (self.take(TypeIdent)? == ty::NAT && self.reference(ty::NAT)? == Op::FromInt)
                        .then_some(())?;
                    self.end_args()?;
                }
                self.expect_method(ty::RESULT, Op::OkOr)?;
                let result = if natural { NAT } else { INT };
                let default = self.typed(result, next)?;
                let flag = self.ssa.bind(Inst::Num(natural.into()), BOOL);
                (
                    self.ssa
                        .host(Host::IntegerPart, &[v, default, flag], result),
                    result,
                )
            }
            Op::Floor => (self.ssa.host(Host::Floor, &[v], F64), F64),
            Sqrt => (self.ssa.binary(Bin::Sqrt, v, v, F64), F64),
            Select => {
                let a = self.expr(next)?;
                self.eat(Comma)?;
                let b = self.expr(next)?;
                let yes = self.ssa.start();
                let no = self.ssa.start();
                self.join(v, (yes, a), (no, b))?
            }
            op @ (Min | Max) => {
                let (b, u) = self.expr(next)?;
                let cmp = if op == Max { Bin::Gt } else { Bin::Lt };
                self.types.binary(cmp, ty, u)?;
                let cond = self.ssa.binary(cmp, v, b, BOOL);
                let yes = self.ssa.start();
                let no = self.ssa.start();
                self.join(cond, (yes, (v, t)), (no, (b, u)))?
            }
            Add | Sub | Mul => {
                let b = self.expr(next)?;
                let bin = match op {
                    Add => Bin::Add,
                    Sub => Bin::Sub,
                    _ => Bin::Mul,
                };
                self.arithmetic(bin, (v, ty), b)?
            }
            _ => return None,
        };
        self.end_args()?;
        Some(result)
    }

    fn node(&mut self, data: Data<'a>, next: u16) -> Option<Value> {
        let base = self.inputs.len();
        for i in 0..usize::from(data.fields) {
            self.separator(i)?;
            let v = self.typed(data.field(i), next)?;
            self.inputs.push(v);
        }
        self.end_args()?;
        let v = self.ssa.alloc(&self.inputs[base..], data.mask, DATA);
        self.inputs.truncate(base);
        Some((v, DATA))
    }
}

impl Front<'_, '_> {
    pub(super) fn arithmetic(&mut self, op: Bin, a: Value, b: Value) -> Option<Value> {
        let mut ty = self.types.binary(op, a.1, b.1)?;
        if ty == NUM {
            // Arithmetic between numerals is exact, so the value is known.
            if let Some(n) = self.fold(op, a.0, b.0) {
                return Some(if n < 0 {
                    (self.ssa.bind(Inst::Num(n), INT), INT)
                } else {
                    (self.ssa.int(n), NUM)
                });
            }
            ty = self.types.open(ty);
        }
        Some((self.ssa.binary(op, a.0, b.0, ty), ty))
    }

    // Leave a result that isn't small to the running program.
    fn fold(&self, op: Bin, a: Val, b: Val) -> Option<i64> {
        let (a, b) = (self.ssa.number(a)?, self.ssa.number(b)?);
        let n = match op {
            Bin::Add => a.checked_add(b),
            Bin::Sub => a.checked_sub(b),
            Bin::Mul => a.checked_mul(b),
            Bin::Div => Some(a.checked_div_euclid(b).unwrap_or(0)),
            Bin::Rem => Some(a.checked_rem_euclid(b).unwrap_or(a)),
            Bin::And => Some(a & b),
            Bin::Or => Some(a | b),
            Bin::Xor => Some(a ^ b),
            Bin::Shl if b < 61 => a.checked_mul(1 << b),
            Bin::Shr => Some(if b < 64 { a >> b } else { 0 }),
            _ => None,
        }?;
        (-SMALL..SMALL).contains(&n).then_some(n)
    }
}

// Parsing a right operand can emit extra blocks, for example in a & b.
struct Reader<'r, 'a, 's> {
    front: &'r mut Front<'a, 's>,
    next: u16,
    remaining: u16,
    comparison: bool,
    failed: Failed,
}

impl<'r, 'a, 's> Reader<'r, 'a, 's> {
    fn new(front: &'r mut Front<'a, 's>, limit: u16) -> Option<Self> {
        let next = limit.checked_sub(1)?;
        Some(Self {
            front,
            next,
            remaining: next.min(254),
            comparison: false,
            failed: Failed::default(),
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
        self.front.guards(self.next, 0, 0).ok_or(())
    }

    fn is_pattern(&mut self, v: Value) -> Result<Value, ()> {
        let f = &mut *self.front;
        f.frame.at += 1;
        if f.has_arms() {
            return f.arms(v, self.next).ok_or(());
        }
        f.matches(v, &mut self.failed).ok_or(())
    }

    #[inline]
    fn combine(&mut self, left: Value, infix: Infix) -> Result<Value, ()> {
        use BinaryOp as B;
        if self.remaining == 0 {
            return Err(());
        }
        self.front.frame.at += 1;
        let op = match infix.op {
            B::Add => Bin::Add,
            B::Subtract => Bin::Sub,
            B::Multiply => Bin::Mul,
            B::Divide => Bin::Div,
            B::Remainder => Bin::Rem,
            B::Equal => Bin::Eq,
            B::NotEqual => Bin::Ne,
            B::Greater => Bin::Gt,
            B::GreaterEqual => Bin::Ge,
            B::Less => Bin::Lt,
            B::LessEqual => Bin::Le,
            B::ShiftLeft => Bin::Shl,
            B::ShiftRight => Bin::Shr,
            B::And => Bin::And,
            B::Or => Bin::Or,
            B::Xor => Bin::Xor,
        };
        let comparison = op.condition().is_some();
        if comparison && self.comparison {
            return Err(());
        }
        self.comparison = comparison;
        self.remaining -= 1;
        let f = &mut *self.front;
        let next = self.next;
        if op == Bin::And && {
            let t = f.types.root(left.1);
            t == BOOL
        } {
            if left.0 != Val::NONE {
                f.check(left.0, &mut self.failed);
            }
            let mut reader = Reader::new(f, next).ok_or(())?;
            let value = infix.right(&mut reader)?;
            self.failed.append(reader.failed);
            f.types.unify(value.1, BOOL).ok_or(())?;
            return Ok((value.0, BOOL));
        }
        let rhs = |f: &mut Front<'_, '_>| {
            let base = f.locals.len();
            let mut reader = Reader::new(f, next).ok_or(())?;
            let value = infix.right(&mut reader)?;
            let failed = reader.failed;
            f.decided(value, &failed, base).ok_or(())
        };
        // Only `&` can follow a test whose names stay in scope.
        let base = f.locals.len();
        let left = f
            .decided(left, &std::mem::take(&mut self.failed), base)
            .ok_or(())?;
        if matches!(op, Bin::And | Bin::Or) && {
            let t = f.types.root(left.1);
            !integer(t) && !f.types.undecided(t)
        } {
            f.types.unify(left.1, BOOL).ok_or(())?;
            let yes = f.ssa.start();
            let (a, no, b) = if op == Bin::Or {
                let a = (f.ssa.bind(Inst::Num(1), BOOL), BOOL);
                (a, f.ssa.start(), rhs(f)?)
            } else {
                let a = rhs(f)?;
                let no = f.ssa.start();
                (a, no, (f.ssa.bind(Inst::Num(0), BOOL), BOOL))
            };
            return f.join(left.0, (yes, a), (no, b)).ok_or(());
        }
        let b = rhs(f)?;
        if matches!(op, Bin::Eq | Bin::Ne) && f.has_constructors(left.1) {
            let equal = f.equal_values(left, b).ok_or(())?;
            let expect = f.ssa.int(i64::from(op == Bin::Eq));
            return Ok((f.ssa.binary(Bin::Eq, equal, expect, BOOL), BOOL));
        }
        let methods = &f.frame.file.methods;
        if let Some(owner) = methods.iter().find(|m| m.ty == f.types.root(left.1)) {
            let name = match op {
                Bin::Add => "add",
                Bin::Sub => "sub",
                Bin::Mul => "mul",
                Bin::Div => "div",
                _ => return Err(()),
            };
            return f
                .invoke_values(*owner.names.get(name).ok_or(())?, &[left, b])
                .ok_or(());
        }
        if matches!(op, Bin::Eq | Bin::Ne) && matches!(f.types.root(left.1), INTS..=NUMS | FLAGS) {
            let (ty, _) = f.either(left, b).ok_or(())?;
            let routine = if crate::check::word_equality(ty) {
                Host::EqualWords
            } else {
                Host::EqualNumbers
            };
            let expect = f.ssa.int(i64::from(op == Bin::Eq));
            let equal = f.ssa.host(routine, &[left.0, b.0], BOOL);
            return Ok((f.ssa.binary(Bin::Eq, equal, expect, BOOL), BOOL));
        }
        f.arithmetic(op, left, b).ok_or(())
    }
}
