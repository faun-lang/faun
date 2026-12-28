use super::{
    Arg, BOOL, DATA, Data, Def, DefId, EXPR_DEPTH, FORWARD, Front, INT, READY, STARTED, Value,
};
use crate::standard::ty;
use crate::{
    check::{
        EMPTY, END_LIST, END_RECORD, F64, LAST, NAT, PAIR, RANGE, RECORD, ROWS, STATUS, TEXT,
        TEXTS, TRY_NAT, TRY_PAIR, TRY_RECORD, TRY_WORDS, TUPLE, Ty, U16, U32, U64, WORDS,
    },
    facts::Op,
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
    pub(super) fn take(&mut self, k: Kind) -> Option<&'a str> {
        let f = &mut self.frame;
        let token = f.file.tokens[f.at];
        (token.kind == k).then_some(())?;
        f.at += 1;
        Some(token.text(f.file.source))
    }

    pub(super) fn expect<const N: usize>(&mut self, kinds: [Kind; N]) -> Option<()> {
        for kind in kinds {
            self.take(kind)?;
        }
        Some(())
    }

    pub(super) fn separator(&mut self, position: usize) -> Option<()> {
        if position != 0 {
            self.take(Comma)?;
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
            self.take(Bar)?;
            let body = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(body);
        }
        (self.frame.file.tokens[d.start()].kind == Ident).then_some(())?;
        if d.arity() == 0 {
            let value = self.expr(EXPR_DEPTH)?;
            return (self.frame.at == d.end()).then_some(value);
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
                self.take(CallParen)?;
                self.record_pattern((slot, t))?;
                return self.end_args();
            }
        }
        let name = if self.take(Wild).is_some() {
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
        let result = if self.take(Arrow).is_some() {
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
        self.take(RParen)?;
        Some(())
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
        self.take(CallParen)?;
        Some(op)
    }

    pub(super) fn expect_method(&mut self, owner: &str, op: Op) -> Option<()> {
        (self.method(owner)? == op).then_some(())
    }

    fn entry(&mut self) -> Option<Value> {
        let host = self.take(Ident)?;
        self.frame.host = Some(host);
        self.end_args()?;
        self.take(Arrow)?;
        let before = self.frame.at;
        while self.take(LParen).is_some() {}
        let groups = self.frame.at - before;
        let mut exits = Vec::new();
        let mut result = loop {
            if groups > 0 {
                self.bindings(EXPR_DEPTH)?;
                if self.take(KwIf).is_some() {
                    let test = self.typed(BOOL, EXPR_DEPTH)?;
                    self.take(Kind::KwReturn)?;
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
                    break (self.ssa.int(0), INT);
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
            result = self.join(test, yes, code, no, result)?;
        }
        for _ in 0..groups {
            self.take(RParen)?;
        }
        Some(result)
    }

    fn exit_code(&mut self) -> Option<Value> {
        let code = if let Some(digits) = self.take(Number) {
            self.ssa.int(digits.parse::<u8>().ok()?.into())
        } else if self.kind() == KwIf {
            self.typed(INT, EXPR_DEPTH)?
        } else {
            (self.take(TypeIdent)? == ty::U8).then_some(())?;
            self.expect_method(ty::U8, Op::Wrap)?;
            let v = self.expr(EXPR_DEPTH)?;
            self.types.scalar(v.1)?;
            self.end_args()?;
            return Some(v);
        };
        Some((code, INT))
    }

    fn case(&mut self, d: Def, data: Data<'a>) -> Option<Value> {
        let id = self.frame.id;
        let args = &self.args[self.instances[id].args()];
        let Arg::Data(t) = args[0] else {
            return None;
        };
        self.types.unify(t, DATA)?;
        for a in &args[1..] {
            if let Arg::Data(t) = *a
                && self.types.root(t) > BOOL
            {
                return None;
            }
        }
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
        self.join(Val::new(0), yes, node, no, empty)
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
        if start != second + 2 || self.take(Wild).is_none() {
            let tag = if node { data.node } else { data.empty };
            (self.take(TypeIdent)? == tag).then_some(())?;
            if node {
                self.take(CallParen)?;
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
                if self.take(Minus).is_some()
                    && (!matches!(self.kind(), Number | Kind::Decimal)
                        || self.frame.file.tokens[start + 2].kind == Dot)
                {
                    let (v, t) = self.operand(next.checked_sub(1)?)?;
                    if self.types.root(t) == F64 {
                        let sign = self.ssa.int(i64::MIN);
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
                let mask = match self.types.root(t) {
                    BOOL => 1,
                    U16 => i64::from(u16::MAX),
                    U32 => i64::from(u32::MAX),
                    U64 => -1,
                    _ => return None,
                };
                let mask = self.ssa.int(mask);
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
                (self.ssa.int(i64::from(u32::from(c))), INT)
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
                let mut v = self.expr(next)?;
                if !block && self.take(Comma).is_some() {
                    let b = self.expr(next)?;
                    if self.take(Comma).is_some() && self.kind() != RParen {
                        let mut fields = vec![v, b];
                        loop {
                            fields.push(self.expr(next)?);
                            if self.take(Comma).is_none() || self.kind() == RParen {
                                break;
                            }
                        }
                        v = self.tuple(&fields)?;
                    } else {
                        v = self.pair(v, b)?;
                    }
                }
                self.locals.truncate(base);
                self.take(RParen)?;
                v
            }
            _ => return None,
        })
    }

    pub(super) fn expr(&mut self, limit: u16) -> Option<Value> {
        faun_syntax::expression(&mut Reader::new(self, limit)?, true).ok()
    }

    fn operand(&mut self, next: u16) -> Option<Value> {
        let mut v = self.atom(next)?;
        while self.kind() == Dot {
            v = match self.types.root(v.1) {
                t @ (DATA | RECORD..=END_RECORD) => self.project(v.0, t, next)?,
                TEXT => self.text_method(v.0, next)?,
                t @ (TRY_NAT | TRY_WORDS | TRY_RECORD..=LAST) => {
                    self.result_method(v.0, t, next)?
                }
                STATUS => {
                    self.expect_method(ty::RESULT, Op::IsOk)?;
                    self.end_args()?;
                    (v.0, BOOL)
                }
                EMPTY | RANGE | WORDS..=ROWS | TEXTS => self.list_method(v, next)?,
                F64 if self.peek_method(ty::F64) == Some(Op::Fixed) => break,
                _ => self.numeric_method(v, next)?,
            };
        }
        Some(v)
    }

    pub(super) fn join(
        &mut self,
        test: Val,
        yes: BlockId,
        a: Value,
        no: BlockId,
        b: Value,
    ) -> Option<Value> {
        let ty = self.types.common(a.1, b.1)?;
        if ty == TUPLE {
            let mut a = self.tuple_values(a)?;
            let b = self.tuple_values(b)?;
            (a.len() == b.len()).then_some(())?;
            for (x, y) in a.iter_mut().zip(&b) {
                x.1 = self.types.common(x.1, y.1)?;
            }
            let first = self.ssa.join(
                test,
                (yes, a.iter().map(|x| x.0)),
                (no, b.iter().map(|x| x.0)),
                a.iter().map(|x| x.1),
            );
            for (i, x) in a.iter_mut().enumerate() {
                x.0 = first + i;
            }
            return self.tuple(&a);
        }
        if matches!(ty, PAIR | TRY_PAIR) {
            let ((first, x), (second, y)) = self.parts(a)?;
            let ((c, t), (d, u)) = self.parts(b)?;
            let x = self.types.common(x, t)?;
            let y = self.types.common(y, u)?;
            let v = self
                .ssa
                .join(test, (yes, [first, second]), (no, [c, d]), [x, y]);
            return Some((self.pair((v, x), (v + 1, y))?.0, ty));
        }
        let id = self.ssa.join(test, (yes, [a.0]), (no, [b.0]), [ty]);
        if matches!(ty, WORDS..=END_LIST | EMPTY) {
            self.join_length(id, a.0, b.0);
        }
        Some((id, ty))
    }

    fn branch(&mut self, limit: u16) -> Option<Value> {
        faun_syntax::expression(&mut Reader::new(self, limit)?, false).ok()
    }

    pub(super) fn guards(&mut self, limit: u16, end: usize, remaining: u64) -> Option<Value> {
        let next = limit.checked_sub(1)?;
        self.take(KwIf)?;
        let (test, ty) = self.branch(next)?;
        self.types.unify(ty, BOOL)?;
        let early = end == 0 && self.take(Kind::KwReturn).is_some();
        let yes = self.ssa.start();
        let a = if early {
            self.expr(next)?
        } else {
            self.take(KwThen)?;
            self.branch(next)?
        };
        let no = self.ssa.start();
        let b = if early {
            self.bindings(next)?;
            self.expr(next)?
        } else if self.kind() == KwIf {
            self.guards(next, end, remaining)?
        } else if self.take(KwElse).is_some() {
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
        self.join(test, yes, a, no, b)
    }

    pub(super) fn lookup(&mut self, name: &str) -> Option<(Arg, Val)> {
        (self.frame.host != Some(name)).then_some(())?;
        if let Some(local) = self.binding(name) {
            return Some(local);
        }
        let f = self.frame;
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
            (self.types.common(ty, t.into())? == Ty::from(t)).then_some(())?;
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

    fn literal(&mut self, kind: Kind, word: &str) -> Option<Value> {
        let (bits, ty) = match kind {
            Number if word.starts_with("0x") => {
                let n = u64::from_str_radix(&word[2..], 16).ok()?;
                (
                    n.cast_signed(),
                    if u32::try_from(n).is_ok() { INT } else { U64 },
                )
            }
            Number => (word.parse().ok()?, INT),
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
                self.take(RParen)?;
                Some((self.ssa.bind(Inst::Argc, NAT), NAT))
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
                let bytes = self.typed(WORDS, next)?;
                self.end_args()?;
                return Some((self.ssa.host(Host::WriteBytes, &[bytes], INT), INT));
            }
            self.expect_method(ty::HOST, Op::Args)?;
            self.take(RParen)?;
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
            Arg::Data(t) => self.local_value(t, v),
            Arg::Callback(def) => self.call(def, None, next),
            Arg::Pair(..) => unreachable!("pair parameters are bound as locals"),
        }
    }

    fn push_slots(&mut self, first: Val, count: usize) {
        self.inputs.extend((0..count).map(|i| first + i));
    }

    fn local_value(&mut self, t: Ty, v: Val) -> Option<Value> {
        let ty = self.types.root(t);
        if self.data.is_some() && self.ssa.loops != 0 && (ty == DATA || ty > LAST) {
            return self
                .types
                .fail("cannot capture an owned value in a list callback");
        }
        Some((v, t))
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
                    self.types.field(t, true)?;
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
    fn argument(&mut self, next: u16) -> Option<Arg> {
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
                self.local_value(t, slot)?
            } else {
                self.expr(next)?
            };
        // An argument's representation is part of the callee's specialization.
        if self.types.root(value.1) > LAST
            && let Some((id, _)) = self.ssa.call_args(value.0)
            && self.instances.get(id)?.state & STARTED == 0
        {
            self.force(id)?;
            self.call_length(id, value.0);
        }
        (!matches!(value.1, TUPLE | TRY_PAIR)).then(|| self.pass(value))
    }

    pub(super) fn call(&mut self, def: DefId, receiver: Option<Value>, next: u16) -> Option<Value> {
        if receiver.is_none() {
            self.take(CallParen)?;
        }
        let (file, d) = self.definition(def);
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
        if let Some(v) = receiver {
            args[0] = self.pass(v);
        }
        let first = usize::from(receiver.is_some());
        for (i, arg) in args.iter_mut().enumerate().skip(first) {
            self.separator(i - first)?;
            let start = self.ssa.ssa().repr.len();
            *arg = self.argument(next)?;
            if *arg == Arg::Data(WORDS)
                && d.signature != 0
                && let super::Type::Data(t) = file.signature(d)?.args[i]
                && let v = *self.inputs.last()?
                && v.index() >= start
            {
                *arg = Arg::Data(self.contextual_list((v, WORDS), t.into())?);
            }
        }
        self.end_args()?;
        let eager = d.matched
            || receiver.is_some()
            || self
                .loaded
                .first()
                .is_some_and(|(_, f)| file.base >= f.base);
        let force = eager || (self.depth > 0 && self.data.is_none());
        if arity > 1
            && !force
            && let Some(i) = self.forwarded(def)
            && let Arg::Callback(target) = args[i]
            && self.instances[self.frame.id].def != target
            && args
                .iter()
                .enumerate()
                .all(|(j, a)| j == i || matches!(a, Arg::Data(INT | NAT | U64 | F64 | BOOL)))
            && !self.definition(target).1.matched
        {
            // Captures travel after the ordinary parameters of a direct call.
            let captured = self.slots(args[i]);
            self.inputs[base + i..].rotate_left(captured);
            args[i..].rotate_left(1);
            let (id, t) = self.instance(target, &args[..arity - 1])?;
            return self.call_bound(id, t, base);
        }
        if eager {
            for arg in args.iter_mut() {
                if *arg == Arg::Data(EMPTY) {
                    *arg = Arg::Data(self.types.empty_list());
                }
            }
        }

        let (id, t) = self.instance(def, args)?;
        if force && self.instances[id].state & STARTED == 0 {
            self.force(id)?;
        }
        // Inline short numeric callbacks while a loop exit is still open.
        let inline = self.ssa.loops != 0
            && self.depth < 2
            && id != self.frame.id
            && self
                .captures
                .get(def.index())
                .is_none_or(|c| c.0.is_empty())
            && self.data.is_none()
            && matches!(self.types.root(t), INT | NAT | U64 | F64)
            && args
                .iter()
                .all(|a| matches!(a, Arg::Data(INT | NAT | U64 | F64 | WORDS..=END_LIST)));
        if !spill.is_empty() {
            self.spill = spill;
        }
        if inline {
            let lambda = file.tokens[d.start()].kind == Bar;
            if d.end() - d.start() <= 32
                && (lambda
                    || d.signature != 0 && file.tokens[d.start() + 2 * arity + 2].kind == Arrow)
                && !file.tokens[d.start()..d.end()]
                    .iter()
                    .any(|t| t.kind == Kind::KwReturn)
            {
                let caller = self.frame;
                let at = d.start() + if lambda { 1 } else { 2 };
                self.frame = super::Frame::new(file, at, id, self.locals.len(), 0);
                let start = self.instances[id].args().start;
                for p in 0..arity {
                    self.local(p, self.args[start + p], self.inputs[base + p])?;
                }
                self.inputs.truncate(base);
                self.depth += 1;
                let v = if lambda {
                    self.take(Bar)?;
                    self.expr(next)?
                } else {
                    self.body(d.end(), next)?
                };
                self.depth -= 1;
                self.locals.truncate(self.frame.base);
                let v = self.check_context(v, t)?;
                self.frame = caller;
                self.types.unify(t, v.1)?;
                return Some(v);
            }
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
                || (self.ssa.loops != 0 || self.kind() == Dot) && self.types.root(t) > LAST)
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
                Some(Arg::Pair(..) | Arg::Data(WORDS..=crate::check::FLAGS))
            )
        {
            self.copy_args(id, base)?;
        }
        let t = self.types.root(t);
        let pair = if matches!(t, PAIR | TRY_PAIR) {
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
            self.take(Dot)?;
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
            self.take(CallParen)?;
            if tag == ty::LIST {
                return self.list(op, next);
            }
            if op == Op::PackLittle {
                let mut v = self.typed(INT, next)?;
                for bits in [8, 16, 24] {
                    self.take(Comma)?;
                    let byte = self.typed(INT, next)?;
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
                    self.types.common(t, WORDS)?;
                    (self.ssa.host(Host::HexText, &[v], TEXT), TEXT)
                }
                Op::Wrap if tag != ty::U64 => self.wrap((v, t), self.frame.file.scalar(tag)?)?,
                Op::Sqrt => {
                    self.types.unify(t, F64)?;
                    (self.ssa.binary(Bin::Sqrt, v, v, F64), F64)
                }
                Op::FromAscii => {
                    self.types.common(t, WORDS)?;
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
                    self.types.common(t, U64)?;
                    (self.ssa.host(Host::RoundWord, &[v], F64), F64)
                }
                _ => {
                    self.types.unify(t, INT)?;
                    match op {
                        Op::FromInt => {
                            let zero = self.ssa.int(0);
                            let neg = self.ssa.binary(Bin::Lt, v, zero, BOOL);
                            let bad = self.ssa.int(-1);
                            (self.ssa.select(neg, bad, v, TRY_NAT), TRY_NAT)
                        }
                        Op::Wrap => (v, U64),
                        Op::OfNat => (v, INT),
                        Op::Round => (self.ssa.binary(Bin::Float, v, v, F64), F64),
                        _ => return None,
                    }
                }
            });
        }
        if tag == ty::OK {
            self.take(CallParen)?;
            let (v, t) = self.expr(next)?;
            self.end_args()?;
            let result = match self.types.root(t) {
                BOOL => crate::check::FOUND,
                PAIR => {
                    let head = self.types.root(self.pairs[v.index()].0.1);
                    matches!(head, RECORD..=END_LIST).then_some(TRY_PAIR)?
                }
                t => crate::check::result(t)?,
            };
            return Some((v, result));
        }
        if tag == ty::ERROR {
            self.take(CallParen)?;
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
            crate::check::payload(t)?;
            return Some((self.ssa.bind(Inst::Num(-1), t), t));
        }
        if let Some(owner) = self.frame.file.methods.iter().find(|m| m.name == tag) {
            if self.take(CallParen).is_some() {
                let value = self.record(next, Some(owner.ty))?;
                self.end_args()?;
                return Some(value);
            }
            self.take(Dot)?;
            let name = self.take(Ident)?;
            let def = *owner.names.get(name)?;
            return match self.named(def)? {
                (Arg::Callback(_), _) => self.call(def, None, next),
                (Arg::Data(t), v) => Some((v, t)),
                _ => None,
            };
        }
        if let Some((index, ty, fields)) = self.frame.file.constructor(tag) {
            let zero = self.ssa.int(0);
            let bytes = self.ssa.int(32 + 8 * i64::try_from(fields.len()).ok()?);
            let dst = self.ssa.host(Host::RecordAlloc, &[zero, bytes], ty);
            let tag = self.ssa.int(index);
            self.ssa.store(dst, zero, tag);
            if !fields.is_empty() {
                self.take(CallParen)?;
                for (i, &t) in fields.iter().enumerate() {
                    self.separator(i)?;
                    let (v, u) = self.expr(next)?;
                    self.types.argument(u, t)?;
                    let slot = self.ssa.int((i + 1).try_into().ok()?);
                    self.ssa.store(dst, slot, v);
                }
                self.end_args()?;
            }
            return Some((dst, ty));
        }
        let data = self.frame.file.data?;
        if tag == data.empty {
            return Some((self.ssa.bind(Inst::Num(0), DATA), DATA));
        }
        (tag == data.node).then_some(())?;
        self.take(CallParen)?;
        self.node(data, next)
    }

    pub(super) fn wrap(&mut self, (v, t): Value, out: Ty) -> Option<Value> {
        if !matches!(self.types.root(t), U16 | U32) {
            self.types.common(t, U64)?;
        }
        let mask = self.ssa.int(match out {
            INT => 255,
            U16 => i64::from(u16::MAX),
            U32 => i64::from(u32::MAX),
            _ => return None,
        });
        Some((self.ssa.binary(Bin::And, v, mask, out), out))
    }

    pub(super) fn numeric_method(&mut self, (v, t): Value, next: u16) -> Option<Value> {
        use Op::{Add, Max, Min, Mul, OfNat, Select, Sqrt, Sub, Times, ToNat};
        self.take(Dot)?;
        let name = self.take(Ident)?;
        self.take(CallParen)?;
        let ty = self.types.root(t);
        let owner = match ty {
            INT | NAT => ty::NAT,
            BOOL => ty::BOOL,
            U64 => ty::U64,
            U16 => ty::U16,
            U32 => ty::U32,
            F64 => ty::F64,
            _ => return None,
        };
        let entry = crate::standard::lookup(owner, name).or_else(|| {
            if ty != INT {
                return None;
            }
            crate::standard::lookup(ty::INT, name)
                .filter(|e| e.op == Some(Op::Abs))
                .or_else(|| crate::standard::lookup(ty::U8, name).filter(|e| e.op == Some(ToNat)))
        })?;
        let Some(op) = entry.op else {
            let def = self.library_def(entry)?;
            return self.call(def, Some((v, t)), next);
        };
        let result = match op {
            Times => return self.sequence_call((v, ty), Times, next),
            ToNat => (v, NAT),
            OfNat => (v, INT),
            Op::Not => {
                let mask = self.ssa.int(-1);
                (self.ssa.binary(Bin::Xor, v, mask, ty), ty)
            }
            Op::RotateRight => {
                let n = self.typed(INT, next)?;
                (self.ssa.host(Host::RotateRight, &[v, n], U32), U32)
            }
            Op::LittleBytes | Op::BigBytes => {
                let mut bytes = [(v, INT); 4];
                for (i, byte) in bytes.iter_mut().enumerate() {
                    let shift = self.ssa.int(i64::try_from(i * 8).ok()?);
                    let v = self.ssa.binary(Bin::Shr, v, shift, U32);
                    *byte = self.wrap((v, U32), INT)?;
                }
                if op == Op::BigBytes {
                    bytes.reverse();
                }
                self.tuple(&bytes)?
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
                let default = self.typed(INT, next)?;
                let flag = self.ssa.bind(Inst::Num(natural.into()), BOOL);
                let result = if natural { NAT } else { INT };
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
                self.take(Comma)?;
                let b = self.expr(next)?;
                let yes = self.ssa.start();
                let no = self.ssa.start();
                self.join(v, yes, a, no, b)?
            }
            op @ (Min | Max) => {
                let (b, u) = self.expr(next)?;
                let cmp = if op == Max { Bin::Gt } else { Bin::Lt };
                let (test, _) = self.types.binary(cmp, ty, u)?;
                let cond = self.ssa.binary(test, v, b, BOOL);
                let yes = self.ssa.start();
                let no = self.ssa.start();
                self.join(cond, yes, (v, t), no, (b, u))?
            }
            Add | Sub | Mul => {
                let b = self.typed(INT, next)?;
                let bin = match op {
                    Add => Bin::Add,
                    Sub => Bin::NatSub,
                    _ => Bin::Mul,
                };
                (self.ssa.binary(bin, v, b, NAT), NAT)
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

// Parsing a right operand can emit extra blocks, for example in a & b.
struct Reader<'r, 'a, 's> {
    front: &'r mut Front<'a, 's>,
    next: u16,
    remaining: u16,
    comparison: bool,
}

impl<'r, 'a, 's> Reader<'r, 'a, 's> {
    fn new(front: &'r mut Front<'a, 's>, limit: u16) -> Option<Self> {
        let next = limit.checked_sub(1)?;
        Some(Self {
            front,
            next,
            remaining: next.min(254),
            comparison: false,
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
        self.front.match_value(v, self.next).ok_or(())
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
        let comparison = matches!(
            op,
            Bin::Eq | Bin::Ne | Bin::Gt | Bin::Ge | Bin::Lt | Bin::Le
        );
        if comparison && self.comparison {
            return Err(());
        }
        self.comparison = comparison;
        self.remaining -= 1;
        let f = &mut *self.front;
        let rhs = |f: &mut Front<'_, '_>| infix.right(&mut Reader::new(f, self.next).ok_or(())?);
        if matches!(op, Bin::And | Bin::Or)
            && !matches!(f.types.root(left.1), INT | NAT | U16 | U32 | U64)
        {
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
            return f.join(left.0, yes, a, no, b).ok_or(());
        }
        let b = rhs(f)?;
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
        if matches!(op, Bin::Eq | Bin::Ne)
            && matches!(f.types.root(left.1), WORDS..=crate::check::FLAGS)
            && f.types.root(left.1) != crate::check::DOUBLES
        {
            f.types.common(left.1, b.1).ok_or(())?;
            let expect = f.ssa.int(i64::from(op == Bin::Eq));
            let equal = f.ssa.host(Host::EqualWords, &[left.0, b.0], BOOL);
            return Ok((f.ssa.binary(Bin::Eq, equal, expect, BOOL), BOOL));
        }
        let (op, ty) = f.types.binary(op, left.1, b.1).ok_or(())?;
        let value = (f.ssa.binary(op, left.0, b.0, ty), ty);
        if matches!(ty, U16 | U32) && matches!(op, Bin::Add | Bin::Sub | Bin::Mul | Bin::Shl) {
            return f.wrap(value, ty).ok_or(());
        }
        Ok(value)
    }
}
